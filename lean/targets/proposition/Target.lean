import Mathlib

abbrev CooperRowlandGroup := FreeGroup (Fin 2)
abbrev CooperRowlandLetter := Fin 2 × Bool
abbrev CooperRowlandWord := List CooperRowlandLetter

-- The sign true denotes a positive letter.
def cooperRowlandEval (w : CooperRowlandWord) : CooperRowlandGroup :=
  (w.map fun l => if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹).prod

def cooperRowlandOrbit (x : CooperRowlandGroup) : Set CooperRowlandGroup :=
  {y | ∃ φ : CooperRowlandGroup ≃* CooperRowlandGroup, φ x = y}

-- A list realizes the orbit minimum if no word representing an orbit element is shorter.
def cooperRowlandMinimal (w : CooperRowlandWord) : Prop :=
  ∀ v : CooperRowlandWord,
    cooperRowlandEval v ∈ cooperRowlandOrbit (cooperRowlandEval w) →
      w.length ≤ v.length

-- The subgroup J consists of signed basis permutations followed by conjugation.
def cooperRowlandJOrbit (w : CooperRowlandWord) : Set CooperRowlandGroup :=
  {x | ∃ (perm : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) (g : CooperRowlandGroup),
    x = g * cooperRowlandEval
      (w.map fun l => (perm l.1, if flip l.1 then Bool.not l.2 else l.2)) * g⁻¹}

-- For an orbit of minimum length n, each vertex is named by its ambient J-orbit.
def cooperRowlandVertices (W : Set CooperRowlandGroup) (n : ℕ) :
    Set (Set CooperRowlandGroup) :=
  {V | ∃ w : CooperRowlandWord,
    w.length = n ∧ cooperRowlandEval w ∈ W ∧ V = cooperRowlandJOrbit w}

def cooperRowlandClassesOfSize (n size : ℕ) : Set (Set CooperRowlandGroup) :=
  {W | (∃ w : CooperRowlandWord,
      W = cooperRowlandOrbit (cooperRowlandEval w) ∧ w.length = n ∧
        cooperRowlandMinimal w) ∧
    Nat.card (↥(cooperRowlandVertices W n)) = size}

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, ∃ N C : ℕ, ∀ n : ℕ, max N k ≤ n →
    Nat.card (↥(cooperRowlandClassesOfSize n (n - k))) = C
