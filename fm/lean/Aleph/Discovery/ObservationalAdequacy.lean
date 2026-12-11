/-!
# Aleph.Discovery.ObservationalAdequacy

AuthorityEffect: None.

Finite deterministic observational adequacy and refinement stabilization.
Matches the `O` and `Factors` definitions of `Aleph.Obstruction` (`0.0.0.0.3.Obstruction.lean`),
specialized to the transition-consistency demand `N = pi ∘ T`.

Terms: carrier `X`, report type `R`, report `pi : X → R`, and transition `T : X → X` are supplied.
No stochastic, quantum, or continuum claims are made here.
-/

namespace Aleph.Discovery.ObservationalAdequacy

/-- Witnessed functional obstruction: equal report and unequal demand. -/
def O {X R Q : Type} (pi : X → R) (need : X → Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b

/-- Factorization: some decoder recovers `need` from `pi` at every element. -/
def Factors {X R Q : Type} (pi : X → R) (need : X → Q) : Prop :=
  ∃ d : R → Q, ∀ x, d (pi x) = need x

/-- Induced transition on reports: `pi ∘ T = Tbar ∘ pi`. -/
def InducedTransition {X R : Type} (pi : X → R) (T : X → X) : Prop :=
  ∃ Tbar : R → R, ∀ x, Tbar (pi x) = pi (T x)

/-- `T`-adequacy (behavioral congruence of `ker(pi)` under `T`). -/
def TAdequate {X R : Type} (pi : X → R) (T : X → X) : Prop :=
  ∀ a b, pi a = pi b → pi (T a) = pi (T b)

theorem induced_iff_factors {X R : Type} (pi : X → R) (T : X → X) :
    InducedTransition pi T ↔ Factors pi (fun x => pi (T x)) :=
  Iff.rfl

theorem obstruction_blocks_induced {X R : Type} (pi : X → R) (T : X → X) {a b : X}
    (h : O pi (fun x => pi (T x)) a b) : ¬ InducedTransition pi T := by
  rintro ⟨Tbar, hT⟩
  apply h.2
  dsimp only
  rw [← hT a, ← hT b, h.1]

theorem induced_implies_adequate {X R : Type} (pi : X → R) (T : X → X)
    (h : InducedTransition pi T) : TAdequate pi T := by
  rcases h with ⟨Tbar, hT⟩
  intro a b hab
  rw [← hT a, ← hT b, hab]

theorem adequate_no_obstruction {X R : Type} (pi : X → R) (T : X → X) :
    TAdequate pi T ↔ ∀ a b, ¬ O pi (fun x => pi (T x)) a b := by
  constructor
  · intro had a b ⟨hab, hne⟩
    exact hne (had a b hab)
  · intro hno a b hab
    exact Classical.byContradiction fun hne => hno a b ⟨hab, hne⟩

/-- Constructive equivalence when `R` has decidable equality (no `Classical` needed). -/
theorem adequate_no_obstruction_decidable {X R : Type} [DecidableEq R]
    (pi : X → R) (T : X → X) :
    TAdequate pi T ↔ ∀ a b, ¬ O pi (fun x => pi (T x)) a b := by
  constructor
  · intro had a b ⟨hab, hne⟩
    exact hne (had a b hab)
  · intro hno a b hab
    by_cases h : pi (T a) = pi (T b)
    · exact h
    · exact False.elim (hno a b ⟨hab, h⟩)

/-- Any two induced transitions agree on the image of `pi`. -/
theorem induced_unique_on_image {X R : Type} (pi : X → R) (T : X → X)
    {Tbar1 Tbar2 : R → R}
    (h1 : ∀ x, Tbar1 (pi x) = pi (T x))
    (h2 : ∀ x, Tbar2 (pi x) = pi (T x)) :
    ∀ x, Tbar1 (pi x) = Tbar2 (pi x) := by
  intro x
  rw [h1 x, h2 x]

/-- `n`-fold iteration of `T`. -/
def iter {X : Type} (T : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => iter T n (T x)

/-- Depth-`n` observational refinement: `pi_n(x) = [pi(x), pi(Tx), ..., pi(T^n x)]`. -/
def piN {X R : Type} (pi : X → R) (T : X → X) : Nat → X → List R
  | 0, x => [pi x]
  | n + 1, x => pi x :: piN pi T n (T x)

theorem piN_succ_iff {X R : Type} (pi : X → R) (T : X → X) (n : Nat) (a b : X) :
    piN pi T (n + 1) a = piN pi T (n + 1) b ↔
      pi a = pi b ∧ piN pi T n (T a) = piN pi T n (T b) := by
  simp [piN]

theorem piN_refines_base {X R : Type} (pi : X → R) (T : X → X) :
    ∀ (n : Nat) (a b : X), piN pi T n a = piN pi T n b → pi a = pi b
  | 0, a, b, h => by
    simpa [piN] using h
  | n + 1, a, b, h => by
    exact ((piN_succ_iff pi T n a b).mp h).1

theorem piN_monotone {X R : Type} (pi : X → R) (T : X → X) :
    ∀ (n : Nat) (a b : X), piN pi T (n + 1) a = piN pi T (n + 1) b →
      piN pi T n a = piN pi T n b
  | 0, a, b, h => by
    have hp := ((piN_succ_iff pi T 0 a b).mp h).1
    simp [piN, hp]
  | n + 1, a, b, h => by
    have ⟨hp, htail⟩ := (piN_succ_iff pi T (n + 1) a b).mp h
    exact (piN_succ_iff pi T n a b).mpr ⟨hp, piN_monotone pi T n (T a) (T b) htail⟩

theorem piN_eq_iff_iter {X R : Type} (pi : X → R) (T : X → X) :
    ∀ (n : Nat) (a b : X), piN pi T n a = piN pi T n b ↔
      ∀ k, k ≤ n → pi (iter T k a) = pi (iter T k b)
  | 0, a, b => by
    constructor
    · intro h k hk
      cases Nat.le_zero.mp hk
      simpa [piN, iter] using h
    · intro h
      have h0 := h 0 (Nat.le_refl 0)
      simpa [piN, iter] using h0
  | n + 1, a, b => by
    constructor
    · intro h k hk
      have ⟨hp, htail⟩ := (piN_succ_iff pi T n a b).mp h
      cases k with
      | zero => exact hp
      | succ k' =>
        have hk' : k' ≤ n := Nat.le_of_succ_le_succ hk
        exact (piN_eq_iff_iter pi T n (T a) (T b)).mp htail k' hk'
    · intro h
      apply (piN_succ_iff pi T n a b).mpr
      constructor
      · exact h 0 (Nat.zero_le _)
      · apply (piN_eq_iff_iter pi T n (T a) (T b)).mpr
        intro k hk
        exact h (k + 1) (Nat.succ_le_succ hk)

/-- Coarsest adequate refinement theorem: any `T`-adequate refinement `rho` of `pi`
refines every depth-`n` observational refinement `piN pi T n`. -/
theorem coarsest_adequate_refinement {X R S : Type}
    (pi : X → R) (T : X → X) (rho : X → S)
    (href : ∀ a b, rho a = rho b → pi a = pi b)
    (hadeq : TAdequate rho T) :
    ∀ (n : Nat) (a b : X), rho a = rho b → piN pi T n a = piN pi T n b
  | 0, a, b, h => by
    simp [piN, href a b h]
  | n + 1, a, b, h => by
    apply (piN_succ_iff pi T n a b).mpr
    exact ⟨href a b h, coarsest_adequate_refinement pi T rho href hadeq n (T a) (T b) (hadeq a b h)⟩

/-- One-step kernel stabilization implies `T`-adequacy of `piN pi T n`. -/
theorem stabilization_implies_adequate {X R : Type} (pi : X → R) (T : X → X) (n : Nat)
    (hstab : ∀ a b, piN pi T n a = piN pi T n b → piN pi T (n + 1) a = piN pi T (n + 1) b) :
    TAdequate (piN pi T n) T := by
  intro a b hab
  exact ((piN_succ_iff pi T n a b).mp (hstab a b hab)).2

/-- Once `ker(piN n) ⊆ ker(piN (n + 1))`, `piN n` stabilizes for all `n + k`. -/
theorem stabilization_all_steps {X R : Type} (pi : X → R) (T : X → X) (n : Nat)
    (hstab : ∀ a b, piN pi T n a = piN pi T n b → piN pi T (n + 1) a = piN pi T (n + 1) b) :
    ∀ (k : Nat) (a b : X), piN pi T n a = piN pi T n b →
      piN pi T (n + k) a = piN pi T (n + k) b
  | 0, a, b, hab => hab
  | k + 1, a, b, hab => by
    have had : TAdequate (piN pi T n) T := stabilization_implies_adequate pi T n hstab
    have ih := stabilization_all_steps pi T n hstab k (T a) (T b) (had a b hab)
    have h0 := piN_refines_base pi T n a b hab
    change piN pi T ((n + k) + 1) a = piN pi T ((n + k) + 1) b
    exact (piN_succ_iff pi T (n + k) a b).mpr ⟨h0, ih⟩

-- Concrete 3-state finite witness where `pi_0` has an `O` obstruction, `pi_1` stabilizes
-- and becomes `T`-adequate with an explicit induced transition `Tbar`.
section ConcreteWitness

private def exPi : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true

private def exT : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩

theorem ex_depth0_obstruction :
    O exPi (fun x => exPi (exT x)) ⟨0, by decide⟩ ⟨1, by decide⟩ :=
  ⟨by decide, by decide⟩

theorem ex_depth0_not_induced :
    ¬ InducedTransition exPi exT :=
  obstruction_blocks_induced exPi exT ex_depth0_obstruction

theorem ex_depth1_stabilizes :
    ∀ a b : Fin 3, piN exPi exT 1 a = piN exPi exT 1 b →
      piN exPi exT 2 a = piN exPi exT 2 b := by
  decide

theorem ex_depth1_adequate : TAdequate (piN exPi exT 1) exT :=
  stabilization_implies_adequate exPi exT 1 ex_depth1_stabilizes

end ConcreteWitness

#print axioms induced_iff_factors
#print axioms obstruction_blocks_induced
#print axioms adequate_no_obstruction_decidable
#print axioms induced_unique_on_image
#print axioms piN_monotone
#print axioms coarsest_adequate_refinement
#print axioms stabilization_implies_adequate
#print axioms stabilization_all_steps
#print axioms ex_depth0_not_induced
#print axioms ex_depth1_adequate

end Aleph.Discovery.ObservationalAdequacy
