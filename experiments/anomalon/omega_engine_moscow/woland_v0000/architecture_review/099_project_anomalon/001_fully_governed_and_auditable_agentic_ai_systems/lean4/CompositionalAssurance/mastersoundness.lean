/-
  CompositionalAssurance.MasterSoundness
  Formalization of the Master Soundness Criterion (LGGR V) for discrete agent networks.

  Scope (2026-09-23). `Edge` and `Obs` carry only `Zero`: they are pointed types, not vector
  spaces or groups, and `D`, `Q` are arbitrary functions. So `inImageD` is the image of `D` as a
  predicate (a set, not a subspace), `inKernelQ` is the zero fiber of `Q` (called a kernel by
  analogy only), and no rank, linearity or dimension statement is made. `master_soundness_criterion`
  is a definitional equivalence: both sides say that no image element outside `0` is sent to `0`.
  It is true for every pair of functions and does not establish that any declared observation `Q`
  is an adequate detector; DetectorAdequacy stays OPEN.

  AuthorityEffect: None.
-/

namespace CompositionalAssurance

variable {State : Type} {Edge : Type} {Obs : Type}
variable [Zero Edge] [Zero Obs]
variable (D : State → Edge)
variable (Q : Edge → Obs)

/-- Realizable defects: the image of `D`, as a predicate on `Edge` (a set; `Edge` has no linear
    structure here, so this is not a subspace). -/
def inImageD (e : Edge) : Prop :=
  ∃ s : State, D s = e

/-- Zero fiber of `Q`: the edges `Q` sends to `0`. Called a kernel by analogy; `Q` is an
    arbitrary function between pointed types. -/
def inKernelQ (e : Edge) : Prop :=
  Q e = 0

/-- Observer blind spot: some realizable defect other than `0` lies in the zero fiber of `Q`. -/
def hasBlindSpot : Prop :=
  ∃ e : Edge, inImageD D e ∧ inKernelQ Q e ∧ e ≠ 0

/-- Master Soundness Property: Every trace observing All-Green (Q(Ds) = 0) is genuinely defect-free (Ds = 0). -/
def isMasterSound : Prop :=
  ∀ s : State, Q (D s) = 0 → D s = 0

/-- Forward Direction of Master Soundness Criterion:
    Trivial intersection (no blind spots) implies All-Green forces zero defect. -/
theorem soundness_of_trivial_intersection
    (h_no_blindspot : ∀ e : Edge, inImageD D e → inKernelQ Q e → e = 0) :
    isMasterSound D Q := by
  intro s hQ
  have hIm : inImageD D (D s) := ⟨s, rfl⟩
  have hKer : inKernelQ Q (D s) := hQ
  exact h_no_blindspot (D s) hIm hKer

/-- Reverse Direction of Master Soundness Criterion:
    If All-Green forces zero defect, then the intersection of image D and kernel Q is trivial. -/
theorem trivial_intersection_of_soundness
    (h_sound : isMasterSound D Q) :
    ∀ e : Edge, inImageD D e → inKernelQ Q e → e = 0 := by
  intro e ⟨s, hs⟩ hKer
  subst hs
  exact h_sound s hKer

/-- Master soundness criterion: `isMasterSound D Q` iff no image element other than `0` lies in
    the zero fiber of `Q`. A definitional equivalence (quantifier over states rewritten as a
    quantifier over image elements), true for arbitrary pointed types and functions. It does not
    establish detector adequacy for any declared `Q`. -/
theorem master_soundness_criterion :
    isMasterSound D Q ↔ (∀ e : Edge, inImageD D e → inKernelQ Q e → e = 0) := by
  constructor
  · exact trivial_intersection_of_soundness D Q
  · exact soundness_of_trivial_intersection D Q

/-- Constructive Failure Theorem:
    A blind spot witnesses an undetected defect (All-Green false negative). -/
theorem blind_spot_witnesses_false_green
    (h_blind : hasBlindSpot D Q) :
    ∃ s : State, Q (D s) = 0 ∧ D s ≠ 0 := by
  rcases h_blind with ⟨e, ⟨s, hs⟩, hKer, hne⟩
  exact ⟨s, ⟨by rw [hs]; exact hKer, by rw [hs]; exact hne⟩⟩

end CompositionalAssurance
