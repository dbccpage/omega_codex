import Aleph.«0.0.2.1.1.ZeroEquivalence»

/-!
# Aleph.«0.2.4.0.6.Observation»

AuthorityEffect: None.

Unifies `OmegaCodexEschaton.Observation.Observer` directly with the canonical
`Aleph.ZeroEquivalence.Kernel` (`abbrev`, eliminating the nominal split that
previously required `0.2.4.0.7.ObservationCompat` and caused the
`0.2.3.0.0 → 0.2.4.0.6` rung inversion). Retains the dependent indexed-family
profile specialization (`SameProfile`, `profileObs`, `task_descent_*`,
`collapsed_quotient_barrier`).
-/

set_option autoImplicit false

namespace OmegaCodexEschaton.Observation

universe u v w
variable {X : Type u} {R : Type v} {Y : Type w}

/-- Canonical observer is `Aleph.ZeroEquivalence.Kernel` (no second nominal copy). -/
abbrev Observer (X : Type u) (R : Type v) := Aleph.ZeroEquivalence.Kernel X R

abbrev ZeroRel (O : Observer X R) (x y : X) : Prop := Aleph.ZeroEquivalence.ZeroRel O x y

abbrev obsSetoid (O : Observer X R) : Setoid X := Aleph.ZeroEquivalence.zeroSetoid O

/-- Identity interpretation of `Observer` as `Aleph.ZeroEquivalence.Kernel`. -/
abbrev Observer.toKernel (O : Observer X R) : Aleph.ZeroEquivalence.Kernel X R := O

theorem obsSetoid_eq_zeroSetoid (O : Observer X R) :
    obsSetoid O = Aleph.ZeroEquivalence.zeroSetoid O.toKernel := rfl

abbrev ObsQuotient (O : Observer X R) := Aleph.ZeroEquivalence.ResidualQuotient O

abbrev project (O : Observer X R) (x : X) : ObsQuotient O := Aleph.ZeroEquivalence.classOf O x

abbrev ClassConstant (O : Observer X R) (f : X → Y) : Prop :=
  Aleph.ZeroEquivalence.UnaryCongruent (obsSetoid O) f

abbrev descend (O : Observer X R) (f : X → Y) (h : ClassConstant O f) : ObsQuotient O → Y :=
  Aleph.ZeroEquivalence.unaryFactor (obsSetoid O) f h

theorem descend_project (O : Observer X R) (f : X → Y) (h : ClassConstant O f) (x : X) :
    descend O f h (project O x) = f x := rfl

theorem descends_iff (O : Observer X R) (f : X → Y) :
    (∃ F : ObsQuotient O → Y, ∀ x, F (project O x) = f x) ↔ ClassConstant O f :=
  Aleph.ZeroEquivalence.unary_descends_iff (obsSetoid O) f

theorem factor_unique (O : Observer X R) (f : X → Y) (h : ClassConstant O f)
    (F : ObsQuotient O → Y) (hF : ∀ x, F (project O x) = f x) : F = descend O f h :=
  Aleph.ZeroEquivalence.unaryFactor_unique (obsSetoid O) f h F hF

abbrev kernelObs (view : X → R) : Observer X (R × R) := Aleph.ZeroEquivalence.kernelObs view

theorem kernel_zeroRel (view : X → R) (x y : X) :
    ZeroRel (kernelObs view) x y ↔ view x = view y := Iff.rfl

/-! Indexed reports from the PreMssn observation model. Each index may return a
different type. Its quotient and factor proofs use the observer above. -/

variable {I : Type v} {V : I → Type w}

def SameProfile (observe : ∀ i, X → V i) (a b : X) : Prop :=
  ∀ i, observe i a = observe i b

def profileObs (observe : ∀ i, X → V i) : Observer X Prop where
  delta := SameProfile observe
  Zero p := p
  zero_refl _ _ := rfl
  zero_symm h i := (h i).symm
  zero_trans h k i := (h i).trans (k i)

universe s
variable {A : Type s}

theorem task_descent_iff (observe : ∀ i, X → V i) (task : X → A) :
    (∃ F : ObsQuotient (profileObs observe) → A, ∀ x, F (project _ x) = task x) ↔
      ∀ x y, SameProfile observe x y → task x = task y :=
  descends_iff (profileObs observe) task

theorem task_descent_unique (observe : ∀ i, X → V i) (task : X → A)
    (F G : ObsQuotient (profileObs observe) → A)
    (hF : ∀ x, F (project _ x) = task x) (hG : ∀ x, G (project _ x) = task x) : F = G := by
  have h := (task_descent_iff observe task).mp ⟨F, hF⟩
  exact (factor_unique (profileObs observe) task h F hF).trans
    (factor_unique (profileObs observe) task h G hG).symm

theorem collapsed_quotient_barrier (observe : ∀ i, X → V i) (task : X → A) (a b : X)
    (same : SameProfile observe a b) (different : task a ≠ task b) :
    ¬ ∃ F : ObsQuotient (profileObs observe) → A, ∀ x, F (project _ x) = task x :=
  fun factor => different ((task_descent_iff observe task).mp factor a b same)

#print axioms obsSetoid_eq_zeroSetoid
#print axioms descend_project
#print axioms descends_iff
#print axioms factor_unique
#print axioms kernel_zeroRel
#print axioms task_descent_iff
#print axioms task_descent_unique
#print axioms collapsed_quotient_barrier

end OmegaCodexEschaton.Observation
