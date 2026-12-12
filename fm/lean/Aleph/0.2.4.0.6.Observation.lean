import Aleph.«0.0.2.1.1.ZeroEquivalence»

/-!
# Aleph.«0.2.4.0.6.Observation»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/Observation.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-! Observer primitives for the Eschaton lessons. The observer supplies the
comparison, the meaning of zero and three laws. Unary descent specializes
the maintained setoid results in `OmegaCodex.ZeroEquivalence`. -/
set_option autoImplicit false

namespace OmegaCodexEschaton.Observation

universe u v w
variable {X : Type u} {R : Type v} {Y : Type w}

structure Observer (X : Type u) (R : Type v) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z}, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

def ZeroRel (O : Observer X R) (x y : X) : Prop := O.Zero (O.delta x y)

def obsSetoid (O : Observer X R) : Setoid X where
  r := ZeroRel O
  iseqv := ⟨O.zero_refl, fun h => O.zero_symm h, fun h k => O.zero_trans h k⟩

/-- The observer keeps the full comparison readout when interpreted as a law-bearing kernel. -/
def Observer.toKernel (O : Observer X R) : OmegaCodex.ZeroEquivalence.Kernel X R where
  δ := O.delta
  Zero := O.Zero
  zero_refl := O.zero_refl
  zero_symm _ _ := O.zero_symm
  zero_trans _ _ _ := O.zero_trans

theorem obsSetoid_eq_zeroSetoid (O : Observer X R) :
    obsSetoid O = OmegaCodex.ZeroEquivalence.zeroSetoid O.toKernel := rfl

def ObsQuotient (O : Observer X R) := Quotient (obsSetoid O)

def project (O : Observer X R) (x : X) : ObsQuotient O := Quotient.mk (obsSetoid O) x

def ClassConstant (O : Observer X R) (f : X → Y) : Prop :=
  ∀ x y, ZeroRel O x y → f x = f y

def descend (O : Observer X R) (f : X → Y) (h : ClassConstant O f) : ObsQuotient O → Y :=
  OmegaCodex.ZeroEquivalence.unaryFactor (obsSetoid O) f h

theorem descend_project (O : Observer X R) (f : X → Y) (h : ClassConstant O f) (x : X) :
    descend O f h (project O x) = f x := rfl

theorem descends_iff (O : Observer X R) (f : X → Y) :
    (∃ F : ObsQuotient O → Y, ∀ x, F (project O x) = f x) ↔ ClassConstant O f :=
  OmegaCodex.ZeroEquivalence.unary_descends_iff (obsSetoid O) f

theorem factor_unique (O : Observer X R) (f : X → Y) (h : ClassConstant O f)
    (F : ObsQuotient O → Y) (hF : ∀ x, F (project O x) = f x) : F = descend O f h :=
  OmegaCodex.ZeroEquivalence.unaryFactor_unique (obsSetoid O) f h F hF

def kernelObs (view : X → R) : Observer X (R × R) where
  delta x y := (view x, view y)
  Zero p := p.1 = p.2
  zero_refl _ := rfl
  zero_symm h := h.symm
  zero_trans h k := h.trans k

theorem kernel_zeroRel (view : X → R) (x y : X) :
    ZeroRel (kernelObs view) x y ↔ view x = view y := Iff.rfl

/-! Indexed reports from the archived PreMssn observation model. Each index
may return a different type. Its quotient and factor proofs use the observer above. -/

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
  exact (factor_unique (profileObs observe) task h F hF).trans (factor_unique (profileObs observe) task h G hG).symm

theorem collapsed_quotient_barrier (observe : ∀ i, X → V i) (task : X → A) (a b : X)
    (same : SameProfile observe a b) (different : task a ≠ task b) :
    ¬ ∃ F : ObsQuotient (profileObs observe) → A, ∀ x, F (project _ x) = task x :=
  fun factor => different ((task_descent_iff observe task).mp factor a b same)

#print axioms Observer
#print axioms Observer.mk
#print axioms Observer.delta
#print axioms Observer.Zero
#print axioms Observer.zero_refl
#print axioms Observer.zero_symm
#print axioms Observer.zero_trans
#print axioms ZeroRel
#print axioms obsSetoid
#print axioms ObsQuotient
#print axioms project
#print axioms ClassConstant
#print axioms descend
#print axioms descend_project
#print axioms descends_iff
#print axioms factor_unique
#print axioms kernelObs
#print axioms kernel_zeroRel
#print axioms SameProfile
#print axioms profileObs
#print axioms task_descent_iff
#print axioms task_descent_unique
#print axioms collapsed_quotient_barrier

end OmegaCodexEschaton.Observation
