import Aleph.«1.1.0.0.105.LggrILocalQuotient»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/LggrICarrierKernel.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

namespace WitnessedDifference.LggrICarrierKernel
open WitnessedDifference.LggrILocalQuotient
universe u v w
namespace Source
def carrierKernelPD {Ω : Type u} {P : Type v} (π : Ω → P) :
    OmegaCore.PrimitiveDifference Ω Prop where
  δ := fun a b => π a = π b
  Zero := fun h => h
  zero_refl := fun _ => rfl
  zero_symm := fun _ _ h => h.symm
  zero_trans := fun _ _ _ hxy hyz => hxy.trans hyz

theorem carrierKernelPD_zeroRel {Ω : Type u} {P : Type v} (π : Ω → P) (a b : Ω) :
    (carrierKernelPD π).ZeroRel a b ↔ π a = π b :=
  Iff.rfl

/-- The evaluator induced by a bounded observer carrier: `E_{C_K} = e_K ∘ π_K`. -/
def inducedEvaluator {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) : Ω → Bool :=
  fun γ => e (π γ)

/-- An evaluator `E` is `C_K`-bounded when it factors through the carrier as
`e ∘ π_K` for some verdict map `e`. -/
def CarrierBounded {Ω : Type u} {P : Type v} (π : Ω → P) (E : Ω → Bool) : Prop :=
  ∃ e : P → Bool, E = inducedEvaluator π e

/- ---- §11.6.2 Kernel constancy and the finite verdict ceiling ---- -/

/-- Proposition 11.6.4 (Kernel constancy), pointwise: a carrier-bounded evaluator
takes equal values on carrier-kernel-related traces. -/
theorem kernel_constancy {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool)
    {γ γ' : Ω} (h : π γ = π γ') :
    inducedEvaluator π e γ = inducedEvaluator π e γ' := by
  unfold inducedEvaluator
  rw [h]
end Source
open Source

theorem E17_carrier_collision_induces_zero_relation {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :
    (carrierKernelPD π).ZeroRel x y :=
  (carrierKernelPD_zeroRel π x y).mpr hFiber

theorem E17_carrier_cannot_separate_witness {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :
    (carrierKernelPD π).ZeroRel x y :=
  E17_carrier_collision_induces_zero_relation π x y hFiber

def omegaCarrierKernel {Ω : Type u} {P : Type v} (π : Ω → P) :
    OmegaCodex.ZeroEquivalence.Kernel Ω Prop where
  δ := (carrierKernelPD π).δ
  Zero := (carrierKernelPD π).Zero
  zero_refl := (carrierKernelPD π).zero_refl
  zero_symm := (carrierKernelPD π).zero_symm
  zero_trans := (carrierKernelPD π).zero_trans

theorem omega_relation {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) :
    OmegaCodex.ZeroEquivalence.ZeroRel (omegaCarrierKernel π) x y ↔ π x = π y := Iff.rfl

theorem relation_correspondence {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) :
    (carrierKernelPD π).ZeroRel x y ↔ OmegaCodex.ZeroEquivalence.ZeroRel (omegaCarrierKernel π) x y := Iff.rfl

def SourceQuotient {Ω : Type u} {P : Type v} (π : Ω → P) :=
  OmegaCore.PrimitiveDifference.ResidualQuotient (carrierKernelPD π)
def OmegaQuotient {Ω : Type u} {P : Type v} (π : Ω → P) :=
  OmegaCodex.ZeroEquivalence.ResidualQuotient (omegaCarrierKernel π)
def sourceClass {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) : SourceQuotient π :=
  OmegaCore.PrimitiveDifference.classOf (carrierKernelPD π) x
def omegaClass {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) : OmegaQuotient π :=
  OmegaCodex.ZeroEquivalence.classOf (omegaCarrierKernel π) x

def toOmegaQuotient {Ω : Type u} {P : Type v} (π : Ω → P) : SourceQuotient π → OmegaQuotient π :=
  Quotient.lift (omegaClass π) (fun _ _ h => Quotient.sound h)
def fromOmegaQuotient {Ω : Type u} {P : Type v} (π : Ω → P) : OmegaQuotient π → SourceQuotient π :=
  Quotient.lift (sourceClass π) (fun _ _ h => Quotient.sound h)

theorem to_omega_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :
    toOmegaQuotient π (sourceClass π x) = omegaClass π x := rfl

theorem from_omega_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :
    fromOmegaQuotient π (omegaClass π x) = sourceClass π x := rfl

theorem quotient_left_inverse {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :
    fromOmegaQuotient π (toOmegaQuotient π q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  rfl

theorem quotient_right_inverse {Ω : Type u} {P : Type v} (π : Ω → P) (q : OmegaQuotient π) :
    toOmegaQuotient π (fromOmegaQuotient π q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  rfl

theorem source_class_eq_iff_carrier {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) :
    sourceClass π x = sourceClass π y ↔ π x = π y := by
  have h := OmegaCodex.ZeroEquivalence.classOf_eq_iff_zeroRel (omegaCarrierKernel π) x y
  constructor
  · intro eq
    exact h.mp (congrArg (toOmegaQuotient π) eq)
  · intro eq
    exact congrArg (fromOmegaQuotient π) (h.mpr eq)

theorem collision_classes {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) (h : π x = π y) :
    sourceClass π x = sourceClass π y :=
  (source_class_eq_iff_carrier π x y).mpr h

theorem separation_classes {Ω : Type u} {P : Type v} (π : Ω → P) (x y : Ω) (h : π x ≠ π y) :
    sourceClass π x ≠ sourceClass π y :=
  fun eq => h ((source_class_eq_iff_carrier π x y).mp eq)

def sourceKey {Ω : Type u} {P : Type v} (π : Ω → P) : SourceQuotient π → P :=
  OmegaCodex.ZeroEquivalence.unaryFactor (OmegaCore.PrimitiveDifference.zeroSetoid (carrierKernelPD π)) π
    (fun _ _ h => h)
def omegaKey {Ω : Type u} {P : Type v} (π : Ω → P) : OmegaQuotient π → P :=
  OmegaCodex.ZeroEquivalence.unaryFactor (OmegaCodex.ZeroEquivalence.zeroSetoid (omegaCarrierKernel π)) π
    (fun _ _ h => h)

theorem source_key_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :
    sourceKey π (sourceClass π x) = π x := rfl
theorem omega_key_mk {Ω : Type u} {P : Type v} (π : Ω → P) (x : Ω) :
    omegaKey π (omegaClass π x) = π x := rfl

theorem key_correspondence {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :
    sourceKey π q = omegaKey π (toOmegaQuotient π q) := by
  refine Quotient.inductionOn q ?_
  intro x
  rfl

theorem source_key_injective {Ω : Type u} {P : Type v} (π : Ω → P) (q r : SourceQuotient π) :
    sourceKey π q = sourceKey π r ↔ q = r := by
  refine Quotient.inductionOn₂ q r ?_
  intro x y
  exact (source_class_eq_iff_carrier π x y).symm

theorem source_key_realized {Ω : Type u} {P : Type v} (π : Ω → P) (q : SourceQuotient π) :
    ∃ x : Ω, π x = sourceKey π q := by
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x,rfl⟩

def sourceReadout {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) : SourceQuotient π → Bool :=
  OmegaCodex.ZeroEquivalence.unaryFactor (OmegaCore.PrimitiveDifference.zeroSetoid (carrierKernelPD π))
    (inducedEvaluator π e) (fun _ _ h => kernel_constancy π e h)
def omegaReadout {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) : OmegaQuotient π → Bool :=
  OmegaCodex.ZeroEquivalence.unaryFactor (OmegaCodex.ZeroEquivalence.zeroSetoid (omegaCarrierKernel π))
    (inducedEvaluator π e) (fun _ _ h => kernel_constancy π e h)

theorem source_readout_mk {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (x : Ω) :
    sourceReadout π e (sourceClass π x) = inducedEvaluator π e x := rfl
theorem omega_readout_mk {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (x : Ω) :
    omegaReadout π e (omegaClass π x) = inducedEvaluator π e x := rfl

theorem readout_correspondence {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (q : SourceQuotient π) :
    sourceReadout π e q = omegaReadout π e (toOmegaQuotient π q) := by
  refine Quotient.inductionOn q ?_
  intro x
  rfl

theorem source_readout_unique {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool)
    (F : SourceQuotient π → Bool) (hF : ∀ x, F (sourceClass π x) = inducedEvaluator π e x) :
    F = sourceReadout π e :=
  OmegaCodex.ZeroEquivalence.unaryFactor_unique
    (OmegaCore.PrimitiveDifference.zeroSetoid (carrierKernelPD π))
    (inducedEvaluator π e) (fun _ _ h => kernel_constancy π e h) F hF

theorem source_readout_from_key {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) (q : SourceQuotient π) :
    sourceReadout π e q = e (sourceKey π q) := by
  refine Quotient.inductionOn q ?_
  intro x
  rfl

theorem empty_source_quotient {P : Type v} (π : Empty → P) :
    ¬ Nonempty (SourceQuotient π) := by
  rintro ⟨q⟩
  refine Quotient.inductionOn q ?_
  intro x
  cases x

theorem empty_omega_quotient {P : Type v} (π : Empty → P) :
    ¬ Nonempty (OmegaQuotient π) :=
  fun ⟨q⟩ => empty_source_quotient π ⟨fromOmegaQuotient π q⟩

theorem source_quotient_subsingleton_iff {Ω : Type u} {P : Type v} (π : Ω → P) :
    Subsingleton (SourceQuotient π) ↔ ∀ x y, π x = π y := by
  constructor
  · intro h x y
    exact (source_class_eq_iff_carrier π x y).mp (h.elim _ _)
  · intro h
    have ht := (OmegaCodex.ZeroEquivalence.quotient_subsingleton_iff (omegaCarrierKernel π)).mpr h
    constructor
    intro q r
    have eq := congrArg (fromOmegaQuotient π) (ht.elim (toOmegaQuotient π q) (toOmegaQuotient π r))
    simpa only [quotient_left_inverse] using eq

end WitnessedDifference.LggrICarrierKernel
