import WitnessedDifference.LggrILocalQuotient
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
end WitnessedDifference.LggrICarrierKernel
#print axioms WitnessedDifference.LggrICarrierKernel.Source.carrierKernelPD_zeroRel
#print axioms WitnessedDifference.LggrICarrierKernel.Source.kernel_constancy
#print axioms WitnessedDifference.LggrICarrierKernel.E17_carrier_collision_induces_zero_relation
#print axioms WitnessedDifference.LggrICarrierKernel.E17_carrier_cannot_separate_witness
