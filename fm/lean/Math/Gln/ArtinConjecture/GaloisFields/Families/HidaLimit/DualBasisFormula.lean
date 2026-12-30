import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Polynomial
namespace ArtinGaloisProofs.F11_one

attribute [local instance] FractionRing.liftAlgebra in
theorem dual_formula {B Z : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [CharZero B]
    [CommRing Z] [IsDomain Z] [Algebra B Z] [Module.Finite B Z] [FaithfulSMul B Z]
    (t : Z) (ht : (minpoly B t).natDegree = Module.finrank B Z) (f : FractionRing Z)
    (hf : IsIntegral Z f) :
    ∃ g : B[X], g.natDegree < Module.finrank B Z ∧
      algebraMap Z (FractionRing Z) (aeval t (derivative (minpoly B t))) * f =
        algebraMap Z (FractionRing Z) (aeval t g) := by
  let K := FractionRing B
  let L := FractionRing Z
  have hI : IsIntegral B t := IsIntegral.of_finite B t
  have hm : (minpoly B t).Monic := minpoly.monic hI
  have hd : 0 < (minpoly B t).natDegree := minpoly.natDegree_pos hI
  haveI : Algebra.IsAlgebraic B Z := Algebra.IsIntegral.isAlgebraic
  have hr : Module.finrank K L = Module.finrank B Z := IsFractionRing.finrank_eq B K Z L
  haveI : FiniteDimensional K L := Module.finite_of_finrank_pos (by rw [hr, ← ht]; exact hd)
  set x : L := algebraMap Z L t with hx
  have hIx : IsIntegral B x := hI.map (IsScalarTower.toAlgHom B Z L)
  have hmx : minpoly B x = minpoly B t :=
    minpoly.algebraMap_eq (IsFractionRing.injective Z L) t
  have hKx : minpoly K x = (minpoly B t).map (algebraMap B K) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hIx, hmx]
  have htop : Algebra.adjoin K {x} = ⊤ := by
    have h1 : Module.finrank K (IntermediateField.adjoin K {x}) = Module.finrank K L := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x), hKx, hm.natDegree_map, ht, hr]
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)]
    exact Algebra.toSubmodule_eq_top.1 (Submodule.eq_top_of_finrank_eq ((Subalgebra.finrank_toSubmodule _).trans h1))
  haveI : Algebra.IsIntegral B Z := Algebra.IsIntegral.of_finite B Z
  have hfB : IsIntegral B f := isIntegral_trans f hf
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective B K)
  haveI : Algebra.IsSeparable K L := inferInstance
  have hmem : f ∈ (Algebra.traceForm K L).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin B {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    have hyI : IsIntegral B y := adjoin_le_integralClosure hIx hy
    have htr := Algebra.isIntegral_trace (L := K) (hfB.mul hyI)
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 htr
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨z, hz⟩
  rw [traceForm_dualSubmodule_adjoin B K htop hIx] at hmem
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.1 hmem
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨g, rfl⟩ := ha
  have hdK : aeval x (derivative (minpoly K x)) = algebraMap Z L (aeval t (derivative (minpoly B t))) := by
    rw [hKx, derivative_map, aeval_map_algebraMap, hx, aeval_algebraMap_apply]
  have hd0 : aeval x (derivative (minpoly K x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)
  refine ⟨g %ₘ minpoly B t, ?_, ?_⟩
  · rw [← ht]
    exact natDegree_modByMonic_lt g hm (minpoly.ne_one B t)
  · rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval B t), ← hdK, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hd0, one_mul, hx]
    exact aeval_algebraMap_apply L t g
end ArtinGaloisProofs.F11_one
