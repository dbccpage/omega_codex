import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.ComponentSums.FieldStatements

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem valuationRingExtends_holds : ComponentSums.valuationRingExtends := by
  intro K Ω _ _ ι P
  obtain ⟨O, h1, h2⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp P.subtype)
  refine ⟨O, le_antisymm (fun a ha => ?_) fun a ha => h1 ⟨a, ha⟩⟩
  by_contra hn
  have hi : a⁻¹ ∈ P := (P.mem_or_inv_mem a).resolve_left hn
  have h0 : a ≠ 0 := fun h => hn (h ▸ P.zero_mem)
  have hu : IsUnit ((ι.comp P.subtype).codRestrict O.toSubring h1 ⟨a⁻¹, hi⟩) :=
    IsUnit.of_mul_eq_one ⟨ι a, ha⟩ (Subtype.ext (by
      change ι a⁻¹ * ι a = 1
      rw [← map_mul, inv_mul_cancel₀ h0, map_one]))
  obtain ⟨b, hb⟩ := (h2.1 _ hu).exists_right_inv
  have h3 : a⁻¹ * (b : K) = 1 := congrArg Subtype.val hb
  have h4 : a = b := by
    rw [← mul_one a, ← h3, mul_inv_cancel_left₀ h0]
  exact hn (h4 ▸ b.2)

open scoped IntermediateField in
theorem trdegOneIsFunctionField_holds : ComponentSums.trdegOneIsFunctionField := by
  intro k Ω _ _ _ _ _ R hfg htr u hu
  let f : RatFunc k →ₐ[k] R := (k⟮u⟯).val.comp (RatFunc.algEquivOfTranscendental u hu : RatFunc k →ₐ[k] k⟮u⟯)
  letI : Algebra (RatFunc k) R := f.toRingHom.toAlgebra
  haveI : IsScalarTower k (RatFunc k) R := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have hX : algebraMap (RatFunc k) R RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u hu
  refine ⟨inferInstance, inferInstance, ?_, hX⟩
  have h1 : AlgebraicIndependent k fun _ : PUnit.{1} => u := algebraicIndependent_unique_type_iff.mpr hu
  have h2 := h1.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [htr]; simp)
  have h3 := h2.isAlgebraic_field
  rw [Set.range_const] at h3
  haveI : Algebra.IsAlgebraic (RatFunc k) R :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq
      (RatFunc.algEquivOfTranscendental u hu : RatFunc k ≃+* k⟮u⟯) (RingHom.id R)
      (RatFunc.algEquivOfTranscendental u hu).surjective Function.injective_id rfl
  haveI : Algebra.EssFiniteType k R := IntermediateField.essFiniteType_iff.mpr hfg
  haveI : Algebra.EssFiniteType (RatFunc k) R := Algebra.EssFiniteType.of_comp k (RatFunc k) R
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
