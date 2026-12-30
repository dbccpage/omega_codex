import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeightsLemmas.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.FunctionFieldGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CyclotomicCharacter.SubPadicFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower

namespace ProPGrothendieck.SO.CyclotomicWeightsLemmas
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR
theorem cyclotomicWeightAuxiliary_holds : CyclotomicWeightAuxiliary := by
  intro p _ Y k Ω E _ _ _ _ _ _ _ j π sp hj ij hπ ho hk gc
  have : CharZero k := let ⟨F, _, _, _, ⟨j⟩⟩ := sp; have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective; j.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  have : IsGalois k Ω := {}
  refine ⟨exists_not_isOfFinOrder_cyclotomicCharacter_subPadic Y.odd sp, fun e c o => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  have ι := (emb p Ω _ sp).1
  obtain ⟨T, B, t1, -, t3⟩ := curve_group_fixes_function_field_generators p Y Ω _ E j π κ (sg_tp_generators Y) Y.sf ι hj ij hπ ho hk hκ gc
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p Ω
  obtain ⟨τ, v⟩ := t3 e
  rw [show c = κ e from funext fun y => ij ((o y).trans (hκ e y).symm)]
  exact (h2_action_iff_forall_om_comp_eq_mul Y.a Y.b _ _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ι T t1 hζ (σ := (π e).toRingEquiv) (τ := τ) ⟨v.1, v.2.1, by simp⟩)
end ProPGrothendieck.SO.CyclotomicWeightsLemmas
