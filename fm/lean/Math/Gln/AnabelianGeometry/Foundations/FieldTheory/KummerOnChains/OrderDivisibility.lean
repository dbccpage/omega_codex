import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.RationalValuation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G

open B HR Polynomial ChainInductionGaloisAction MoebiusCoordinateInTower MoebiusChainField ChainFixerTower GenusZeroSpecialisation

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

set_option maxHeartbeats 2000000 in
theorem orderDivisibleOfInertiaFixes_holds : OrderDivisibleOfInertiaFixes := by
  intro k _ l n a hk hl hl0 hn ha z S hc hz b N hb hN y hy0 hyfix P Q hP hQ hPQ W hfix
  subst hN
  set Z : MarkedLineTower l a := ⟨z, hz⟩ with hZdef
  set H := fx l a z with hHdef
  have hH : IsOpen (H : Set (MarkedLineGaloisGroup l a)) := by
    have hG : IsGalois (RatFunc k) (MarkedLineTower l a) := isGalois_proLTower _ _ _ _ _
    have hfd : FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) ({Z} : Set (MarkedLineTower l a))) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral Z)
    refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin (RatFunc k) ({Z} : Set (MarkedLineTower l a))))
    intro σ hσ hz'
    exact (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ Z (IntermediateField.mem_adjoin_simple_self _ Z)
  obtain ⟨zr, hzr⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  obtain ⟨hL, W', si, hsi, hsiy, hW'⟩ := LayerCanonicalGenerator.canon hl hl0 H hH W y hfix zr hzr
  have hR := chainFixedElementIsRational_of normalisedChainInTower_holds k l n a hk hl hl0 hn ha z S hc
  obtain ⟨-, -, -, -, hTz, -, -⟩ := normalisedChainInTower_holds k l n a hk hl hl0 hn ha z S hc
  set e := layerTowerEquiv H hL with he
  have hy' : e.symm y ≠ 0 := by
    intro h; apply hy0; rw [← e.apply_symm_apply y, h, map_zero]
  have hPQM : y ^ (l ^ b) * aeval Z Q = aeval Z P := by
    apply Subtype.ext
    rw [IntermediateField.coe_mul, IntermediateField.coe_pow, LayerValuationTransfer.aeval_coe, LayerValuationTransfer.aeval_coe]
    exact hPQ
  have hrat : ∀ x : towerLayerField H, ∃ P' Q' : k[X], Q' ≠ 0 ∧ aeval Z Q' ≠ 0 ∧ (x : MarkedLineTower l a) * aeval Z Q' = aeval Z P' := by
    intro x
    have hxf : ∀ σ : fx l a z, (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a) = x :=
      fun σ => (IntermediateField.mem_fixedField_iff _ _).1 x.2 σ σ.2
    obtain ⟨P', Q', hQz, hx⟩ := hR (x : MarkedLineTower l a) hxf
    have hQz' : aeval Z Q' ≠ 0 := fun h => hQz (by
      have h2 := congrArg (fun q : MarkedLineTower l a => (q : AlgebraicClosure (RatFunc k))) h
      simpa [LayerValuationTransfer.aeval_coe] using h2)
    refine ⟨P', Q', fun h => hQz (by rw [h, map_zero]), hQz', Subtype.ext ?_⟩
    rw [IntermediateField.coe_mul, LayerValuationTransfer.aeval_coe, LayerValuationTransfer.aeval_coe, hx, div_mul_cancel₀ _ hQz]
  have tlt : ∀ x : towerLayerField H, (KummerOrderDivisibility.below W').1.valuation x < 1 ↔ W.1.valuation (x : MarkedLineTower l a) < 1 := by
    intro x
    have h := LayerValuationTransfer.tr_le H hL W W' hW' 1 x
    simp only [map_one, OneMemClass.coe_one] at h
    rw [← not_le, ← not_le, h]
  have hcst : ∀ c : k, ((algebraMap k (MarkedLineTower l a) c : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) =
      algebraMap k (AlgebraicClosure (RatFunc k)) c := fun c => by rw [← cK_eq_algebraMap, coe_cK₂]
  constructor
  · intro c hcv
    have hcv' : W.1.valuation (Z - algebraMap k (MarkedLineTower l a) c) < 1 := hcv
    have ha0 : Z - algebraMap k (MarkedLineTower l a) c ≠ 0 := by
      intro h
      apply KummerCoordinateInTower.ne_algebraMap_of_TC₂ z hTz c
      have h2 := congrArg (fun q : MarkedLineTower l a => (q : AlgebraicClosure (RatFunc k))) h
      simp only [AddSubgroupClass.coe_sub, ZeroMemClass.coe_zero, hcst] at h2
      exact sub_eq_zero.1 h2
    have hpos : 0 < W.1.valuation (Z - algebraMap k (MarkedLineTower l a) c) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0)
    have hmemt : Z - algebraMap k (MarkedLineTower l a) c ∈ IntermediateField.fixedField H :=
      (IntermediateField.mem_fixedField_iff _ _).2 (fun σ hσ => by
        rw [map_sub, show σ Z = Z from hσ hz, ← cK_eq_algebraMap, deck_apply_cK])
    set tF : towerLayerField H := ⟨Z - algebraMap k (MarkedLineTower l a) c, hmemt⟩ with htF
    have hunif : IsUnif (KummerOrderDivisibility.below W') tF := by
      refine ⟨(tlt tF).2 hcv', fun x hx => ?_⟩
      rw [LayerValuationTransfer.tr_le H hL W W' hW']
      have hx' := (tlt x).1 hx
      obtain ⟨P', Q', hQ', hQz', hxr⟩ := hrat x
      by_cases hP' : P' = 0
      · have hx0 : (x : MarkedLineTower l a) = 0 := by
          rw [hP', map_zero] at hxr
          exact (mul_eq_zero.1 hxr).resolve_right hQz'
        rw [hx0, map_zero]; exact zero_le'
      · rw [RationalFunctionValuationAtValue.val_rat_fin W Z c hcv' ha0 P' Q' hP' hQ' _ hxr] at hx' ⊢
        exact LayerValuationTransfer.zpow_le_self _ hpos hcv' _ hx'
    set m : ℤ := (P.rootMultiplicity c : ℤ) - (Q.rootMultiplicity c : ℤ) with hm
    have het : e (algebraMap (towerLayerField H) (twT k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H)) tF) =
        Z - algebraMap k (MarkedLineTower l a) c := layerTowerEquiv_alg H hL tF
    have h1 : e ((e.symm y) ^ (l ^ b) *
        algebraMap (towerLayerField H) (twT k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H)) tF ^ (-m)) =
        y ^ (l ^ b) * (Z - algebraMap k (MarkedLineTower l a) c) ^ (-m) := by
      rw [map_mul, map_pow, map_zpow₀, RingEquiv.apply_symm_apply, het]
    have hval : W.1.valuation (y ^ (l ^ b) * (Z - algebraMap k (MarkedLineTower l a) c) ^ (-m)) = 1 := by
      rw [map_mul, map_zpow₀, RationalFunctionValuationAtValue.val_rat_fin W Z c hcv' ha0 P Q hP hQ _ hPQM,
        ← zpow_add₀ (ne_of_gt hpos), add_neg_cancel, zpow_zero]
    have hu : W'.1.valuation ((e.symm y) ^ (l ^ b) *
        algebraMap (towerLayerField H) (twT k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H)) tF ^ (-m)) = 1 := by
      rw [LayerValuationTransfer.tr_one H hL W W' hW', h1]; exact hval
    exact KummerOrderDivisibility.pow_dvd_order_of_kummer_generator_fixes zr hzr W' si hsi (e.symm y) hy' hsiy tF hunif b m hu
  · intro hinf
    have hinf' : 1 < W.1.valuation Z := hinf
    have hav0 : W.1.valuation Z ≠ 0 := ne_of_gt (lt_trans zero_lt_one hinf')
    have hZ0 : Z ≠ 0 := fun h => by rw [h, map_zero] at hinf'; exact absurd hinf' (not_lt.2 zero_le')
    have hmemt : Z⁻¹ ∈ IntermediateField.fixedField H :=
      (IntermediateField.mem_fixedField_iff _ _).2 (fun σ hσ => by rw [map_inv₀, show σ Z = Z from hσ hz])
    set tF : towerLayerField H := ⟨Z⁻¹, hmemt⟩ with htF
    have ha1 : W.1.valuation Z⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hinf'
    have hapos : 0 < W.1.valuation Z⁻¹ := by rw [map_inv₀]; exact inv_pos.2 (zero_lt_iff.2 hav0)
    have hconv : ∀ n : ℤ, W.1.valuation Z ^ n = W.1.valuation Z⁻¹ ^ (-n) := fun n => by
      rw [map_inv₀, inv_zpow', neg_neg]
    have hunif : IsUnif (KummerOrderDivisibility.below W') tF := by
      refine ⟨(tlt tF).2 ha1, fun x hx => ?_⟩
      rw [LayerValuationTransfer.tr_le H hL W W' hW']
      have hx' := (tlt x).1 hx
      obtain ⟨P', Q', hQ', hQz', hxr⟩ := hrat x
      by_cases hP' : P' = 0
      · have hx0 : (x : MarkedLineTower l a) = 0 := by
          rw [hP', map_zero] at hxr
          exact (mul_eq_zero.1 hxr).resolve_right hQz'
        rw [hx0, map_zero]; exact zero_le'
      · rw [RationalFunctionValuationAtValue.val_rat_inf W Z hinf' P' Q' hP' hQ' _ hxr, hconv] at hx' ⊢
        exact LayerValuationTransfer.zpow_le_self _ hapos ha1 _ hx'
    set m : ℤ := (Q.natDegree : ℤ) - (P.natDegree : ℤ) with hm
    have het : e (algebraMap (towerLayerField H) (twT k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H)) tF) =
        Z⁻¹ := layerTowerEquiv_alg H hL tF
    have h1 : e ((e.symm y) ^ (l ^ b) *
        algebraMap (towerLayerField H) (twT k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H)) tF ^ (-m)) =
        y ^ (l ^ b) * (Z⁻¹) ^ (-m) := by
      rw [map_mul, map_pow, map_zpow₀, RingEquiv.apply_symm_apply, het]
    have hval : W.1.valuation (y ^ (l ^ b) * (Z⁻¹) ^ (-m)) = 1 := by
      rw [map_mul, map_zpow₀, RationalFunctionValuationAtValue.val_rat_inf W Z hinf' P Q hP hQ _ hPQM, hconv,
        ← zpow_add₀ (ne_of_gt hapos), hm]
      rw [show -((P.natDegree : ℤ) - (Q.natDegree : ℤ)) + -((Q.natDegree : ℤ) - (P.natDegree : ℤ)) = 0 by ring,
        zpow_zero]
    have hu : W'.1.valuation ((e.symm y) ^ (l ^ b) *
        algebraMap (towerLayerField H) (twT k (towerLayerField H) (AlgebraicClosure (RatFunc k)) l (layerPlaces₂ H)) tF ^ (-m)) = 1 := by
      rw [LayerValuationTransfer.tr_one H hL W W' hW', h1]; exact hval
    have hd := KummerOrderDivisibility.pow_dvd_order_of_kummer_generator_fixes zr hzr W' si hsi (e.symm y) hy' hsiy tF hunif b m hu
    have : (P.natDegree : ℤ) - (Q.natDegree : ℤ) = -m := by rw [hm]; ring
    rw [this]
    exact dvd_neg.2 hd

end G
end PadicSections
