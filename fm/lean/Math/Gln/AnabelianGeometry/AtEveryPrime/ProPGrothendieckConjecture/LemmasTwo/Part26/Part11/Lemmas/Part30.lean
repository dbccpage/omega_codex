import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part30
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01


noncomputable section

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open IntermediateField ProPGrothendieck.MarkedExtensions₂.M
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint PreservesValuationSubring₃)

theorem uniformApprox_holds_atEveryPrime : CurveUnramifiedAlmostEverywhereAtEveryPrime := by
  intro q _ K κ F _ _ _ _ _ _ _ _ C _ cv
  classical
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  let _ : Algebra K F := ((algebraMap κ F).comp (algebraMap K κ)).toAlgebra
  have : IsScalarTower K κ F := .of_algebraMap_eq fun _ => rfl
  have := cv.2.2.2.1
  obtain ⟨x, hx, ht, _⟩ := exists_transcendental_isAlgebraic_adjoin₂ cv
  obtain ⟨c, hc⟩ := decomposition_surjective_at_gauss_points q cv hx ht
  obtain ⟨t, e⟩ := cv.1
  obtain ⟨y, hy, xy⟩ := exists_primitive_element_finset (κ := κ) x t
  replace hy : y ∈ C := (adjoin_le_iff.2 (Set.insert_subset hx (e ▸ subset_adjoin _ _))) hy
  rw [← adjoin_le_iff, e] at xy
  obtain ⟨c', hc'⟩ := powerBasisAtGaussPoints_of_gaussPoints gaussPoints_holds irreducibilitySpreadsOut_holds κ F x ht y (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨{⟨x, hx⟩, ⟨y, hy⟩}, insert (q : κ)⁻¹ (c ∪ c'), fun O a s m hi as fx l hl u v uv => ?_⟩
  rw [Finset.coe_insert, Finset.coe_union, Set.insert_subset_iff, Set.union_subset_iff] at m
  have ax : a x = x := fx ⟨x, hx⟩ (by simp)
  have ay : a y = y := fx ⟨y, hy⟩ (by simp)
  obtain ⟨R, gs⟩ := (gaussPoints_holds κ F x ht O).1
  clear fx e t
  obtain ⟨t, e, rfl⟩ : ∃ t : Finset F, (t : Set F) = {x, y} ∧ adjoin κ (t : Set F) = C :=
    ⟨{x, y}, by simp, by simpa using le_antisymm (adjoin_le_iff.2 (Set.insert_subset hx (Set.singleton_subset_iff.2 hy))) xy⟩
  let E := adjoin K (t : Set F)
  have : Algebra.IsAlgebraic E F := SurfaceActionWeightCriterion.isAlgebraic_of_mem_algebraicClosure (adjoin κ (t : Set F)) fun z => (adjoin_le_iff (T := (algebraicClosure E F).toSubfield.toIntermediateField fun b : κ =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := K) b).algebraMap (A := F)).tower_top E))).2 (fun w h => (algebraicClosure E F).algebraMap_mem ⟨w, subset_adjoin _ _ h⟩) z.2
  have := isGalois_of_isAlgClosed_of_charZero E
  obtain ⟨ρ, ρ', c1, c2, e1, e2⟩ := AbsoluteGenusZero.geometric_group_eq_of_algebraic_constants (k := K) (k' := κ) (t := t) (M := E) rfl
  have pl : ∀ V : ValuationSubring F, IsPlaceTrivialOnConstants K V ↔ IsPlaceTrivialOnConstants κ V := fun V => and_congr_right fun _ => forall_congr' fun x => imp_congr_left (SurfaceActionWeightCriterion.isAlgebraic_iff_of_algebraic_base x).symm
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift R ((adjoin κ (t : Set F)).toSubfield.toIntermediateField (K := E) fun z =>
      (adjoin_le_iff (T := (adjoin κ (t : Set F)).restrictScalars K)).2 (subset_adjoin κ _) z.2)
    (AlgEquiv.ofRingEquiv (f := a) fun z => ringEquiv_fixes_adjoin_of_fixes_generators a _ (fun b : K => (as _).trans (congrArg _ (s.commutes b))) (by rw [e]; rintro _ (rfl | rfl) <;> assumption) z.1 z.2)
    fun w b => valuation_sub_lt_one_of_isInertiaMap_adjoin gaussPoints_holds ht gs (hc' O R m.2.2 gs).2 (hc' O R m.2.2 gs).1 a s as hi ax ay w (xy b)
  obtain ⟨g, hg⟩ := exists_galois_eq_ringAut (C := adjoin κ (t : Set F)) (a⁻¹ * (τ : RingAut F)) fun z h => (congrArg a.symm (t2 z h)).trans (a.symm_apply_apply z)
  replace hg (z) : τ z = a (g.1 z) := by rw [hg]; exact (a.apply_symm_apply _).symm
  obtain ⟨d, hd, n⟩ := hc O R m.2.1 gs (g⁻¹ * u * g⁻¹⁻¹)
  obtain ⟨n', n1, n2⟩ := (normal_map_Nu E ∅ q).conj_mem _ ⟨_, map_mem_maxProPUnramifiedKernel₂ (fun V => (pl V).2) ρ c1 e1 n, rfl⟩ τ
  have k : ∀ z, (v * (ρ' n')⁻¹).1 (τ z) = τ (d.1 z) := fun z => by
    obtain ⟨z, rfl⟩ := (d⁻¹ * (g⁻¹ * u * g⁻¹⁻¹)).1.surjective z
    have : (ρ' n').1 (τ z) = τ ((d⁻¹ * (g⁻¹ * u * g⁻¹⁻¹)).1 z) := by
      rw [e2, show n'.1 = _ from n2, ← e1]
      exact congrArg (fun w => τ ((ρ _).1 w)) (τ.symm_apply_apply z)
    rw [← this]
    simp [hg, uv]
  have i := gauss_inertia_mem_maxProPUnramifiedKernel q ht gs m.1 (d⁻¹ * (v * (ρ' n')⁻¹)) fun w b => by
    obtain ⟨z, rfl⟩ := τ.surjective w
    have zm := (MarkedExtensions₂.B.apply_mem_iff_of_valuation_sub_pow_lt_one one_ne_zero (by simpa using t1) z).1 b
    have j := @SurfaceActionWeightCriterion.valuation_map_lt_one_iff_of_kp _ _ R d.1.toRingEquiv hd
    refine j.1 ?_
    rw [map_sub, show d.1.toRingEquiv ((d⁻¹ * (v * (ρ' n')⁻¹)).1 (τ z)) = τ (d.1 z) from (d.1.apply_symm_apply _).trans (k z), ← sub_sub_sub_cancel_right _ _ (d.1.toRingEquiv z), ← map_sub]
    exact R.valuation.map_sub_lt (t1 _ ((hd z).2 zm)) (j.2 (t1 z zm))
  have a1 := hl.2.2 _ (mul_mem i (map_mem_maxProPUnramifiedKernel₂ (fun V => (pl V).1) ρ' c2 e2 n1))
  have a2 := hl.2.2 _ n
  rw [mul_assoc, inv_mul_cancel_right, hl.2.1] at a1
  rw [hl.2.1, conj_invariant_of_hasTopPowerWeightCofinally hl] at a2
  exact add_left_cancel (a1.trans a2.symm)

end ProPGrothendieck.MotivicMarkedExtensions.T1.K
