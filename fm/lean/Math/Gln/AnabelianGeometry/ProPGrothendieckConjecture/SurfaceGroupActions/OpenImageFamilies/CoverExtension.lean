import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Classical
theorem isGalois_fixedField_top (F L : Type) [Field F] [Field L] [Algebra F L] [CharZero L] [Algebra.IsAlgebraic F L] : IsGalois (fixedField (⊤ : Subgroup (L ≃ₐ[F] L))) L := by
  set E := fixedField (⊤ : Subgroup (L ≃ₐ[F] L))
  have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := F) E
  have : CharZero E := (algebraMap E L).charZero
  have : Normal E L := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, by
    have fin : (Set.range fun g : L ≃ₐ[F] L => g x).Finite := ((minpoly F x).rootSet_finite L).subset (by
      rintro _ ⟨g, rfl⟩
      exact mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩)
    have hP (g : L ≃ₐ[F] L) : (∏ y ∈ fin.toFinset, (X - C y)).map (g : L →+* L) = ∏ y ∈ fin.toFinset, (X - C y) := by
      rw [Polynomial.map_prod]
      refine Finset.prod_equiv g.toEquiv (fun y => ?_) fun y _ => by simp
      simp only [Set.Finite.mem_toFinset]
      exact ⟨fun ⟨h, e⟩ => ⟨g * h, congrArg g e⟩, fun ⟨h, e⟩ => ⟨g⁻¹ * h, (congrArg g.symm e).trans (g.symm_apply_apply y)⟩⟩
    obtain ⟨P, e⟩ := (mem_lifts (f := algebraMap E L) _).1 ((lifts_iff_coeff_lifts (∏ y ∈ fin.toFinset, (X - C y))).2 fun n =>
      ⟨⟨_, (mem_fixedField_iff _ _).2 fun g _ => by have := congrArg (coeff · n) (hP g); rwa [coeff_map] at this⟩, rfl⟩)
    refine Splits.of_dvd (g := P.map (algebraMap E L)) ?_ ?_ (Polynomial.map_dvd _ (minpoly.dvd E x ?_))
    · rw [e]; exact Splits.prod fun y _ => Splits.X_sub_C y
    · rw [e]; exact (monic_prod_X_sub_C _ _).ne_zero
    · rw [← eval_map_algebraMap, e, eval_prod]
      exact Finset.prod_eq_zero (fin.mem_toFinset.2 ⟨1, rfl⟩) (by simp)⟩
  exact {}
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂ {L : Type} [Field L] {R : ValuationSubring L} {f : L} : R.valuation f < 1 ↔ f = 0 ∨ f⁻¹ ∉ R := by
  rw [← R.mem_nonunits_iff, R.mem_nonunits_iff_or]
theorem valuation_map_lt_one_iff_of_kp {L : Type} [Field L] {R : ValuationSubring L} {s : RingAut L} (h : PreservesValuationSubring₃ s R) {f : L} : R.valuation (s f) < 1 ↔ R.valuation f < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂, valuation_lt_one_iff_eq_zero_or_inv_notMem₂, ← map_inv₀, h, map_eq_zero]
theorem inertiaCentralisesGaussGroup_of_gaussPointExtension : InertiaLifting → GaussPointExtension → InertiaCentralisesGaussGroup := by
  intro _ gx p _ Y k _ _ _ T hT k₀ _ _ _ O π x rs hx R σ τ κ F gs ov al hF hi
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap k _).injective
  have ga := (ga_holds₂ k Y.Q T).1 ⊤
  have := isGalois_fixedField_top F T.KK
  set E := fixedField (⊤ : Subgroup (T.KK ≃ₐ[F] T.KK))
  have fe (s : RingAut T.KK) (h : ∀ z ∈ F, s z = z) (z : E) : s z = z := (mem_fixedField_iff _ _).1 z.2 (AlgEquiv.ofRingEquiv (f := s) fun a => h a a.2) trivial
  obtain ⟨t, t1, t2⟩ := exists_inertia_lift R ((fx k T.af ⊤).toSubfield.toIntermediateField (K := E) fun z => (ga _).2 fun d _ => fe _ (fun a m => (ga a).1 (hF a m).1 d trivial) z)
    (AlgEquiv.ofRingEquiv (f := τ) (fe τ fun a m => (hF a m).2)) hi
  obtain ⟨q, -, hq⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (τ⁻¹ * (t : RingAut T.KK)) fun z h => by
    have : t z = τ z := t2 z ((ga z).2 h)
    exact (congrArg τ.symm this).trans (τ.symm_apply_apply z)
  have e (z) : t z = τ (T.af q z) := by rw [hq]; exact (τ.apply_symm_apply _).symm
  refine ⟨(κ q)⁻¹, fun d hd => ?_⟩
  have : (κ (q * d * q⁻¹))⁻¹ * d = 1 := by
    rw [← inv_eq_one, mul_inv_rev, inv_inv]
    refine ((gx p Y k T hT k₀ O π x rs hx).2 R gs).2.2.1 _ fun w m => ?_
    obtain ⟨z, rfl⟩ := t.surjective w
    have zm : z ∈ R := by
      by_contra n
      have a : R.valuation z⁻¹ < 1 := valuation_lt_one_iff_eq_zero_or_inv_notMem₂.2 (.inr (by rwa [inv_inv]))
      have b := R.valuation.map_add_lt (t1 _ ((R.valuation_le_one_iff _).1 a.le)) a
      rw [sub_add_cancel, valuation_lt_one_iff_eq_zero_or_inv_notMem₂, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at b
      exact b.elim (fun c => n (c ▸ zero_mem _)) fun c => c m
    have c : T.af (κ (q * d * q⁻¹)) (t z) = t (T.af d z) := by
      rw [e, e, ← ov.2.1, ← RingAut.mul_apply (T.af (q * d * q⁻¹)), ← map_mul, ← RingAut.mul_apply (T.af q), ← map_mul, inv_mul_cancel_right]
    rw [← valuation_map_lt_one_iff_of_kp hd, map_sub, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left, c, ← sub_sub_sub_cancel_right _ _ (T.af d z), ← map_sub]
    exact R.valuation.map_sub_lt (t1 _ ((hd z).2 zm)) ((valuation_map_lt_one_iff_of_kp hd).2 (t1 z zm))
  rw [inv_mul_eq_one, map_mul, map_mul, map_inv] at this
  calc κ d = (κ q)⁻¹ * (κ q * κ d * (κ q)⁻¹) * (κ q)⁻¹⁻¹ := by group
    _ = _ := by rw [this]
end ProPGrothendieck.SurfaceActionWeightCriterion
