import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.GeometricPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Localisation

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise

theorem exists_finiteDimensional_cu (fn : ProPGrothendieck.SurfaceActionWeightCriterion.SurfaceGroupTowerFiniteness) {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (ex : Z.IsExactOpenImage) (T : BranchedGaloisCover (Qb p) Y.Q) (hT : T.IsFreeOnPlacesWithGenus Y.g) (U : OpenSubgroup Z.E)
    (hU : ∀ e ∈ U, ∃ τ, T.LiesOverWithActionFixing (Z.pr e) τ (Z.κ e) ∅) : ∃ k : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] k ∧
      SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : Qb p ≃ₐ[k] Qb p) c => ∃ e, ⇑σ = Z.pr e ∧ c = Z.κ e := by
  have o1 : IsOpen (U.toSubgroup.map Z.pr : Set (padicAbsGaloisGroup p)) := by
    have : Finite (_ ⧸ Z.pr.range) := Subgroup.quotient_finite_of_isOpen _ ex.2
    have : Finite (_ ⧸ (U.toSubgroup ⊔ Z.pr.ker)) := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono le_sup_left U.isOpen)
    have : (U.toSubgroup.map Z.pr).FiniteIndex := ⟨by
      rw [Subgroup.index_map]
      exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite⟩
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.isClosed.isCompact.image Z.con.2.2).isClosed
  obtain ⟨k, hk, h0⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (o1.mem_nhds (one_mem _))
  refine ⟨k, hk, ?_⟩
  let E := k.fixingSubgroup.comap Z.pr
  have : CompactSpace E := isCompact_iff_compactSpace.1 (k.fixingSubgroup_isClosed.preimage Z.con.2.2).isCompact
  let π : E →* (Qb p ≃ₐ[k] Qb p) := k.fixingSubgroupEquiv.toMonoidHom.comp (Z.pr.subgroupComap _)
  have pe : ∀ e y, π e y = Z.pr e.1 y := fun _ _ => rfl
  let j : Y.Q →* E := Z.j.codRestrict E fun q => by
    show Z.pr (Z.j q) ∈ k.fixingSubgroup
    rw [(Z.inn 1 q).2]
    exact one_mem _
  have jc : Continuous j := Z.con.1.subtype_mk _
  have ji : Function.Injective j := fun _ _ h => Z.con.2.1 (congrArg Subtype.val h)
  have pk : π.ker = j.range := by
    ext e
    have : e ∈ j.range ↔ e.1 ∈ Z.j.range := exists_congr fun _ => Subtype.ext_iff
    rw [this, ← ex.1]
    simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff, pe, AlgEquiv.one_apply]
  have pc : Continuous π := continuous_of_isLocallyConstant_action (af := MulSemiringAction.toRingAut (Qb p ≃ₐ[k] Qb p) (Qb p)) (fun a b h => AlgEquiv.ext fun z => DFunLike.congr_fun h z)
    (fun z => stabilizer_isOpen_of_isIntegral (K := k) z) π fun z => (isLocallyConstant_algEquiv_apply₄ z).comp_continuous (Z.con.2.2.comp continuous_subtype_val)
  have ps : Function.Surjective π := fun σ => by
    obtain ⟨⟨s, hs⟩, rfl⟩ := k.fixingSubgroupEquiv.surjective σ
    obtain ⟨e, -, rfl⟩ := h0 hs
    exact ⟨⟨e, hs⟩, rfl⟩
  obtain ⟨Ω, _, _, _, M, θ, i, hC, ic, is, ik, ie⟩ := fn p Y k E j π (Z.κ.comp E.subtype) ⟨Y.odd, fun N h _ => Y.pro ⟨N, h⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩ Y.sf ⟨RingHom.id _⟩
    jc ji pc ps pk (fun e q => Subtype.ext (Z.inn e.1 q).1) T hT (by
      rintro ⟨e, he⟩
      obtain ⟨u, hu, a⟩ := h0 he
      obtain ⟨τ, a1, a2, -⟩ := hU u hu
      obtain ⟨q, a3⟩ := ex.1.le (show e * u⁻¹ ∈ Z.pr.ker by simp [a])
      refine ⟨T.af q * τ, fun c => ?_, fun d z => ?_, by simp⟩
      · rw [RingAut.mul_apply, a1, T.lin.1, a]
        rfl
      · have : Z.κ e d = q * Z.κ u d * q⁻¹ := by rw [← eq_mul_inv_iff_mul_eq.1 a3, map_mul, kappa_j_eq_mulAut_conj]; rfl
        show T.af q (τ _) = T.af (Z.κ e d) (T.af q (τ z))
        rw [a2, this, ← RingAut.mul_apply (T.af q), ← RingAut.mul_apply (T.af _) (T.af q), ← map_mul, ← map_mul, inv_mul_cancel_right])
  obtain ⟨h, hh, h1, h2, h3⟩ := exists_geometric_surjective_hom jc ji pk ic is ik ie
  refine ⟨Ω, _, _, inferInstance, M, θ, h, hC, h1, h2, h3, ?_⟩
  rintro s σ c a ⟨e, a1, rfl⟩
  obtain ⟨q, a2⟩ := ex.1.le (show (i s).1 * e⁻¹ ∈ Z.pr.ker by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact AlgEquiv.ext fun y => θ.injective (((ie s y).trans (a y).symm).trans (congrArg θ (congrFun a1 y))))
  refine ⟨q, fun u v a3 => Z.con.2.1 ?_⟩
  have b : ∀ w, Z.j (h w) = (i w.1).1 := fun w => congrArg Subtype.val (hh w)
  rw [map_mul, map_mul, map_inv, (Z.inn _ _).1, a2, b, b, a3]
  simp [mul_assoc]

theorem unramified_curve_of_change_of_constants : ProPGrothendieck.SurfaceActionWeightCriterion.SurfaceGroupTowerFiniteness → ProPGrothendieck.SurfaceActionWeightCriterion.ExactQuotientAction → ProPGrothendieck.SurfaceActionWeightCriterion.DecompositionLocalConj → ProPGrothendieck.SurfaceActionWeightCriterion.CurveChangeOfConstants → ProPGrothendieck.SurfaceActionWeightCriterion.PropertyOfTowerActionAtPlace := by
  rintro fn qu lo cb p _ Y Z W K _ _ _ _ _ F D π cv pc ps pe hP hF hn V hV ⟨T, hT, hB⟩
  obtain ⟨U, hU⟩ := hB ∅
  obtain ⟨Z', ex, l1, l2⟩ := qu p Y Z _ (lo p Y Z W V hV).1
  obtain ⟨U', hU'⟩ := l2.2 U
  obtain ⟨k, hk, C⟩ := exists_finiteDimensional_cu fn Z' ex T hT U' fun e he => by
    obtain ⟨e', a1, a2, a3, a4⟩ := hU' e trivial he
    exact a3 ▸ a4 ▸ hU e' a1 a2
  let c := constantsRingEquiv W.X K
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[p] k
  have hc : ∀ a : k, c a ∈ K⟮c α⟯ := fun a => by
    have : ℚ_[p]⟮α⟯ ≤ (K⟮c α⟯.toSubfield.comap (c.toRingHom.comp (algebraMap k _))).toIntermediateField fun r => by
        have : c (algebraMap ℚ_[p] k r) = algebraMap K _ (algebraMap ℚ_[p] K r) := Subtype.ext
          ((IsScalarTower.algebraMap_apply ℚ_[p] (Qb p) W.X.Ω r).symm.trans (IsScalarTower.algebraMap_apply ℚ_[p] K W.X.Ω r))
        show c (algebraMap ℚ_[p] k r) ∈ K⟮c α⟯
        rw [this]
        exact IntermediateField.algebraMap_mem _ _ := adjoin_simple_le_iff.2 (mem_adjoin_simple_self K _)
    exact this (hα ▸ mem_top)
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : IsAlgClosure k (Qb p) := ⟨inferInstance, inferInstance⟩
  refine ⟨K⟮c α⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _),
    cb p Y.Q k _ K⟮c α⟯ _ ((c.toRingHom.comp (algebraMap k _)).codRestrict _ hc) c _ _ (fun _ => rfl) ?_ C⟩
  rintro σ σ' d h ⟨e, a1, a2, a3⟩
  obtain ⟨e', -, b1, b2⟩ := l1.1 e ((mem_de_iff_forall_mem_iff W).2 fun y => pe e y ▸ a1 y)
  refine ⟨e', funext fun y => W.X.c.injective ?_, b2 ▸ conj_iff_eq_action.1 a3⟩
  rw [b1, pr_eq_res_pi W, c_res_eq_apply_c, ← pe, ← constantsRingEquiv_coe W.X K, ← constantsRingEquiv_coe W.X K, ← a2]
  exact congrArg _ (h y)
end ProPGrothendieck.SurfaceActionWeightCriterion
