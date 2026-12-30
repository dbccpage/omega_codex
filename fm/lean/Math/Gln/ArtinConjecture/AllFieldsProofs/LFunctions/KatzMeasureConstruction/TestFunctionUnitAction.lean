import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureConstruction.TestFunctionReadings
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.AdditiveCharacter
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.HaarModulus
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzTestFunctionInvariance
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}
  {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ} [Algebra E K] {S : Set (FinitePlaceType K)}
  {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} {a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} {χ : Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ}

theorem valuation_eq_one_of_testFunction_ne_zero (hU : IsOpenIn U) (ha : ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1)
    (T : Set (FinitePlaceType K)) {y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)} (h : hA ι S T U a χ k y ≠ 0) {w : FinitePlaceType K} (hw : w ∈ S) :
    Valued.v (co w y) = 1 := by
  by_cases hy : InBox S T U a y
  · obtain ⟨x, -, hx⟩ := (box_iff S T U a ha y).1 hy
    rw [hx w hw]
    split_ifs <;> simp [map_inv₀, v_unit hU x.2]
  · exact absurd (dif_neg hy) h

theorem valued_mul_inv_le_one_of_inBox (hU : IsOpenIn U) (ha : ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1)
    (T : Set (FinitePlaceType K)) {y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)} (h : InBox S T U a y) {w : FinitePlaceType K} :
    Valued.v (co w y * (co w a.val)⁻¹) ≤ 1 := by
  obtain ⟨x, h1, hx⟩ := (box_iff S T U a ha y).1 h
  by_cases hw : w ∈ S
  · rw [show co w a.val = 1 from
      (congrArg (fun g : GL (Fin 1) (w.adicCompletion K) => g.val 0 0) (ha w hw)).trans (by simp), inv_one, mul_one, hx w hw]
    split_ifs <;> simp [map_inv₀, v_unit hU x.2]
  · exact h1 w hw

theorem testFunction_unit_action (hstd : Std ι E ιE) (hS : IsLevel ι E ιE K S) (hU : IsOpenIn U) (ha : ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1)
    (hχ : Cont χ) (hc : IsCrit ι E ιE χ k) (T : Set (FinitePlaceType K)) {g : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} (hg : g ∈ U) {c : ℂ}
    (hcg : (sm ι χ k (Matrix.GeneralLinearGroup.det g))⁻¹ = ι c) {y y' : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)}
    (h : ∀ w, co w y' = if w ∈ T then co w y * (co w g.val)⁻¹ else co w y * co w g.val) :
    hA ι S T U a χ k y' = c * hA ι S T U a χ k y := by
  have vg : ∀ w, Valued.v (co w y') = Valued.v (co w y) := fun w => by
    rw [h w]; split_ifs <;> simp [map_inv₀, v_unit hU hg]
  by_cases hy : InBox S T U a y
  · refine (testFunction_eq_mul_of_mul_components hstd hS hU ha hχ hc T hy hg (fun w _ => ?_) (fun w _ => h w) hcg).2
    rw [map_mul, vg, ← map_mul]; exact valued_mul_inv_le_one_of_inBox hU ha T hy
  · have hy' : ¬ InBox S T U a y' := fun hy' => hy (testFunction_eq_mul_of_mul_components hstd hS hU ha hχ hc T hy' (U.inv_mem hg) (c := c⁻¹)
      (fun w _ => by rw [map_mul, ← vg, ← map_mul]; exact valued_mul_inv_le_one_of_inBox hU ha T hy') (fun w _ => by
        have ne : co w g.val ≠ 0 := fun e => by simpa [e] using v_unit hU hg w
        rw [h w, co_inv]; split_ifs <;> field_simp) (by
        rw [map_inv₀, ← hcg, inv_inv]
        refine inv_eq_of_mul_eq_one_left ?_
        rw [← ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.smoothPart_mul, ← map_mul, mul_inv_cancel, map_one, ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues.smoothPart_one])).1
    rw [hA, dif_neg hy', hA, dif_neg hy, mul_zero]

theorem isLocallyConstant_testFunction (hstd : Std ι E ιE) (hS : IsLevel ι E ιE K S) (hU : IsOpenIn U) (ha : ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1)
    (hχ : Cont χ) (hc : IsCrit ι E ιE χ k) (T : Set (FinitePlaceType K)) : IsLocallyConstant (hA ι S T U a χ k) := by
  obtain ⟨M, hM, hlt, hlev⟩ := exists_level hS hU hχ hc.1
  have le1 : ∀ w : FinitePlaceType K, w.valuation K (M : K) ≤ 1 := fun w => by
    simpa using w.valuation_le_one (K := K) (M : 𝓞 K)
  have one : ∀ w ∈ S, co w a.val = 1 := fun w hw =>
    (congrArg (fun g : GL (Fin 1) (w.adicCompletion K) => g.val 0 0) (ha w hw)).trans (by simp)
  have step : ∀ y y', InBox S T U a y →
      (∀ w, Valued.v ((co w y' - co w y) * (co w a.val)⁻¹) ≤ w.valuation K (M : K)) →
      InBox S T U a y' ∧ hA ι S T U a χ k y' = hA ι S T U a χ k y := by
    intro y y' hy d
    have hv : ∀ w ∈ S, Valued.v (co w y) = 1 ∧ Valued.v (co w y') = 1 ∧
        Valued.v (co w y' - co w y) ≤ w.valuation K (M : K) := fun w hw => by
      have d' := d w
      rw [one w hw, inv_one, mul_one] at d'
      obtain ⟨x, -, hx⟩ := (box_iff S T U a ha y).1 hy
      have v1 : Valued.v (co w y) = 1 := by
        rw [hx w hw]; split_ifs <;> simp [map_inv₀, v_unit hU x.2]
      refine ⟨v1, ?_, d'⟩
      rw [← v1]
      exact Valuation.map_eq_of_sub_lt _ ((d'.trans_lt (hlt w hw)).trans_eq v1.symm)
    let gw : ∀ w : FinitePlaceType K, (w.adicCompletion K)ˣ := fun w =>
      if h : w ∈ S then
        if w ∈ T then Units.mk0 (co w y / co w y') (div_ne_zero
          (fun e => by simpa [e] using (hv w h).1) (fun e => by simpa [e] using (hv w h).2.1))
        else Units.mk0 (co w y' / co w y) (div_ne_zero
          (fun e => by simpa [e] using (hv w h).2.1) (fun e => by simpa [e] using (hv w h).1))
      else 1
    let z := ArtinAllFieldsLemmas.KatzArtinCriticality.glue hS.finite.toFinset gw
    have zS : ∀ w ∈ S, z.val w = if w ∈ T then co w y / co w y' else co w y' / co w y := fun w hw => by
      rw [ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply, if_pos (hS.finite.mem_toFinset.2 hw)]
      by_cases hT : w ∈ T <;> simp [gw, hw, hT]
    obtain ⟨hs, g, hg, eg⟩ := hlev z fun w => by
      by_cases hw : w ∈ S
      · obtain ⟨v1, v2, v3⟩ := hv w hw
        have n1 : co w y ≠ 0 := fun e => by simp [e] at v1
        have n2 : co w y' ≠ 0 := fun e => by simp [e] at v2
        rw [zS w hw]
        split_ifs
        · refine ⟨by simp [map_div₀, v1, v2], ?_⟩
          rw [div_sub_one n2, map_div₀, v2, div_one, Valuation.map_sub_swap]; exact v3
        · refine ⟨by simp [map_div₀, v1, v2], ?_⟩
          rw [div_sub_one n1, map_div₀, v1, div_one]; exact v3
      · rw [ArtinAllFieldsLemmas.KatzArtinCriticality.glue_apply, if_neg (mt hS.finite.mem_toFinset.1 hw)]
        simp
    have ed : Matrix.GeneralLinearGroup.det g = z := Units.ext ((glOne_det_val_eq_entry g).trans eg)
    refine (testFunction_eq_mul_of_mul_components hstd hS hU ha hχ hc T hy hg (fun w _ => ?_) (fun w hw => ?_) (c := 1)
      (by rw [ed, hs, inv_one, map_one])).imp_right fun e => e.trans (one_mul _)
    · have := Valued.v.map_add_le ((d w).trans (le1 w)) (valued_mul_inv_le_one_of_inBox hU ha T hy (w := w))
      rwa [← add_mul, sub_add_cancel] at this
    · obtain ⟨v1, v2, -⟩ := hv w hw
      have n1 : co w y ≠ 0 := fun e => by simp [e] at v1
      have n2 : co w y' ≠ 0 := fun e => by simp [e] at v2
      rw [show co w g.val = z.val w from congrArg (ArtinSoluble.Z.K.Ad.ev w) eg, zS w hw]
      split_ifs <;> field_simp
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun y => ?_
  have o : IsOpen (ArtinSoluble.Z.K.box (Set.univ : Set (FinitePlaceType K)) (0 : Unit → FiniteAdeles₆ K) (M : K)) :=
    (ArtinSoluble.Z.K.Ad.isClopen_box _ _ (Nat.cast_ne_zero.2 hM)).2
  have c : Continuous fun y' : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) => fun _ : Unit => ((y' - y) * a⁻¹.val) 0 0 :=
    continuous_pi fun _ => (((continuous_id.sub continuous_const).mul continuous_const).matrix_elem 0 0)
  filter_upwards [(o.preimage c).mem_nhds (x := y) (Set.mem_preimage.2 fun _ w _ => by rw [sub_self, zero_mul]; simp)] with y' hy'
  have d : ∀ w, Valued.v ((co w y' - co w y) * (co w a.val)⁻¹) ≤ w.valuation K (M : K) := fun w => by
    have := hy' () w trivial
    simp only [Pi.zero_apply] at this
    have e : ((y' - y) * a⁻¹.val) 0 0 w = (co w y' - co w y) * (co w a.val)⁻¹ := by
      change co w ((y' - y) * a⁻¹.val) = _
      rw [co_mul, co_inv]; simp [co]
    rw [show ((0 : FiniteAdeles₆ K) w) = 0 from rfl, sub_zero, e] at this
    exact this
  by_cases hy : InBox S T U a y
  · exact (step y y' hy d).2
  · rw [hA, dif_neg, hA, dif_neg hy]
    exact fun h => hy (step y' y h fun w => by
      rw [← neg_sub, neg_mul, Valuation.map_neg]; exact d w).1

theorem fourier_scale (hstd : Std ι E ιE) (hS : IsLevel ι E ιE K S) (hU : IsOpenIn U) (ha : ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1)
    (hχ : Cont χ) (hc : IsCrit ι E ιE χ k) {T : Set (FinitePlaceType K)} (hT : T ⊆ S) {g : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} (hg : g ∈ U) {c : ℂ}
    (hcg : (sm ι χ k (Matrix.GeneralLinearGroup.det g))⁻¹ = ι c) (l : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) :
    ArtinSoluble.X.Katz.ft T (hA ι S T U a χ k) (l * g.val) = c * ArtinSoluble.X.Katz.ft T (hA ι S T U a χ k) l := by
  let F : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ := fun l => (ArtinSoluble.X.Katz.integralMatricesOff T).indicator fun u =>
    hA ι S T U a χ k (ArtinSoluble.X.Katz.mix T u l) * ArtinSoluble.Z.K.psi K (-(ArtinSoluble.Z.K.idem T * (u * l).trace))
  have mem : ∀ u : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K), u ∈ ArtinSoluble.X.Katz.integralMatricesOff T ↔ ∀ w ∉ T, Valued.v (co w u) ≤ 1 := fun u =>
    forall₂_congr fun w _ => ⟨fun e => Valued.toNormedField.norm_le_one_iff.1 (e 0 0), fun e i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact Valued.toNormedField.norm_le_one_iff.2 e⟩
  have key : ∀ u, F (l * g.val) u = c * F l (u * g.val) := fun u => by
    have hm : u * g.val ∈ ArtinSoluble.X.Katz.integralMatricesOff T ↔ u ∈ ArtinSoluble.X.Katz.integralMatricesOff T := by
      simp only [mem, co_mul, map_mul, v_unit hU hg, mul_one]
    by_cases hu : u ∈ ArtinSoluble.X.Katz.integralMatricesOff T
    · simp only [F, Set.indicator_of_mem hu, Set.indicator_of_mem (hm.2 hu)]
      rw [testFunction_unit_action hstd hS hU ha hχ hc T hg hcg (y := ArtinSoluble.X.Katz.mix T (u * g.val) l) fun w => ?_, mul_assoc]
      · congr 4
        simp [Matrix.mul_apply, Matrix.trace]; ring
      · have ne : co w g.val ≠ 0 := fun e => by simpa [e] using v_unit hU hg w
        simp only [co_mix, co_mul]
        split_ifs <;> simp [ne]
    · simp [F, Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hm.1 hu)]
  have sF : ArtinSoluble.X.Katz.IsSchwartzBruhat₂ (F l) := by
    have z : ∀ u, u ∉ ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.lat K 1 → F l u = 0 := fun u hu => by
      by_contra ne
      obtain ⟨m, ne⟩ := (Set.indicator_apply_ne_zero.1 ne)
      refine hu ?_
      rw [← SetLike.mem_coe, ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.coe_lat]
      intro w _ i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      by_cases hw : w ∈ T
      · have := valuation_eq_one_of_testFunction_ne_zero hU ha T (left_ne_zero_of_mul ne) (hT hw)
        rw [co_mix, if_pos hw] at this
        exact Valued.toNormedField.norm_le_one_iff.2 this.le
      · exact m w hw 0 0
    refine ⟨?_, .intro ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.lat_cpt z⟩
    have l1 : IsLocallyConstant fun u => ArtinSoluble.Z.K.psi K (-(ArtinSoluble.Z.K.idem T * (u * l).trace)) :=
      (ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headPsi_holds K).1.1.comp_continuous
        ((continuous_const.mul (continuous_id.mul continuous_const).matrix_trace).neg)
    have cm : Continuous fun u : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) => ArtinSoluble.X.Katz.mix T u l :=
      ((continuous_const (y := ArtinSoluble.Z.K.idem T)).smul continuous_id).add continuous_const
    have l2 := ((isLocallyConstant_testFunction hstd hS hU ha hχ hc T).comp_continuous cm).comp₂ l1 (· * ·)
    have cl : IsClopen (ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.lat K 1 : Set (ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K))) :=
      ⟨(ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.lat K 1).isClosed_of_isOpen ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.lat_open, ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.lat_open⟩
    have e : F l = fun u => (ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.lat K 1 : Set (ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K))).indicator 1 u *
        (hA ι S T U a χ k (ArtinSoluble.X.Katz.mix T u l) * ArtinSoluble.Z.K.psi K (-(ArtinSoluble.Z.K.idem T * (u * l).trace))) := funext fun u => by
      by_cases hu : u ∈ ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.lat K 1
      · have m : u ∈ ArtinSoluble.X.Katz.integralMatricesOff T := fun w _ i j => by
          have := (Set.ext_iff.1 ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.coe_lat u).1 hu
          exact this w (Set.notMem_empty w) i j
        simp [F, Set.indicator_of_mem m, hu]
      · rw [z u hu]; simp [hu]
    rw [e]
    exact (LocallyConstant.charFn ℂ cl).2.comp₂ l2 (· * ·)
  have sG := ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.J_right sF g
  have ad : ArtinSoluble.L.Op.adet g = 1 := by
    rw [ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.adelicAbsDet_eq_finprod]
    refine finprod_eq_one_of_forall_eq_one fun w => ?_
    rw [Matrix.det_fin_one]
    have e := v_unit hU hg w
    have ei : Valued.v (co w g.val)⁻¹ = 1 := by rw [map_inv₀, e, inv_one]
    refine le_antisymm (Valued.toNormedField.norm_le_one_iff.2 (by simpa using e.le)) ?_
    have := Valued.toNormedField.norm_le_one_iff.2 ei.le
    rw [norm_inv] at this
    simpa using (inv_le_one₀ (norm_pos_iff.2 fun h0 => by simp [h0] at e)).1 this
  have eF : F (l * g.val) = c • fun u => F l (u * g.val) := funext key
  change _ * ArtinSoluble.X.Katz.mean (F (l * g.val)) = c * (_ * ArtinSoluble.X.Katz.mean (F l))
  rw [eF, ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.mean_eq ((ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.schwartzBruhatMatrix K 1).smul_mem c sG.1), ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.mean_eq sF,
    ArtinSoluble.X.Katz.AdelicMatrixHaarIntegral.isInt_J.smul c _ sG.1, sG.2, ad]
  simp; ring

end ArtinAllFieldsLemmas.KatzTestFunctionInvariance
