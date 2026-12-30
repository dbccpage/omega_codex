import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.WhittakerCoefficients
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MinimalVectorMajorants
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MinimalVectorTransference
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.Four (IndexBelow row row_le row_surj row_eq row_ne row_one)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {μ : Measure (G F n)} [μ.IsHaarMeasure] {D DP : Set (G F n)}
theorem eA_vecMul_eq_last_row {A : Type} [CommRing A] (hn : 0 < n) (M : Matrix (Fin n) (Fin n) A) (j) :
    (eA n A ᵥ* M) j = M ⟨n - 1, by omega⟩ j := by
  rw [vecMul, dotProduct, Finset.sum_eq_single ⟨n - 1, by omega⟩ (fun i _ hi => by
    rw [eA, if_neg fun e => hi (Fin.ext (by simp only; omega)), zero_mul]) (by simp), eA,
    if_pos (by simp only; omega), one_mul]
theorem lastBasisVector_vecMul_eq_iff (hn : 0 < n) {p : GL (Fin n) F} : eA n F ᵥ* p.val = eA n F ↔ p ∈ rowGrp n (n - 1) F := by
  have k : ∀ j : Fin n, (j : ℕ) + 1 = n ↔ j = ⟨n - 1, by omega⟩ := fun j => by rw [Fin.ext_iff]; simp only; omega
  refine ⟨fun h i j hi _ => ?_, fun h => funext fun j => ?_⟩
  · have e : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.2; simp only; omega)
    rw [e, ← eA_vecMul_eq_last_row hn p.val, h, eA]; simp only [k]
  · rw [eA_vecMul_eq_last_row hn, h _ j le_rfl (Fin.le_def.2 (by have := j.2; simp only; omega)), eA]; simp only [k]
theorem last_surj (hn : 0 < n) {ξ : Fin n → F} (h : ξ ≠ 0) : ∃ γ : GL (Fin n) F, eA n F ᵥ* γ.val = ξ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  let l : Fin n := ⟨n - 1, by omega⟩
  let M : Matrix (Fin n) (Fin n) F := ((1 : Matrix _ _ F).updateRow i ξ).submatrix (Equiv.swap i l) id
  have d : M.det ≠ 0 := by
    have : ((1 : Matrix _ _ F).updateRow i ξ).det = ξ i := by
      rw [← cramer_transpose_apply]; simp
    rw [det_permute, this]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i l)) with h | h <;> simp [h]) hi
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M d, funext fun j => (eA_vecMul_eq_last_row hn _ j).trans ?_⟩
  show M l j = _
  simp only [M, submatrix_apply, Equiv.swap_apply_right, updateRow_self, id]
theorem mem_top (γ : GL (Fin n) F) : rationalToAdelicGL₄ F _ γ ∈ ΓR F n n := mem_ΓR.2 fun i j hi => absurd i.2 (by omega)
theorem exists_mirabolic_coset_representatives (hn : 0 < n) : ∃ γ : {ξ : Fin n → F // ξ ≠ 0} → GL (Fin n) F,
    (∀ ξ, eA n F ᵥ* (γ ξ).val = ξ.1) ∧ RepsOf (ΓR F n n) (ΓR F n (n - 1)) fun ξ => rationalToAdelicGL₄ F _ (γ ξ) := by
  have : NeZero n := ⟨hn.ne'⟩
  choose γ h using fun ξ : {ξ : Fin n → F // ξ ≠ 0} => last_surj hn ξ.2
  refine ⟨γ, h, fun ξ => mem_top _, ?_⟩
  rintro _ ⟨δ, -, rfl⟩
  have k : ∀ x : GL (Fin n) F, δ * x⁻¹ ∈ rowGrp n (n - 1) F ↔ eA n F ᵥ* δ.val = eA n F ᵥ* x.val := fun x => by
    rw [← lastBasisVector_vecMul_eq_iff hn]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · conv_rhs => rw [← e, vecMul_vecMul, ← Units.val_mul, inv_mul_cancel_right]
    · rw [Units.val_mul, ← vecMul_vecMul, e, vecMul_vecMul]; simp
  simp only [← map_inv, ← map_mul, mem_ΓR, k, h]
  refine ⟨⟨eA n F ᵥ* δ.val, fun e => ?_⟩, rfl, fun y e => Subtype.ext e.symm⟩
  have : eA n F = 0 := by rw [← vecMul_one (eA n F), ← δ.mul_inv, ← vecMul_vecMul, e, zero_vecMul]
  have := congrFun this ⟨n - 1, by omega⟩
  rw [eA, if_pos (by simp only; omega)] at this
  exact one_ne_zero this
theorem lr_rat (γ : GL (Fin n) F) (g) : lr (rationalToAdelicGL₄ F _ γ * g) = act (rv (eA n F ᵥ* γ.val)) g := by
  rw [lr, act_mul, act_rat]
theorem lr_P (hn : 0 < n) : IsMirabolicRationalInvariant (lr : G F n → _) := by
  have : NeZero n := ⟨hn.ne'⟩
  rintro _ ⟨γ, a, rfl⟩ g
  rw [lr_rat, (lastBasisVector_vecMul_eq_iff hn).2 a, lr]
theorem rationalVector_lastBasisVector : rv (eA n F) = eA n (AdeleRingProduct F) := funext fun i => by simp only [rv, eA]; split_ifs <;> simp
theorem lr_N (hn : 0 < n) : IsAdelicUnipotentInvariant (lr : G F n → _) := fun u hu g => by
  rw [lr, lr, act_mul]; congr 1; funext j
  rw [rationalVector_lastBasisVector, act, eA_vecMul_eq_last_row hn]
  refine (hu _ j (Fin.le_def.2 (by have := j.2; simp only; omega))).trans ?_
  rw [← eA_vecMul_eq_last_row hn (1 : Matrix _ _ (AdeleRingProduct F)), vecMul_one]
theorem lr_cont : Continuous (lr : G F n → _) := act_cont continuous_const continuous_id
theorem ad_N : IsAdelicUnipotentInvariant (ad : G F n → ℝ) := fun u hu g => by
  have : (jG u).val.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j h => (hu i j (le_of_lt h)).trans (one_apply_ne (ne_of_gt h)))]
    simp [fun i => hu i i le_rfl]
  rw [ad_mul, ad, show AutomorphicRepresentationsGL.adelicDet u = 1 from LocalHarmonicAnalysis.FlathNumberField.injective_vI (by rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, this, map_one]), AutomorphicRepresentationsGL.ideleNorm_one₂, one_mul]
theorem ad_G (γ : GL (Fin n) F) (g) : ad (rationalToAdelicGL₄ F _ γ * g) = ad g := by rw [ad_mul, ad_rat, one_mul]
theorem ad_P : IsMirabolicRationalInvariant (ad : G F n → ℝ) := by rintro _ ⟨γ, -, rfl⟩ g; exact ad_G γ g
theorem lintegral_unfolding_mirabolic (hn : 0 < n) (hD : IsRationalFundamentalDomain n μ D) (hP : IsRationalFundamentalDomain (n - 1) μ DP) {f : G F n → ℝ≥0∞} {Φ : AdelicRowVector F (Fin n) → ℝ≥0∞}
    (hf : Measurable f) (hΦ : Measurable fun g : G F n => Φ (lr g)) (hi : ∀ γ g, f (rationalToAdelicGL₄ F _ γ * g) = f g) :
    ∫⁻ g in DP, f g * Φ (lr g) ∂μ = ∫⁻ g in D, f g * ∑' ξ : {ξ : Fin n → F // ξ ≠ 0}, Φ (act (rv ξ.1) g) ∂μ := by
  obtain ⟨γ, h, hr⟩ := exists_mirabolic_coset_representatives (F := F) hn
  rw [lintegral_unfolding_fundamentalDomain hD hP (ΓR_le (Nat.sub_le _ _)) hr (f := fun g => f g * Φ (lr g)) (hf.mul hΦ) fun δ a z => by
    rw [lr_P hn δ a]; obtain ⟨γ, -, rfl⟩ := a; rw [hi]]
  simp only [hi, lr_rat, h, ENNReal.tsum_mul_left]
theorem integral_mirabolic_eq_integral_mul_theta (hn : 0 < n) (hD : IsRationalFundamentalDomain n μ D) (hP : IsRationalFundamentalDomain (n - 1) μ DP) {f : G F n → ℂ} {Φ : AdelicRowVector F (Fin n) → ℂ}
    (hf : Measurable f) (hΦ : Measurable fun g : G F n => Φ (lr g)) (hi : ∀ γ g, f (rationalToAdelicGL₄ F _ γ * g) = f g)
    (hI : IntegrableOn (fun g => f g * Φ (lr g)) DP μ) :
    ∫ g in DP, f g * Φ (lr g) ∂μ = ∫ g in D, f g * th Φ g ∂μ := by
  obtain ⟨γ, h, hr⟩ := exists_mirabolic_coset_representatives (F := F) hn
  rw [setIntegral_eq_setIntegral_tsum hD hP (ΓR_le (Nat.sub_le _ _)) hr (f := fun g => f g * Φ (lr g)) (hf.mul hΦ) (fun δ a z => by
    rw [lr_P hn δ a]; obtain ⟨γ, -, rfl⟩ := a; rw [hi]) hI]
  simp only [hi, lr_rat, h, tsum_mul_left, th]
variable (F n) in
def RealTimesNormOneHomeomorph [NeZero n] : ℝ × GG F n ≃ₜ G F n where
  toFun z := AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI z.1) * z.2.1
  invFun g := (AutomorphicRepresentationsGL.tG g, AutomorphicRepresentationsGL.pj g)
  left_inv z := (eK F n).left_inv (.ofAdd z.1, z.2)
  right_inv := AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj
  continuous_toFun := (AutomorphicRepresentationsGL.continuous_adelicScalar.comp (AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := AutomorphicRepresentationsGL.continuous_logNormDet.prodMk AutomorphicRepresentationsGL.continuous_normOneProj
theorem isHaarMeasure_map_TG [NeZero n] (μ1 : Measure (GG F n)) [μ1.IsHaarMeasure] :
    (((volume : Measure ℝ).prod μ1).map (RealTimesNormOneHomeomorph n F)).IsHaarMeasure := by
  have m : Measurable (RealTimesNormOneHomeomorph n F) := (RealTimesNormOneHomeomorph n F).measurable
  have := Measure.IsFiniteMeasureOnCompacts.map ((volume : Measure ℝ).prod μ1) (RealTimesNormOneHomeomorph n F)
  have := (RealTimesNormOneHomeomorph n F).continuous.isOpenPosMeasure_map (μ := (volume : Measure ℝ).prod μ1) (RealTimesNormOneHomeomorph n F).surjective
  have : (((volume : Measure ℝ).prod μ1).map (RealTimesNormOneHomeomorph n F)).IsMulLeftInvariant := ⟨fun g => by
    obtain ⟨⟨t, x⟩, rfl⟩ := (RealTimesNormOneHomeomorph n F).surjective g
    conv_rhs => rw [← ((measurePreserving_add_left volume t).prod (measurePreserving_mul_left μ1 x)).map_eq]
    rw [Measure.map_map (measurable_const_mul _) m, Measure.map_map m
      ((measurable_const_add t).prodMap (measurable_const_mul x))]
    congr 1; funext z
    exact ((eK F n).map_mul (.ofAdd t, x) (.ofAdd z.1, z.2)).symm⟩
  exact {}
theorem split_l [NeZero n] (hD : IsRationalFundamentalDomain n μ D) : ∃ (c : ℝ≥0∞) (μ1 : Measure (GG F n)) (D1 : Set (GG F n)), c ≠ 0 ∧ c ≠ ∞ ∧
    μ1.IsHaarMeasure ∧ IsFundamentalDomain (Γ1 F (Fin n)) D1 μ1 ∧ μ1 D1 ≠ ∞ ∧ ∀ f : G F n → ℝ≥0∞, Measurable f →
      (∀ γ g, f (rationalToAdelicGL₄ F _ γ * g) = f g) →
      ∫⁻ g in D, f g ∂μ = c * ∫⁻ t : ℝ, ∫⁻ x in D1, f (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x.1) ∂μ1 := by
  let μ1 : Measure (GG F n) := Measure.haar
  obtain ⟨D1, m1, h1⟩ := L2.exists_fd (Γ1 F (Fin n))
  have := isHaarMeasure_map_TG μ1
  obtain ⟨c, c0, hc⟩ := haar_eq_smul μ (((volume : Measure ℝ).prod μ1).map (RealTimesNormOneHomeomorph n F))
  have me := (RealTimesNormOneHomeomorph n F).measurableEmbedding
  have pT : ∀ z, AutomorphicRepresentationsGL.pj (RealTimesNormOneHomeomorph n F z) = z.2 := fun z => congrArg Prod.snd ((RealTimesNormOneHomeomorph n F).left_inv z)
  have h2 : IsRationalFundamentalDomain n μ (AutomorphicRepresentationsGL.pj ⁻¹' D1) := by
    have mem : ∀ γ : Γ1 F (Fin n), γ.1.1 ∈ ΓR F n n := fun γ =>
      let ⟨δ, e⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.1 γ.2; e ▸ mem_top δ
    refine (h1 μ1).preimage_of_equiv ⟨AutomorphicRepresentationsGL.continuous_normOneProj.measurable, ?_⟩ (e := fun γ => ⟨γ.1.1, mem γ⟩)
      ⟨fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : ΓR F n n => x.1) e)), fun ⟨_, δ, _, rfl⟩ =>
        ⟨⟨rG δ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.2 ⟨δ, rfl⟩⟩, rfl⟩⟩ fun γ g => ?_
    · rw [hc, Measure.map_smul (hf := AutomorphicRepresentationsGL.continuous_normOneProj.measurable.aemeasurable), Measure.map_map AutomorphicRepresentationsGL.continuous_normOneProj.measurable me.measurable,
        show AutomorphicRepresentationsGL.pj ∘ RealTimesNormOneHomeomorph n F = Prod.snd from funext pT]
      exact Measure.smul_absolutelyContinuous.trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
    · show AutomorphicRepresentationsGL.pj (γ.1.1 * g) = γ.1 * AutomorphicRepresentationsGL.pj g
      rw [AutomorphicRepresentationsGL.normOneProj_mul, AutomorphicRepresentationsGL.normOneProj_coe]
  refine ⟨c, μ1, D1, by simpa using c0, by simp, inferInstance, h1 μ1, (LocalHarmonicAnalysis.reductionTheoryStatement_numberField F n μ1 D1 inferInstance (h1 μ1)).1.ne,
    fun f hf hi => ?_⟩
  rw [IsFundamentalDomain.setLIntegral_eq hD h2 f fun ⟨_, γ, _, rfl⟩ x => hi γ x, hc, Measure.restrict_smul,
    lintegral_smul_measure, me.restrict_map, me.lintegral_map,
    show RealTimesNormOneHomeomorph n F ⁻¹' (AutomorphicRepresentationsGL.pj ⁻¹' D1) = Set.univ ×ˢ D1 from Set.ext fun z => by
      rw [Set.mem_preimage, Set.mem_preimage, pT]
      simp,
    ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod (fun z => f (RealTimesNormOneHomeomorph n F z)) (hf.comp me.measurable).aemeasurable]
  rfl
theorem vol (hn : 0 < n) (hD : IsRationalFundamentalDomain n μ D) : ∫⁻ g in D, ENNReal.ofReal (min (ad g) (ad g)⁻¹) ∂μ ≠ ∞ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨c, μ1, D1, -, c1, -, -, v, h⟩ := split_l hD
  rw [h (fun g => ENNReal.ofReal (min (ad g) (ad g)⁻¹)) (ad_cont.measurable.min ad_cont.measurable.inv).ennreal_ofReal fun γ g => by rw [ad_G]]
  have e : ∀ t (x : GG F n), ad (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) * x.1) = Real.exp (nd F (Fin n) * t) := fun t x => by
    rw [ad_mul, ad_a, show ad x.1 = 1 from AutomorphicRepresentationsGL.mem_normOneSubgroup.1 x.2, mul_one]
  simp only [e, lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const' _ _ v]
  refine ENNReal.mul_ne_top c1 (ENNReal.mul_ne_top ?_ v)
  have p := archimedeanDimension_pos (K := F) (ι := Fin n)
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := (0 : ℝ))), Set.compl_Iic]
  refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (integrableOn_exp_mul_Iic p 0).2.ne (lintegral_mono fun t => ?_),
    ne_top_of_le_ne_top (integrableOn_exp_mul_Ioi (neg_neg_of_pos p) 0).2.ne (lintegral_mono fun t => ?_)⟩
  · rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · rw [Real.enorm_eq_ofReal (Real.exp_pos _).le, neg_mul, Real.exp_neg]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
theorem lintegral_mirabolic_domain_ne_top (hn : 0 < n) (hD : IsRationalFundamentalDomain n μ D) (hP : IsRationalFundamentalDomain (n - 1) μ DP) {X : G F n → ℝ≥0∞} (hm : Measurable X) (hX : IsMirabolicRationalInvariant X)
    {f : G F n → ℝ} {L r0 r : ℕ} {C : ℝ} (hL : 0 < L) (h0 : nd F (Fin n) < r0) (h1 : r0 ≤ r) (f0 : ∀ g, 0 ≤ f g)
    (hi : ∀ γ g, f (rationalToAdelicGL₄ F _ γ * g) = f g) (hb : ∀ g, X g ≤ ENNReal.ofReal (f g * wt L r (lr g)))
    (b1 : ∀ g, ad g ≤ 1 → f g * (mv g)⁻¹ ^ r0 ≤ C * ad g) (b2 : ∀ g, 1 ≤ ad g → f g * (mv g)⁻¹ ^ r ≤ C * (ad g)⁻¹) :
    ∫⁻ g in DP, X g ∂μ ≠ ∞ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨γ, h, hr⟩ := exists_mirabolic_coset_representatives (F := F) hn
  have h1' : (r0 : ℝ) ≤ r := by exact_mod_cast h1
  have key : ∀ s : ℕ, nd F (Fin n) < s → s ≤ r → ∃ c : ℝ, 0 ≤ c ∧ ∀ g, ∑' ξ, X (rationalToAdelicGL₄ F _ (γ ξ) * g) ≤
      ENNReal.ofReal (c * (f g * (mv g)⁻¹ ^ s)) := fun s a b => by
    obtain ⟨c, c0, hc⟩ := th_bd a
    refine ⟨c * 1 * L ^ (s : ℝ), by positivity, fun g => ?_⟩
    obtain ⟨s1, s2, -⟩ := hc L 1 _ g hL ((bd_wt L r).mono' (by exact_mod_cast b))
    refine (ENNReal.tsum_le_tsum fun ξ => hb _).trans ?_
    simp only [hi, lr_rat, h]
    simp only [Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _)] at s1 s2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ξ => mul_nonneg (f0 g) (wt_nonneg _ _ _)) (s1.mul_left _), tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left s2 (f0 g)).trans_eq ?_)
    rw [Real.rpow_neg (mv_nonneg g), Real.rpow_natCast (mv g), inv_pow]; ring
  obtain ⟨c1, p1, k1⟩ := key r0 h0 h1
  obtain ⟨c2, p2, k2⟩ := key r (h0.trans_le h1') le_rfl
  rw [lintegral_unfolding_fundamentalDomain hD hP (ΓR_le (Nat.sub_le _ _)) hr hm hX]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (c1 + c2) * |C|)) (vol hn hD)) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun g => ?_
  have a0 := ad_pos g
  have aC := le_abs_self C
  have a1 := abs_nonneg C
  rw [← ENNReal.ofReal_mul (by positivity)]
  rcases le_total (ad g) 1 with l | l
  · refine (k1 g).trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (b1 g l) p1).trans ?_))
    rw [min_eq_left (l.trans ((one_le_inv₀ a0).2 l)), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right aC (by positivity)) (by assumption)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · refine (k2 g).trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (b2 g l) p2).trans ?_))
    rw [min_eq_right ((inv_le_one_of_one_le₀ l).trans l), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right aC (by positivity)) (by assumption)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.Four (IndexBelow row row_le row_surj row_eq row_ne row_one)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
variable {n m : ℕ} {F : Type} [Field F] [NumberField F]
theorem power_product_estimate {a d d' v s M y : ℝ} {n r r0 t : ℕ} (hn : 0 < n) (a0 : 0 < a) (a1 : a ≤ 1) (d0 : 0 < d) (d0' : 0 < d')
    (hv : d * a ≤ v) (hs : s = min (min 1 a⁻¹) (min d d' * (max 1 a⁻¹) ^ n))
    (hM : M = max (max 1 (max d⁻¹ d'⁻¹)) (max a a⁻¹)) (hy : ((n * r + (n + 1) * r0 + 1 : ℕ) : ℝ) ≤ y) :
    s ^ (r + r0 + t) * M ^ r * a ^ y * v⁻¹ ^ r0 ≤ a := by
  have A1 : 1 ≤ a⁻¹ := (one_le_inv₀ a0).2 a1
  have An : a⁻¹ ≤ a⁻¹ ^ n := le_self_pow₀ A1 hn.ne'
  rw [max_eq_right A1, min_eq_left A1] at hs
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have s1 : s ≤ 1 := hs ▸ min_le_left _ _
  have s2 : s * d⁻¹ ≤ a⁻¹ ^ n := by
    rw [mul_inv_le_iff₀' d0]; exact hs ▸ (min_le_right _ _).trans (by gcongr; exact min_le_left _ _)
  have s3 : s * d'⁻¹ ≤ a⁻¹ ^ n := by
    rw [mul_inv_le_iff₀' d0']; exact hs ▸ (min_le_right _ _).trans (by gcongr; exact min_le_right _ _)
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have h1 : s * M ≤ a⁻¹ ^ n := by
    simp only [hM, mul_max_of_nonneg _ _ s0, max_le_iff]
    exact ⟨⟨by linarith, s2, s3⟩, by nlinarith, by nlinarith⟩
  have v0 : 0 < v := (mul_pos d0 a0).trans_le hv
  have h2 : s * v⁻¹ ≤ a⁻¹ ^ (n + 1) := by
    calc s * v⁻¹ ≤ s * (d * a)⁻¹ := by gcongr
      _ = s * d⁻¹ * a⁻¹ := by rw [mul_inv, mul_assoc]
      _ ≤ _ := by rw [pow_succ]; gcongr
  have h3 : a ^ y ≤ a ^ (n * r + (n + 1) * r0 + 1) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge a0 a1 hy
  calc _ = (s * M) ^ r * (s * v⁻¹) ^ r0 * s ^ t * a ^ y := by ring
    _ ≤ (a⁻¹ ^ n) ^ r * (a⁻¹ ^ (n + 1)) ^ r0 * 1 * a ^ (n * r + (n + 1) * r0 + 1) := by
      gcongr; exact pow_le_one₀ s0 s1
    _ = a := by rw [← pow_mul, ← pow_mul, ← pow_add, pow_succ a, inv_pow]; field_simp
theorem unfolding_power_estimate {a d d' v s M y : ℝ} {n r r0 t : ℕ} (a1 : 1 ≤ a) (d0 : 0 < d) (d0' : 0 < d')
    (hv : d ≤ v) (hs : s = min (min 1 a⁻¹) (min d d' * (max 1 a⁻¹) ^ n))
    (hM : M = max (max 1 (max d⁻¹ d'⁻¹)) (max a a⁻¹)) (hy : y + 1 ≤ t) :
    s ^ (r + r0 + t) * M ^ r * a ^ y * v⁻¹ ^ r0 ≤ a⁻¹ := by
  have a0 : 0 < a := by linarith
  have A1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ a1
  have A0 : 0 < a⁻¹ := by positivity
  rw [max_eq_left A1, min_eq_right A1, one_pow, mul_one] at hs
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have s1 : s ≤ a⁻¹ := hs ▸ min_le_left _ _
  have s2 : s * d⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀' d0, mul_one]; exact hs ▸ (min_le_right _ _).trans (min_le_left _ _)
  have s3 : s * d'⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀' d0', mul_one]; exact hs ▸ (min_le_right _ _).trans (min_le_right _ _)
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have h1 : s * M ≤ 1 := by
    simp only [hM, mul_max_of_nonneg _ _ s0, max_le_iff]
    refine ⟨⟨by linarith, s2, s3⟩, ?_, by nlinarith⟩
    exact (mul_le_mul_of_nonneg_right s1 a0.le).trans_eq (inv_mul_cancel₀ a0.ne')
  have v0 : 0 < v := d0.trans_le hv
  have h2 : s * v⁻¹ ≤ 1 := le_trans (by gcongr) s2
  have h3 : a ^ y ≤ a ^ t * a⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_add a0]
    exact Real.rpow_le_rpow_of_exponent_le a1 (by linarith)
  calc _ = (s * M) ^ r * (s * v⁻¹) ^ r0 * s ^ t * a ^ y := by ring
    _ ≤ 1 ^ r * 1 ^ r0 * a⁻¹ ^ t * (a ^ t * a⁻¹) := by gcongr
    _ = a⁻¹ := by rw [inv_pow, one_pow, one_pow]; field_simp
theorem one_le_archimedeanDimension (hn : 0 < n) : 1 ≤ nd F (Fin n) := by
  have := AutomorphicRepresentationsGL.dK_pos (K := F)
  rw [nd, Fintype.card_fin]; exact_mod_cast Nat.mul_pos hn this
theorem mv_eq (g : G F n) : mv g = dd g * Real.exp (AutomorphicRepresentationsGL.tG g) := by
  rw [normalizedMinimalVector_eq, mul_right_comm, ← Real.exp_add]; simp
theorem normalizedMinimalVector_mul_absDet_le (hn : 0 < n) {g : G F n} (h : ad g ≤ 1) : dd g * ad g ≤ mv g := by
  have : NeZero n := ⟨hn.ne'⟩
  have p := one_le_archimedeanDimension (F := F) hn
  rw [ad_eq, Real.exp_le_one_iff] at h
  rw [mv_eq, ad_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (normalizedMinimalVector_pos g).le
  by_contra c; nlinarith
theorem normalizedMinimalVector_le_minimalVector (hn : 0 < n) {g : G F n} (h : 1 ≤ ad g) : dd g ≤ mv g := by
  have : NeZero n := ⟨hn.ne'⟩
  have p := one_le_archimedeanDimension (F := F) hn
  rw [ad_eq, Real.one_le_exp_iff] at h
  rw [mv_eq]
  refine le_mul_of_one_le_right (normalizedMinimalVector_pos g).le (Real.one_le_exp ?_)
  by_contra c; nlinarith
def MM (h : G F n) : ℝ := max (max 1 (max (dd h)⁻¹ (dd' h)⁻¹)) (max (ad h) (ad h)⁻¹)
theorem zero_le_MM (h : G F n) : 0 ≤ MM h := zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
theorem small2_nonneg (hn : 0 < n) (h : G F n) : 0 ≤ small2 h := by
  have : NeZero n := ⟨hn.ne'⟩
  have := ad_pos h; have := normalizedMinimalVector_pos h; have := dd'_pos h
  unfold small2; positivity
theorem wt_mono {L : ℕ} {k k' : ℝ} (h : k ≤ k') (x : AdelicRowVector F (Fin n)) : wt L k' x ≤ wt L k x := by
  unfold wt; split_ifs
  · exact Real.rpow_le_rpow_of_exponent_le (by simp) (neg_le_neg h)
  · rfl
theorem fin2 (hn : 0 < n) (r : ℕ) : ∃ y₀ : ℝ, ∀ y, y₀ ≤ y → ∃ N R : ℕ, R ≤ N ∧ ∀ {μ : Measure (G F n)} [μ.IsHaarMeasure] {D DP},
    IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain (n - 1) μ DP → ∀ {X : G F n → ℝ≥0∞} {L : ℕ} {C : ℝ}, Measurable X → IsMirabolicRationalInvariant X → 0 < L → 0 ≤ C →
    (∀ g, X g ≤ ENNReal.ofReal (C * (small2 g ^ N * MM g ^ r * ad g ^ y) * wt L R (lr g))) → ∫⁻ g in DP, X g ∂μ ≠ ∞ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (nd F (Fin n))
  refine ⟨(n * r + (n + 1) * R + 1 : ℕ), fun y hy => ?_⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (y + 1)
  refine ⟨r + R + t, R, by omega, fun hD hP X L C hm hX hL hC hb => lintegral_mirabolic_domain_ne_top hn hD hP hm hX (C := C) hL hR le_rfl
    (fun g => ?_) (fun γ g => ?_) hb (fun g l => ?_) fun g l => ?_⟩
  · have := small2_nonneg hn g; have := zero_le_MM g; have := ad_pos g
    positivity
  · simp only [small2, MM, ad_G, dd_ratG_mul, dd'_rat]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (power_product_estimate hn (ad_pos g) l (normalizedMinimalVector_pos g) (dd'_pos g) (normalizedMinimalVector_mul_absDet_le hn l) rfl rfl hy) hC
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (unfolding_power_estimate l (normalizedMinimalVector_pos g) (dd'_pos g) (normalizedMinimalVector_le_minimalVector hn l) rfl rfl ht) hC
theorem ps_b (b : Bool) : IsNondegenerateAdeleCharacter (χb F b) := by
  cases b
  · exact ps_inv psK
  · exact psK
theorem χb_not (b : Bool) : χb F (!b) = (χb F b)⁻¹ := by cases b <;> simp [χb]
theorem partialWhittakerCoefficient_weight_majorant (hM : FourierCoefficientMajorant) (l : n < m) (b : Bool) (hn : 0 < n) {φ : G F m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) : ∃ L : ℕ, 0 < L ∧
    (∀ h, PartialWhittakerCoefficient (χb F b) n φ (em l.le h) ≠ 0 → Lev L (lr h)) ∧ ∀ N : ℕ, ∃ C, 0 ≤ C ∧ ∀ h,
      ‖PartialWhittakerCoefficient (χb F b) n φ (em l.le h)‖ ≤ C * small2 h ^ N * wt L N (lr h) := by
  obtain ⟨U, u1, u2⟩ := hφ.lev
  obtain ⟨L, L0, H⟩ := hM F n m l b U hn u1
  have k : ∀ h, PartialWhittakerCoefficient (χb F b) n φ (em l.le h) ≠ 0 → Lev L (lr h) := fun h => by
    obtain ⟨k, C, H⟩ := H 0
    obtain ⟨B, hB⟩ := hφ.bd k
    exact (H φ B hφ u2 hB h).2.2
  refine ⟨L, L0, k, fun N => ?_⟩
  obtain ⟨j, C, H⟩ := H N
  obtain ⟨B, hB⟩ := hφ.bd j
  refine ⟨|C * B|, abs_nonneg _, fun h => ?_⟩
  have := small2_nonneg hn h
  by_cases e : Lev L (lr h)
  · rw [wt, if_pos e]
    refine (H φ B hφ u2 hB h).2.1.trans ?_
    gcongr; exact le_abs_self _
  · rw [of_not_not (mt (k h) e), norm_zero, wt, if_neg e, mul_zero]
theorem cpow_meas (z : ℂ) : Measurable fun h : G F n => (ad h : ℂ) ^ z :=
  (Complex.measurable_ofReal.comp ad_cont.measurable).pow_const z
theorem unfoldingFirstStep_of_majorant (hM : FourierCoefficientMajorant) : UnfoldingFirstStep := by
  intro F _ _ n m l b μ D DP r hn hμ hD hP
  have : NeZero n := ⟨hn.ne'⟩
  have h := ps_b (F := F) b
  obtain ⟨y₀, hy⟩ := fin2 (F := F) hn r
  refine ⟨y₀ + ((m : ℝ) - n) / 2, fun φ φ' B' hφ a' hG => ?_⟩
  have p := pa_of_au hφ.toAu
  have hA := mirabolicAutomorphic_whittaker_blockEmbedding h p hn l
  refine ⟨W_em h p l (n - 1) 0 (by omega), isMirabolicCuspidal_whittaker_blockEmbedding h hφ.toCu l, fun s hs => ?_⟩
  set z := s - ((m : ℂ) - n) / 2 with hz
  have zr : y₀ ≤ z.re := by rw [hz]; simp; linarith
  obtain ⟨N, R, hR, H⟩ := hy _ zr
  obtain ⟨L, L0, -, hL⟩ := partialWhittakerCoefficient_weight_majorant hM l b hn hφ
  obtain ⟨C, C0, hC⟩ := hL N
  have m1 : Measurable fun x => PartialWhittakerCoefficient (χb F b) n φ (em l.le x) * φ' x * (ad x : ℂ) ^ z :=
    (hA.1.mul a'.cont).measurable.mul (cpow_meas z)
  have p1 : ∀ δ ∈ ΓR F n (n - 1), ∀ x, PartialWhittakerCoefficient (χb F b) n φ (em l.le (δ * x)) * φ' (δ * x) * (ad (δ * x) : ℂ) ^ z =
      PartialWhittakerCoefficient (χb F b) n φ (em l.le x) * φ' x * (ad x : ℂ) ^ z := by
    rintro _ ⟨γ, a, rfl⟩ x
    rw [ad_G, a'.inv, show PartialWhittakerCoefficient (χb F b) n φ (em l.le (rationalToAdelicGL₄ F _ γ * x)) = PartialWhittakerCoefficient (χb F b) n φ (em l.le x) from hA.2 γ a x]
  have I : IntegrableOn (fun x => PartialWhittakerCoefficient (χb F b) n φ (em l.le x) * φ' x * (ad x : ℂ) ^ z) DP μ := by
    refine ⟨m1.aestronglyMeasurable, (H hD hP (C := C * |B'|) m1.enorm (fun δ a x => congrArg enorm (p1 δ a x)) L0
      (by positivity) fun g => ?_).lt_top⟩
    rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos g)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := small2_nonneg hn g; have := zero_le_MM g; have := ad_pos g; have := wt_nonneg L R (lr g)
    calc _ ≤ C * small2 g ^ N * wt L R (lr g) * (|B'| * MM g ^ r) * ad g ^ z.re := by
          gcongr
          · exact (hC g).trans (by gcongr; exact wt_mono (by exact_mod_cast hR) _)
          · exact (hG g).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (zero_le_MM g) _))
      _ = _ := by ring
  refine ⟨I, ?_⟩
  obtain ⟨γ, h1, hr⟩ := exists_mirabolic_coset_representatives (F := F) hn
  rw [setIntegral_eq_setIntegral_tsum hD hP (ΓR_le (Nat.sub_le _ _)) hr m1 p1 I, GlobalRankinSelbergIntegral₂]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [ad_G, a'.inv, tsum_mul_right]
  rw [expand h hφ.toCu hn l (fun ξ i => by rw [← eA_vecMul_eq_last_row hn (γ ξ).val, h1]) g]
  obtain ⟨N, hN⟩ := exists_nat_gt (nd F (Fin n))
  obtain ⟨C, C0, hC⟩ := hL N
  obtain ⟨c, -, hc⟩ := th_bd hN
  refine Summable.of_norm_bounded ((hc L 1 _ g L0 (bd_wt L N)).1.mul_left (C * small2 g ^ N)) fun ξ => (hC _).trans_eq ?_
  simp only [small2, ad_G, dd_ratG_mul, dd'_rat, lr_rat, h1, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _)]
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open SymplecticTransfer WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂)
open LocalHarmonicAnalysis.Four (IndexBelow row row_le row_surj row_eq row_ne row_one)
open AutomorphicRepresentationsGL (Γ1 rationalToAdelicGL₄)
variable {n m : ℕ} {F : Type} [Field F] [NumberField F]
theorem wt_mul (L : ℕ) (a b : ℝ) (x : AdelicRowVector F (Fin n)) : wt L a x * wt L b x = wt L (a + b) x := by
  unfold wt; split_ifs
  · rw [← Real.rpow_add (by positivity), neg_add]
  · simp
theorem wt_meas (L : ℕ) (a : ℝ) : Measurable fun g : G F n => wt L a (lr g) := by
  unfold wt
  exact Measurable.ite ((lev_open L).preimage lr_cont).measurableSet
    ((continuous_const.add (inf_cont.comp lr_cont).norm).measurable.pow_const _) measurable_const
theorem dec (hD : Decay) (hn : 0 < n) {φ : G F n → ℂ} (hφ : IsSmoothBoundedCuspidal φ) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ g,
    ‖φ g‖ ≤ C * (min 1 (min (dd g) (dd' g))) ^ N := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨U, u1, u2⟩ := hφ.lev
  obtain ⟨k, C, H⟩ := hD F n U N hn u1
  obtain ⟨B, hB⟩ := hφ.bd k
  refine ⟨|C * B|, abs_nonneg _, fun g => (H φ B hφ u2 hB g).trans ?_⟩
  have := normalizedMinimalVector_pos g; have := dd'_pos g
  gcongr; exact le_abs_self _
theorem mv_pow (g : G F n) : mv g ^ (n * AutomorphicRepresentationsGL.dK F) = dd g ^ (n * AutomorphicRepresentationsGL.dK F) * ad g := by
  rw [mv_eq, mul_pow, ← Real.exp_nat_mul, ad_eq, nd, Fintype.card_fin]; push_cast; rfl
theorem fin3 (hD : Decay) (hn : 0 < n) : ∃ S R : ℕ, ∀ {μ : Measure (G F n)} [μ.IsHaarMeasure] {D DP},
    IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain (n - 1) μ DP → ∀ {φ : G F n → ℂ} {L : ℕ}, IsSmoothBoundedCuspidal φ → 0 < L →
    ∫⁻ g in DP, ‖φ g‖ₑ ^ 2 * ENNReal.ofReal (wt L R (lr g) * ad g ^ S) ∂μ ≠ ∞ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (nd F (Fin n))
  have e1 : 1 ≤ n * AutomorphicRepresentationsGL.dK F := Nat.mul_pos hn AutomorphicRepresentationsGL.dK_pos
  have le : R ≤ n * AutomorphicRepresentationsGL.dK F * (R + 2) := by nlinarith
  refine ⟨R + 1, n * AutomorphicRepresentationsGL.dK F * (R + 2), fun {μ _ D DP} h1 h2 φ L hφ L0 => ?_⟩
  obtain ⟨C, C0, hC⟩ := dec hD hn hφ (n * AutomorphicRepresentationsGL.dK F * (R + 2))
  have k : ∀ j ≤ n * AutomorphicRepresentationsGL.dK F * (R + 2), ∀ g, ‖φ g‖ ^ 2 ≤ C ^ 2 * dd g ^ j := fun j hj g => by
    have p : 0 ≤ min 1 (min (dd g) (dd' g)) := le_min zero_le_one (le_min (normalizedMinimalVector_pos g).le (dd'_pos g).le)
    refine (pow_le_pow_left₀ (norm_nonneg _) (hC g) 2).trans ?_
    rw [mul_pow, ← pow_mul]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one p (min_le_left _ _) (show j ≤ _ by omega)).trans ?_) (sq_nonneg _)
    exact pow_le_pow_left₀ p ((min_le_right _ _).trans (min_le_left _ _)) j
  refine lintegral_mirabolic_domain_ne_top hn h1 h2 ((hφ.cont.measurable.enorm.pow_const 2).mul
    ((wt_meas _ _).mul (ad_cont.measurable.pow_const _)).ennreal_ofReal) (fun δ a g => ?_)
    (f := fun g => ‖φ g‖ ^ 2 * ad g ^ (R + 1)) (C := C ^ 2) L0 hR le (fun g => ?_) (fun γ g => ?_) (fun g => ?_)
    (fun g l => ?_) fun g l => ?_
  · rw [lr_P hn δ a, ad_P δ a]; obtain ⟨γ, -, rfl⟩ := a; rw [hφ.inv]
  · have := ad_pos g; positivity
  · rw [hφ.inv, ad_G]
  · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact le_of_eq (congrArg _ (by ring))
  · have := ad_pos g; have := normalizedMinimalVector_pos g; have := mv_pos g
    calc _ ≤ C ^ 2 * dd g ^ R * ad g ^ (R + 1) * (dd g * ad g)⁻¹ ^ R := by
          gcongr
          · exact k R le g
          · exact normalizedMinimalVector_mul_absDet_le hn l
      _ = _ := by rw [inv_pow, mul_pow]; field_simp; ring
  · have := ad_pos g; have := normalizedMinimalVector_pos g
    rw [inv_pow, pow_mul, mv_pow, mul_pow, ← pow_mul]
    calc _ ≤ C ^ 2 * dd g ^ (n * AutomorphicRepresentationsGL.dK F * (R + 2)) * ad g ^ (R + 1) *
          (dd g ^ (n * AutomorphicRepresentationsGL.dK F * (R + 2)) * ad g ^ (R + 2))⁻¹ := by
          gcongr; exact k _ le_rfl g
      _ = _ := by field_simp; ring
theorem unfolding_of_majorant_of_decay (hM : FourierCoefficientMajorant) (hD : Decay) : CuspidalUnfolding := by
  intro F _ _ n m l b μ D DN hn hμ h1 hN
  have : NeZero n := ⟨hn.ne'⟩
  have h := ps_b (F := F) b
  obtain ⟨DP, hP⟩ := L2.exists_FD (n - 1) μ
  obtain ⟨x₀, hx⟩ := unfoldingFirstStep_of_majorant hM F n m l b μ D DP 0 hn hμ h1 hP
  obtain ⟨y₀, hy⟩ := fin2 (F := F) hn 0
  obtain ⟨S, R', h3⟩ := fin3 (F := F) hD hn
  refine ⟨max x₀ ((y₀ + S) / 2 + ((m : ℝ) - n) / 2), fun φ φ' hφ hφ' s hs => ?_⟩
  obtain ⟨B', -, hB'⟩ := dec hD hn hφ' 0
  obtain ⟨u1, u2, u3⟩ := hx φ φ' B' hφ hφ'.toAu fun g => by simpa using hB' g
  obtain ⟨-, u3⟩ := u3 s ((le_max_left _ _).trans_lt hs)
  have hA := mirabolicAutomorphic_whittaker_blockEmbedding h (pa_of_au hφ.toAu) hn l
  set z := s - ((m : ℂ) - n) / 2 with hz
  have zr : y₀ ≤ 2 * z.re - S := by
    have := (le_max_right _ _).trans_lt hs
    rw [hz]; simp; linarith
  obtain ⟨N, R, hR, H⟩ := hy _ zr
  obtain ⟨L, L0, lev, hL⟩ := partialWhittakerCoefficient_weight_majorant hM l b hn hφ
  obtain ⟨C, C0, hC⟩ := hL (N + R')
  set A : G F n → ℂ := fun x => PartialWhittakerCoefficient (χb F b) n φ (em l.le x) with eA
  have pA : IsMirabolicRationalInvariant A := by rintro _ ⟨γ, a, rfl⟩ g; exact hA.2 γ a g
  have m1 : Measurable fun g : G F n => ENNReal.ofReal (wt L (-R') (lr g) * ad g ^ (2 * z.re - S)) :=
    ((wt_meas _ _).mul (ad_cont.measurable.pow_const _)).ennreal_ofReal
  obtain ⟨-, c2, c3⟩ := chain F n (χb F b) μ DP DN A φ' (fun g => ENNReal.ofReal (wt L (-R') (lr g) * ad g ^ (2 * z.re - S)))
    (fun g => ENNReal.ofReal (wt L R' (lr g) * ad g ^ S)) (fun g => (wt L 0 (lr g) : ℂ) * (ad g : ℂ) ^ z) hn h hμ hP hN
    hA.1 hφ'.cont pA (by rintro _ ⟨γ, -, rfl⟩ g; exact hφ'.inv γ g) (.inl u2) m1
    ((wt_meas _ _).mul (ad_cont.measurable.pow_const _)).ennreal_ofReal
    ((Complex.measurable_ofReal.comp (wt_meas _ _)).mul (cpow_meas z))
    (fun δ a g => by simp only [lr_P hn δ a, ad_P δ a]) (fun δ a g => by simp only [lr_P hn δ a, ad_P δ a])
    (fun δ a g => by simp only [lr_P hn δ a, ad_P δ a]) (fun δ a g => by simp only [lr_N hn δ a, ad_N δ a])
    (fun δ a g => by simp only [lr_N hn δ a, ad_N δ a]) (fun δ a g => by simp only [lr_N hn δ a, ad_N δ a])
    (fun g => by
      have a0 := ad_pos g
      have := wt_nonneg L (-R') (lr g)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos a0, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _),
        mul_mul_mul_comm, wt_mul, mul_pow, sq, sq, wt_mul, ← Real.rpow_natCast, ← Real.rpow_add a0, ← Real.rpow_add a0]
      exact le_of_eq (by congr 3 <;> ring))
    (H h1 hP (C := C ^ 2) ((hA.1.measurable.enorm.pow_const 2).mul m1) (fun δ a g => by
      simp only [lr_P hn δ a, ad_P δ a, pA δ a]) L0 (sq_nonneg _) fun g => by
      have a0 := ad_pos g
      have s0 := small2_nonneg hn g
      have s1 : small2 g ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have w := fun k => wt_nonneg L k (lr g)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ (C * small2 g ^ (N + R') * wt L (N + R' : ℕ) (lr g)) ^ 2 * (wt L (-R') (lr g) * ad g ^ (2 * z.re - S)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC g) 2) (mul_nonneg (w _) (by positivity))
        _ = C ^ 2 * (small2 g ^ ((N + R') * 2) * ad g ^ (2 * z.re - S)) *
            (wt L (N + R' : ℕ) (lr g) * wt L (N + R' : ℕ) (lr g) * wt L (-R') (lr g)) := by ring
        _ ≤ C ^ 2 * (small2 g ^ N * ad g ^ (2 * z.re - S)) * wt L R (lr g) := by
            rw [wt_mul, wt_mul]
            have : (R : ℝ) ≤ N := by exact_mod_cast hR
            refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one s0 s1 (by omega)) (by positivity)) (sq_nonneg _)) (wt_mono ?_ _) (w _) (by positivity)
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) R']
        _ = _ := by rw [pow_zero, mul_one])
    (h3 h1 hP hφ' L0)
  have w1 : ∀ g : G F n, Lev L (lr g) → (wt L 0 (lr g) : ℂ) = 1 := fun g e => by simp [wt, e]
  have e1 : ∀ g, A g * φ' g * ((wt L 0 (lr g) : ℂ) * (ad g : ℂ) ^ z) = A g * φ' g * (ad g : ℂ) ^ z := fun g => by
    by_cases e : A g = 0
    · simp [e]
    · rw [w1 g (lev g e), one_mul]
  have e2 : ∀ g, PartialWhittakerCoefficient (χb F b) 1 A g * PartialWhittakerCoefficient (χb F b)⁻¹ 1 φ' g * ((wt L 0 (lr g) : ℂ) * (ad g : ℂ) ^ z) =
      PartialWhittakerCoefficient (χb F b) 1 φ (em l.le g) * PartialWhittakerCoefficient (χb F !b) 1 φ' g * (ad g : ℂ) ^ z := fun g => by
    rw [χb_not, ← u1]
    by_cases e : Lev L (lr g)
    · rw [w1 g e, one_mul]
    · have : PartialWhittakerCoefficient (χb F b) 1 A g = 0 := by
        rw [PartialWhittakerCoefficient]
        refine (integral_congr_ae (.of_forall fun u => ?_)).trans (integral_zero _ _)
        have : A (u.1.1 * g) = 0 := of_not_not fun k => e (apply_VV_mul_of_nInv (lr_N hn) u g ▸ lev _ k)
        simp only [this, zero_mul]
      simp [this]
  simp only [e1, e2] at c2 c3
  exact ⟨c2, u3.trans c3⟩
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂ ideleToAdele)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def hS (x : AdelicRowVector F (Fin n)) : Set ℝ := {r | ∃ t ∈ I1 F, Lev 1 (ideleToAdele t • x) ∧ r = ‖inf (ideleToAdele t • x)‖}
def hX (x : AdelicRowVector F (Fin n)) : ℝ := sInf (hS x)
theorem hS_bdd (x : AdelicRowVector F (Fin n)) : BddBelow (hS x) := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _⟩
theorem hX_le_norm_inf_smul {x : AdelicRowVector F (Fin n)} {t} (ht : t ∈ I1 F) (h : Lev 1 (ideleToAdele t • x)) : hX x ≤ ‖inf (ideleToAdele t • x)‖ :=
  csInf_le (hS_bdd x) ⟨t, ht, h, rfl⟩
def natCastUnit₂ {N : ℕ} (h : 0 < N) : Fˣ := Units.mk0 (N : F) (Nat.cast_ne_zero.2 h.ne')
theorem hX_le_mul_norm_inf {x : AdelicRowVector F (Fin n)} {N : ℕ} (hN : 0 < N) (h : Lev N x) : hX x ≤ N * ‖inf x‖ := by
  have e : ideleToAdele (principalIdele₂ F (natCastUnit₂ hN)) • x = φK F N • x := by rw [LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; rfl
  have := hX_le_norm_inf_smul (x := x) (t := principalIdele₂ F (natCastUnit₂ hN)) (ideleNorm_principal_eq_one _) (by rw [e, lev_nat]; exact h)
  rwa [e, inf_nat, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at this
theorem hS_ne (x : AdelicRowVector F (Fin n)) : (hS x).Nonempty := by
  obtain ⟨N, h0, h⟩ := lev_cpt (isCompact_singleton (x := x))
  have e : ideleToAdele (principalIdele₂ F (natCastUnit₂ h0)) • x = φK F N • x := by rw [LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; rfl
  exact ⟨_, principalIdele₂ F (natCastUnit₂ h0), ideleNorm_principal_eq_one _, by rw [e, lev_nat]; exact h x rfl, rfl⟩
theorem zero_le_hX (x : AdelicRowVector F (Fin n)) : 0 ≤ hX x := Real.sInf_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _)
theorem measurable_hX : Measurable (hX : AdelicRowVector F (Fin n) → ℝ) := by
  refine measurable_of_Iio fun r => IsOpen.measurableSet ?_
  have : hX ⁻¹' Set.Iio r = ⋃ t : I1 F, {x : AdelicRowVector F (Fin n) | Lev 1 (ideleToAdele t.1 • x) ∧ ‖inf (ideleToAdele t.1 • x)‖ < r} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq, hX]
    rw [csInf_lt_iff (hS_bdd x) (hS_ne x)]
    constructor
    · rintro ⟨_, ⟨t, ht, h, rfl⟩, l⟩; exact ⟨⟨t, ht⟩, h, l⟩
    · rintro ⟨⟨t, ht⟩, h, l⟩; exact ⟨_, ⟨t, ht, h, rfl⟩, l⟩
  rw [this]
  refine isOpen_iUnion fun t => ?_
  have c : Continuous fun x : AdelicRowVector F (Fin n) => ideleToAdele t.1 • x := continuous_const_smul _
  exact ((lev_open 1).preimage c).inter (isOpen_lt (inf_cont.comp c).norm continuous_const)
theorem det_bd {x y : AdelicRowVector F (Fin 2)} {u : IdeleGroup₃ F} (hu : x 0 * y 1 - x 1 * y 0 = ideleToAdele u) (hx : Lev 1 x) (hy : Lev 1 y) :
    abI u ≤ (2 * ‖inf x‖ * ‖inf y‖) ^ dK F := by
  set B := 2 * ‖inf x‖ * ‖inf y‖ with hB
  have B0 : 0 ≤ B := by positivity
  have lv : ∀ {z : AdelicRowVector F (Fin 2)} (i), Lev 1 z → (z i).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := fun i h => by simpa using h i
  have hf : u.2.val ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := by
    have : (ideleToAdele u).2 = (x 0).2 * (y 1).2 - (x 1).2 * (y 0).2 := by rw [← hu]; rfl
    have e : (ideleToAdele u).2 = u.2.val := rfl
    rw [← e, this]
    exact sub_mem (mul_mem (lv 0 hx) (lv 1 hy)) (mul_mem (lv 1 hx) (lv 0 hy))
  have hF : abF u.2 ≤ 1 := by
    have := finprod_induction (f := fun v => ‖ev v u.2.val‖) (fun a : ℝ => 0 ≤ a ∧ a ≤ 1) ⟨zero_le_one, le_rfl⟩
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun v => ⟨norm_nonneg _, mem_integralFiniteAdeles.1 hf v⟩
    exact this.2
  have hi : ‖(ideleToAdele u).1‖ ≤ B := by
    have : (ideleToAdele u).1 = (x 0).1 * (y 1).1 - (x 1).1 * (y 0).1 := by rw [← hu]; rfl
    rw [this]
    have a : ∀ i, ‖(x i).1‖ ≤ ‖inf x‖ := fun i => norm_le_pi_norm (inf x) i
    have b : ∀ i, ‖(y i).1‖ ≤ ‖inf y‖ := fun i => norm_le_pi_norm (inf y) i
    refine (norm_sub_le _ _).trans ?_
    have c1 := (norm_mul_le (x 0).1 (y 1).1).trans (mul_le_mul (a 0) (b 1) (norm_nonneg _) (norm_nonneg _))
    have c2 := (norm_mul_le (x 1).1 (y 0).1).trans (mul_le_mul (a 1) (b 0) (norm_nonneg _) (norm_nonneg _))
    rw [hB]; linarith
  have r : ∀ w, |(u.1.1 w : ℝ)| ≤ B := fun w =>
    ((norm_le_pi_norm (ideleToAdele u).1.1 w).trans (norm_fst_le _)).trans hi
  have c : ∀ w, ‖(u.1.2 w : ℂ)‖ ≤ B := fun w =>
    ((norm_le_pi_norm (ideleToAdele u).1.2 w).trans (norm_snd_le _)).trans hi
  rw [ideleNorm_eq_prod]
  calc _ ≤ (∏ w, |(u.1.1 w : ℝ)|) * (∏ w, ‖(u.1.2 w : ℂ)‖ ^ 2) * 1 := by gcongr
    _ ≤ (∏ _w : RP F, B) * (∏ _w : CP F, B ^ 2) * 1 := by
        gcongr
        · exact r _
        · exact c _
    _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, mul_one, dK, ← pow_mul, pow_add]
def hH (g : G F n) : ℝ := hX (lr g)
theorem act_e (g : G F n) (t) : act (rv (eA n F)) (scA t * g) = ideleToAdele t • lr g := act_sc_mul _ _ _
theorem minimalVector_le_height (hn : 0 < n) (g : G F n) : mv g ≤ hH g := by
  refine le_csInf (hS_ne _) ?_
  rintro _ ⟨t, ht, h, rfl⟩
  have e0 : eA n F ≠ 0 := fun e => by
    have := congrFun e ⟨n - 1, by omega⟩
    simp [eA, show n - 1 + 1 = n by omega] at this
  rw [← act_e] at h ⊢
  exact mv_le e0 ht h
theorem lastBasisVector_two {A : Type} [CommRing A] : (eA 2 A) = ![0, 1] := by
  funext i; fin_cases i <;> simp [eA]
theorem short_vector_dichotomy (g : G F 2) : hH g ≤ 2 * mv g ∨ Real.exp (2 * tG g) ≤ 4 * mv g * hH g := by
  have m0 := mv_pos g
  obtain ⟨_, ⟨ξ, x0, t₀, ht₀, hl, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (minimalVectorSet_nonempty g) (show mv g < 2 * mv g by linarith)
  by_cases z : ξ 0 = 0
  · left
    have x1 : ξ 1 ≠ 0 := fun e => x0 (funext fun i => by fin_cases i <;> simp [z, e])
    have e1 : ξ = ξ 1 • eA 2 F := by
      rw [lastBasisVector_two]; funext i; fin_cases i <;> simp [z]
    have e2 : act (rv ξ) (scA t₀ * g) = ideleToAdele (principalIdele₂ F (Units.mk0 _ x1) * t₀) • lr g := by
      rw [act_sc_mul, map_mul, mul_smul, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq, smul_comm]
      congr 1
      conv_lhs => rw [e1, rationalVector_smul, act_smul]
      rw [lr]; rfl
    rw [e2] at hl lt
    exact (hX_le_norm_inf_smul (mul_mem (ideleNorm_principal_eq_one _) ht₀) hl).trans lt.le
  · right
    have key : ∀ r ∈ hS (lr g), Real.exp (2 * tG g) ≤ 4 * mv g * r := by
      rintro _ ⟨t, ht, hx, rfl⟩
      set y := act (rv ξ) (scA t₀ * g) with hy
      set x := ideleToAdele t • lr g with hxx
      let u : IdeleGroup₃ F := t * t₀ * principalIdele₂ F (Units.mk0 _ (neg_ne_zero.2 z)) * adelicDet g
      have e : x 0 * y 1 - x 1 * y 0 = ideleToAdele u := by
        simp only [u, map_mul, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
        rw [hy, hxx, act_sc_mul, lr]
        simp only [Pi.smul_apply, smul_eq_mul, act, vecMul, dotProduct, Fin.sum_univ_two, lastBasisVector_two, rv, Matrix.det_fin_two]
        simp
        have jv : ∀ a b, (jG g).val a b = adelicMatrixHom₂ g a b := fun _ _ => rfl
        simp only [jv]; ring
      have b := det_bd e hx hl
      have a1 : abI u = ad g := by
        have h1 : abI t = 1 := ht
        have h2 : abI t₀ = 1 := ht₀
        simp only [u, ideleNorm_mul₃, h1, h2, ideleNorm_principal_eq_one, ad]; simp
      rw [a1, ad_eq] at b
      have d0 : dK F ≠ 0 := dK_pos.ne'
      have e3 : Real.exp (nd F (Fin 2) * tG g) = Real.exp (2 * tG g) ^ dK F := by
        rw [← Real.exp_nat_mul, nd, Fintype.card_fin]; congr 1; push_cast; ring
      rw [e3] at b
      have := le_of_pow_le_pow_left₀ d0 (by positivity) b
      have m2 := norm_nonneg (inf x)
      nlinarith
    have := le_csInf (hS_ne (lr g)) fun r hr => (div_le_iff₀' (by positivity : 0 < 4 * mv g)).2 (key r hr)
    exact (div_le_iff₀' (by positivity : 0 < 4 * mv g)).1 this
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂ ideleToAdele)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (F) in
def RationalWeylElement : GL (Fin 2) F := ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
theorem perm_bd {x y : AdelicRowVector F (Fin 2)} (h : ∀ i, ∃ j, y i = x j ∨ y i = -x j) {N : ℕ} :
    ‖inf y‖ ≤ ‖inf x‖ ∧ (Lev N x → Lev N y) := by
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_, fun l i => ?_⟩
  · obtain ⟨j, e | e⟩ := h i
    · simp only [inf, e]; exact norm_le_pi_norm (inf x) j
    · simp only [inf, e, Prod.fst_neg, norm_neg]; exact norm_le_pi_norm (inf x) j
  · obtain ⟨j, e | e⟩ := h i
    · rw [e]; exact l j
    · rw [e, Prod.snd_neg, mul_neg]; exact neg_mem (l j)
theorem act_J (x : AdelicRowVector F (Fin 2)) : act x (rationalToAdelicGL₄ F _ (RationalWeylElement F)) = ![-x 1, x 0] := by
  funext i
  simp only [act, adelicMatrix_rationalGL, vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp [RationalWeylElement]
theorem act_inv_rationalWeylElement (x : AdelicRowVector F (Fin 2)) : act x (rationalToAdelicGL₄ F _ (RationalWeylElement F))⁻¹ = ![x 1, -x 0] := by
  have : act (![x 1, -x 0] : AdelicRowVector F (Fin 2)) (rationalToAdelicGL₄ F _ (RationalWeylElement F)) = x := by
    rw [act_J]; funext i; fin_cases i <;> simp
  conv_lhs => rw [← this]
  rw [act_inv]
theorem mv_J (g : G F 2) : mv (g * (rationalToAdelicGL₄ F _ (RationalWeylElement F))⁻¹) = mv g := by
  have e : mvS (g * (rationalToAdelicGL₄ F _ (RationalWeylElement F))⁻¹) = mvS g := by
    ext r
    constructor
    · rintro ⟨ξ, a, t, b, c, rfl⟩
      rw [← mul_assoc, act_mul] at c ⊢
      rw [act_inv_rationalWeylElement] at c ⊢
      set x := act (rv ξ) (scA t * g)
      have p : ∀ i, ∃ j, (![x 1, -x 0] : AdelicRowVector F (Fin 2)) i = x j ∨ (![x 1, -x 0] : AdelicRowVector F (Fin 2)) i = -x j := fun i => by
        fin_cases i
        exacts [⟨1, .inl rfl⟩, ⟨0, .inr rfl⟩]
      have q : ∀ i, ∃ j, x i = (![x 1, -x 0] : AdelicRowVector F (Fin 2)) j ∨ x i = -(![x 1, -x 0] : AdelicRowVector F (Fin 2)) j := fun i => by
        fin_cases i
        · exact ⟨1, .inr (by simp)⟩
        · exact ⟨0, .inl (by simp)⟩
      refine ⟨ξ, a, t, b, (perm_bd q).2 c, ?_⟩
      exact le_antisymm (perm_bd (N := 1) p).1 (perm_bd (N := 1) q).1
    · rintro ⟨ξ, a, t, b, c, rfl⟩
      set x := act (rv ξ) (scA t * g) with hx
      have ex : act (rv ξ) (scA t * (g * (rationalToAdelicGL₄ F _ (RationalWeylElement F))⁻¹)) = ![x 1, -x 0] := by
        rw [← mul_assoc, act_mul, act_inv_rationalWeylElement]
      have p : ∀ i, ∃ j, (![x 1, -x 0] : AdelicRowVector F (Fin 2)) i = x j ∨ (![x 1, -x 0] : AdelicRowVector F (Fin 2)) i = -x j := fun i => by
        fin_cases i
        exacts [⟨1, .inl rfl⟩, ⟨0, .inr rfl⟩]
      have q : ∀ i, ∃ j, x i = (![x 1, -x 0] : AdelicRowVector F (Fin 2)) j ∨ x i = -(![x 1, -x 0] : AdelicRowVector F (Fin 2)) j := fun i => by
        fin_cases i
        · exact ⟨1, .inr (by simp)⟩
        · exact ⟨0, .inl (by simp)⟩
      refine ⟨ξ, a, t, b, ex ▸ (perm_bd p).2 c, ?_⟩
      rw [ex]
      exact le_antisymm (perm_bd (N := 1) q).1 (perm_bd (N := 1) p).1
  show sInf (mvS _) = sInf (mvS _)
  rw [e]
theorem iT2 (g : G F 2) : iT g = scA (adelicDet g)⁻¹ * (rationalToAdelicGL₄ F _ (RationalWeylElement F) * g * (rationalToAdelicGL₄ F _ (RationalWeylElement F))⁻¹) := by
  apply vG_injective
  set A := adelicMatrixHom₂ g with hA
  set B := adelicMatrixHom₂ g⁻¹ with hB
  have AB : A * B = 1 := by rw [hA, hB, ← map_mul, mul_inv_cancel, map_one]
  have BA : B * A = 1 := by rw [hA, hB, ← map_mul, inv_mul_cancel, map_one]
  have dt : A.det = ideleToAdele (adelicDet g) := LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA g
  have adj : adjugate A = A.det • B := by
    calc adjugate A = (B * A) * adjugate A := by rw [BA, one_mul]
      _ = B * (A * adjugate A) := by rw [mul_assoc]
      _ = _ := by rw [mul_adjugate, Matrix.mul_smul, mul_one]
  have di : ideleToAdele (adelicDet g)⁻¹ * A.det = 1 := by rw [dt, ← map_mul, inv_mul_cancel, map_one]
  have Bc : B = ideleToAdele (adelicDet g)⁻¹ • adjugate A := by rw [adj, smul_smul, di, one_smul]
  have j1 : adelicMatrixHom₂ (rationalToAdelicGL₄ F _ (RationalWeylElement F)) = !![0, 1; -1, 0] := by
    rw [adelicMatrix_rationalGL]; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [RationalWeylElement]
  have j2 : adelicMatrixHom₂ (rationalToAdelicGL₄ F _ (RationalWeylElement F))⁻¹ = !![0, -1; 1, 0] := by
    rw [← map_inv, adelicMatrix_rationalGL]
    have : ((RationalWeylElement F)⁻¹ : GL (Fin 2) F).val = !![0, -1; 1, 0] := rfl
    rw [this]; refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp
  rw [vG_iT_eq_transpose, map_mul, map_mul, map_mul, vG_scA_eq_diagonal, j1, j2, ← hB, ← hA, Bc, adjugate_fin_two]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]
theorem dd'_eq (g : G F 2) : dd' g = dd g := by
  have a0 : abI (adelicDet g) = Real.exp (2 * dK F * tG g) := by
    have := ad_eq g
    rw [nd, Fintype.card_fin] at this
    simpa [ad] using this
  set c : IdeleGroup₃ F := aI (2 * tG g) * (adelicDet g)⁻¹ with hc
  have c1 : c ∈ I1 F := by
    show abI c = 1
    rw [hc, ideleNorm_mul₃, ideleNorm_inv, a0, ideleNorm_archimedeanScalar, ← Real.exp_neg, ← Real.exp_add]
    simp; ring
  have e : (adelicDet g)⁻¹ = aI (-(2 * tG g)) * c := by
    rw [hc, ← mul_assoc, aI_neg_eq_inv, inv_mul_cancel, one_mul]
  rw [dd', normalizedMinimalVector_eq, normalizedMinimalVector_eq, tG_iT_eq_neg, iT2, e, adelicScalar_mul, mul_assoc, mv_a, mv_I1 c1, mul_assoc, mv_rat, mv_J, ← mul_assoc,
    ← Real.exp_add]
  congr 2; ring
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer AutomorphicRepresentationsGL RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK jG adelicMatrixHom₂ ideleToAdele)
variable {F : Type} [Field F] [NumberField F]
def hh (g : G F 2) : ℝ := hH g * Real.exp (-tG g)
def Tw (M : ℕ) (g : G F 2) : ℝ := min 1 (hh g) ^ M
theorem tG_eq_log_ad_div_two_mul (g : G F 2) : tG g = Real.log (ad g) / (2 * dK F) := by
  simp [tG, ad, Fintype.card_fin]
theorem dd_le_hh_gl2 (g : G F 2) : dd g ≤ hh g := by
  rw [normalizedMinimalVector_eq, hh, mul_comm (hH g)]
  exact mul_le_mul_of_nonneg_left (minimalVector_le_height (by norm_num) g) (Real.exp_pos _).le
theorem auxGL2Function_pos (g : G F 2) : 0 < hh g := (normalizedMinimalVector_pos g).trans_le (dd_le_hh_gl2 g)
theorem Tw_pos (M) (g : G F 2) : 0 < Tw M g := pow_pos (lt_min one_pos (auxGL2Function_pos g)) M
theorem Tw_le (M) (g : G F 2) : Tw M g ≤ 1 := pow_le_one₀ (lt_min one_pos (auxGL2Function_pos g)).le (min_le_left _ _)
theorem pInv_hh : IsMirabolicRationalInvariant (hh : G F 2 → ℝ) := fun δ a g => by
  simp only [hh, hH, lr_P (by norm_num) δ a, tG_eq_log_ad_div_two_mul, ad_P δ a]
theorem nInv_hh : IsAdelicUnipotentInvariant (hh : G F 2 → ℝ) := fun u a g => by
  simp only [hh, hH, lr_N (by norm_num) u a, tG_eq_log_ad_div_two_mul, ad_N u a]
theorem measurable_auxGL2Function : Measurable (hh : G F 2 → ℝ) :=
  (measurable_hX.comp lr_cont.measurable).mul (Real.measurable_exp.comp continuous_logNormDet.measurable.neg)
theorem Tw_meas (M) : Measurable (Tw (F := F) M) := (measurable_const.min measurable_auxGL2Function).pow_const M
theorem Tw_P (M) : IsMirabolicRationalInvariant (Tw (F := F) M) := fun δ a g => by simp only [Tw, pInv_hh δ a]
theorem Tw_N (M) : IsAdelicUnipotentInvariant (Tw (F := F) M) := fun u a g => by simp only [Tw, nInv_hh u a]
theorem Tw_inv (M) (g : G F 2) : (Tw M g)⁻¹ ≤ MM g ^ M := by
  rw [Tw, ← inv_pow]
  refine pow_le_pow_left₀ (inv_nonneg.2 (lt_min one_pos (auxGL2Function_pos g)).le) ?_ M
  have d0 := normalizedMinimalVector_pos g
  have m1 : (min 1 (dd g))⁻¹ ≤ MM g := by
    rcases le_total 1 (dd g) with h | h
    · rw [min_eq_left h, inv_one]; exact (le_max_left _ _).trans (le_max_left _ _)
    · rw [min_eq_right h]
      unfold MM
      exact ((le_max_left (dd g)⁻¹ (dd' g)⁻¹).trans (le_max_right _ _)).trans (le_max_left _ _)
  exact (inv_anti₀ (lt_min one_pos d0) (min_le_min le_rfl (dd_le_hh_gl2 g))).trans m1
theorem exp_neg_centralCoord_le_max_inv_absDet (g : G F 2) : Real.exp (-tG g) ≤ max 1 (ad g)⁻¹ := by
  rcases le_total 0 (tG g) with h | h
  · exact (Real.exp_le_one_iff.2 (by linarith)).trans (le_max_left _ _)
  · refine le_max_of_le_right ?_
    rw [ad_eq, ← Real.exp_neg, nd, Fintype.card_fin]
    refine Real.exp_le_exp.2 ?_
    have : (1 : ℝ) ≤ dK F := by exact_mod_cast dK_pos
    push_cast; nlinarith
theorem Tw_key {L : ℕ} (hL : 0 < L) (M : ℕ) {g : G F 2} (hl : Lev L (lr g)) :
    Tw M g * (1 + ‖inf (lr g)‖) ^ (-(M : ℝ)) ≤ (4 * L * dd g * max 1 (ad g)⁻¹) ^ M := by
  have m0 := mv_pos g
  have d0 := normalizedMinimalVector_pos g
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have x1 : (1 : ℝ) ≤ max 1 (ad g)⁻¹ := le_max_left _ _
  have p1 : (1 + ‖inf (lr g)‖) ^ (-(M : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (inf (lr g))]) (by simp)
  have ddm : dd g = Real.exp (-tG g) * mv g := normalizedMinimalVector_eq g
  rcases short_vector_dichotomy g with h | h
  · calc _ ≤ Tw M g * 1 := mul_le_mul_of_nonneg_left p1 (Tw_pos M g).le
      _ ≤ (2 * dd g) ^ M := by
          rw [mul_one, Tw]
          refine pow_le_pow_left₀ (lt_min one_pos (auxGL2Function_pos g)).le ((min_le_right _ _).trans ?_) M
          rw [hh, ddm]; nlinarith [Real.exp_pos (-tG g)]
      _ ≤ _ := by
          have : (1 : ℝ) ≤ L * max 1 (ad g)⁻¹ := one_le_mul_of_one_le_of_one_le L1 x1
          exact pow_le_pow_left₀ (by positivity) (by nlinarith) M
  · have hx := hX_le_mul_norm_inf hL hl
    have e2 : Real.exp (2 * tG g) = Real.exp (tG g) * Real.exp (tG g) := by rw [← Real.exp_add]; ring_nf
    have E0 := Real.exp_pos (tG g)
    have big : Real.exp (tG g) / (4 * L * dd g) ≤ ‖inf (lr g)‖ := by
      rw [div_le_iff₀ (by positivity), ddm]
      have : Real.exp (tG g) * Real.exp (-tG g) = 1 := by rw [← Real.exp_add]; simp
      have hH' : hH g ≤ L * ‖inf (lr g)‖ := hx
      nlinarith [mul_le_mul_of_nonneg_left hH' (by positivity : (0 : ℝ) ≤ 4 * mv g)]
    have q0 : 0 < Real.exp (tG g) / (4 * L * dd g) := by positivity
    calc _ ≤ 1 * (Real.exp (tG g) / (4 * L * dd g)) ^ (-(M : ℝ)) :=
          mul_le_mul (Tw_le M g) (Real.rpow_le_rpow_of_nonpos q0 (by linarith) (by simp)) (by positivity) zero_le_one
      _ = (4 * L * dd g * Real.exp (-tG g)) ^ M := by
          rw [one_mul, Real.rpow_neg q0.le, Real.rpow_natCast, ← inv_pow, inv_div, div_eq_mul_inv, ← Real.exp_neg]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (exp_neg_centralCoord_le_max_inv_absDet g) (by positivity)) M
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer AutomorphicRepresentationsGL RankinSelbergTheory.C2
variable {F : Type} [Field F] [NumberField F]
theorem pow_mul_inv_pow_eq_one {a : ℝ} (a0 : 0 < a) (k : ℕ) : a ^ k * a⁻¹ ^ k = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ a0.ne', one_pow]
theorem claim {d A x : ℝ} {i j k M : ℕ} (d0 : 0 < d) (A0 : 0 ≤ A) (x1 : 1 ≤ x) (hM : M = j + i + k) :
    max 1 d⁻¹ ^ j * d⁻¹ ^ i * min 1 (A * d ^ M * x) ≤ (A + 1) * x := by
  rcases le_total 1 d with h | h
  · have y : max 1 d⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ h)
    rw [y, one_pow, one_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h)) (min_le_left _ _)
          (le_min zero_le_one (by positivity)) zero_le_one
      _ ≤ _ := by nlinarith
  · have y : max 1 d⁻¹ = d⁻¹ := max_eq_right ((one_le_inv₀ d0).2 h)
    rw [y]
    have a := pow_mul_inv_pow_eq_one d0 j; have b := pow_mul_inv_pow_eq_one d0 i
    calc _ ≤ d⁻¹ ^ j * d⁻¹ ^ i * (A * d ^ M * x) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (d ^ j * d⁻¹ ^ j) * (d ^ i * d⁻¹ ^ i) * (A * d ^ k * x) := by rw [hM, pow_add, pow_add]; ring
      _ = A * d ^ k * x := by rw [a, b]; ring
      _ ≤ A * 1 * x := by gcongr; exact pow_le_one₀ d0.le h
      _ ≤ _ := by nlinarith
theorem min_product_le_mul_of_le_one {a d m φ B A : ℝ} {r r0 M S : ℕ} (a0 : 0 < a) (a1 : a ≤ 1) (d0 : 0 < d) (hm : d * a ≤ m) (A0 : 0 ≤ A)
    (φ0 : 0 ≤ φ) (hφ : φ ≤ B ^ 2 * (max 1 d⁻¹ * a⁻¹) ^ (2 * r)) (hS : S = M + 2 * r + r0 + 1) (hM : 2 * r + r0 ≤ M) :
    φ * min 1 a ^ S * min 1 (A * d ^ M * max 1 a⁻¹ ^ M) * m⁻¹ ^ r0 ≤ B ^ 2 * (A + 1) * a := by
  have b1 : 1 ≤ a⁻¹ := (one_le_inv₀ a0).2 a1
  rw [min_eq_right a1, max_eq_right b1]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hM
  have c := claim (i := r0) (j := 2 * r) (k := k) (M := M) d0 A0 (one_le_pow₀ b1 : 1 ≤ a⁻¹ ^ M) hk
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have mi : m⁻¹ ^ r0 ≤ d⁻¹ ^ r0 * a⁻¹ ^ r0 := by
    rw [← mul_pow, ← mul_inv]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hm) r0
  have B0 : 0 ≤ B ^ 2 := sq_nonneg _
  calc _ ≤ B ^ 2 * (max 1 d⁻¹ * a⁻¹) ^ (2 * r) * a ^ S * min 1 (A * d ^ M * a⁻¹ ^ M) * (d⁻¹ ^ r0 * a⁻¹ ^ r0) := by
        have : 0 ≤ min 1 (A * d ^ M * a⁻¹ ^ M) := le_min zero_le_one (by positivity)
        gcongr
    _ = B ^ 2 * (max 1 d⁻¹ ^ (2 * r) * d⁻¹ ^ r0 * min 1 (A * d ^ M * a⁻¹ ^ M)) * a ^ S * a⁻¹ ^ (2 * r + r0) := by
        rw [mul_pow, pow_add]; ring
    _ ≤ B ^ 2 * ((A + 1) * a⁻¹ ^ M) * a ^ S * a⁻¹ ^ (2 * r + r0) := by gcongr
    _ = B ^ 2 * (A + 1) * a * ((a ^ M * a⁻¹ ^ M) * (a ^ (2 * r + r0) * a⁻¹ ^ (2 * r + r0))) := by
        rw [hS, show M + 2 * r + r0 + 1 = 1 + M + (2 * r + r0) by ring, pow_add, pow_add, pow_one]; ring
    _ = _ := by rw [pow_mul_inv_pow_eq_one a0, pow_mul_inv_pow_eq_one a0]; ring
theorem min_product_le_mul_inv {a d m φ B A : ℝ} {r e ρ M : ℕ} (a1 : 1 ≤ a) (d0 : 0 < d) (hm : m ^ e = d ^ e * a) (A0 : 0 ≤ A)
    (φ0 : 0 ≤ φ) (hφ : φ ≤ B ^ 2 * (max 1 d⁻¹ * a) ^ (2 * r)) (hM : M = 2 * r + e * ρ) (hρ : 2 * r + 1 ≤ ρ) (S : ℕ) :
    φ * min 1 a ^ S * min 1 (A * d ^ M * max 1 a⁻¹ ^ M) * m⁻¹ ^ (e * ρ) ≤ B ^ 2 * (A + 1) * a⁻¹ := by
  have a0 : 0 < a := one_pos.trans_le a1
  rw [min_eq_left a1, max_eq_left (inv_le_one_of_one_le₀ a1), one_pow, one_pow, mul_one, mul_one]
  have c : max 1 d⁻¹ ^ (2 * r) * d⁻¹ ^ (e * ρ) * min 1 (A * d ^ M) ≤ A + 1 := by
    simpa using claim (i := e * ρ) (j := 2 * r) (k := 0) (M := M) d0 A0 (le_refl (1 : ℝ)) (by omega)
  have mi : m⁻¹ ^ (e * ρ) = d⁻¹ ^ (e * ρ) * a⁻¹ ^ ρ := by
    rw [pow_mul, inv_pow, hm, mul_inv, mul_pow, ← inv_pow, ← pow_mul]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hρ
  have B0 : 0 ≤ B ^ 2 := sq_nonneg _
  rw [mi]
  calc _ ≤ B ^ 2 * (max 1 d⁻¹ * a) ^ (2 * r) * min 1 (A * d ^ M) * (d⁻¹ ^ (e * ρ) * a⁻¹ ^ ρ) := by gcongr
    _ = B ^ 2 * (max 1 d⁻¹ ^ (2 * r) * d⁻¹ ^ (e * ρ) * min 1 (A * d ^ M)) * a⁻¹ * (a ^ (2 * r) * a⁻¹ ^ (2 * r)) * a⁻¹ ^ k := by
        rw [mul_pow, hk, pow_add, pow_add, pow_one]; ring
    _ ≤ B ^ 2 * (A + 1) * a⁻¹ * 1 * 1 := by
        rw [pow_mul_inv_pow_eq_one a0]
        have : 0 ≤ max 1 d⁻¹ ^ (2 * r) * d⁻¹ ^ (e * ρ) * min 1 (A * d ^ M) :=
          mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
        gcongr
        all_goals first | exact c | exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ a1)
    _ = _ := by ring
theorem MM_le_max_mul_max (g : G F 2) : MM g ≤ max 1 (dd g)⁻¹ * max (ad g) (ad g)⁻¹ := by
  have y1 : (1 : ℝ) ≤ max 1 (dd g)⁻¹ := le_max_left _ _
  have a1 : (1 : ℝ) ≤ max (ad g) (ad g)⁻¹ := by
    rcases le_total 1 (ad g) with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ (ad_pos g)).2 h).trans (le_max_right _ _)
  rw [MM, dd'_eq, max_self]
  exact max_le (le_mul_of_one_le_right (by positivity) a1) (le_mul_of_one_le_left (by positivity) y1)
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer AutomorphicRepresentationsGL RankinSelbergTheory.C2
variable {F : Type} [Field F] [NumberField F]
theorem norm_sq_le_of_MG {φ' : G F 2 → ℂ} {r : ℕ} {B : ℝ} (hG : HasModerateGrowth₃ r B φ') (g : G F 2) : ‖φ' g‖ ^ 2 ≤ B ^ 2 * MM g ^ (2 * r) := by
  have h := hG g
  have : ‖φ' g‖ ≤ B * MM g ^ r := h
  calc ‖φ' g‖ ^ 2 ≤ (B * MM g ^ r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm r 2]
theorem fin4 (r : ℕ) : ∃ M S R : ℕ, ∀ {μ : Measure (G F 2)} [μ.IsHaarMeasure] {D DP}, IsRationalFundamentalDomain 2 μ D → IsRationalFundamentalDomain 1 μ DP →
    ∀ {φ' : G F 2 → ℂ} {B : ℝ} {L : ℕ}, Au φ' → HasModerateGrowth₃ r B φ' → 0 < L →
    ∫⁻ g in DP, ‖φ' g‖ₑ ^ 2 * ENNReal.ofReal (Tw M g * wt L R (lr g) * min 1 (ad g) ^ S) ∂μ ≠ ∞ := by
  set e := 2 * dK F with he
  have e2 : 2 ≤ e := by have := dK_pos (K := F); omega
  set ρ := 2 * r + 2
  set r₂ := e * ρ
  set M := 2 * r + r₂
  set r0 := e + 1
  set S := M + 2 * r + r0 + 1
  refine ⟨M, S, M + r₂, fun {μ _ D DP} hD hP φ' B L a' hG hL => ?_⟩
  set A : ℝ := (4 * L) ^ M
  have A0 : 0 ≤ A := by positivity
  have ndr : nd F (Fin 2) < r0 := by simp [nd, r0, he]
  have h1 : r0 ≤ r₂ := by simp only [r0, r₂, ρ]; nlinarith
  refine lintegral_mirabolic_domain_ne_top (n := 2) (by norm_num) hD hP (f := fun g => ‖φ' g‖ ^ 2 * min 1 (ad g) ^ S *
      min 1 (A * dd g ^ M * max 1 (ad g)⁻¹ ^ M)) (L := L) (r0 := r0) (r := r₂) (C := B ^ 2 * (A + 1))
    (((a'.cont.measurable.enorm.pow_const 2).mul ((((Tw_meas M).mul (wt_meas L _)).mul
      ((measurable_const.min ad_cont.measurable).pow_const S))).ennreal_ofReal)) (fun δ a g => ?_) hL ndr h1
    (fun g => ?_) (fun γ g => ?_) (fun g => ?_) (fun g l => ?_) fun g l => ?_
  · simp only [Tw_P M δ a, lr_P (by norm_num) δ a, ad_P δ a]
    obtain ⟨γ, -, rfl⟩ := a; rw [a'.inv]
  · have := ad_pos g; have := normalizedMinimalVector_pos g
    exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
  · simp only [a'.inv, ad_G, dd_ratG_mul]
  · have w0 := wt_nonneg L r₂ (lr g)
    have t0 := (Tw_pos M g).le
    have q : Tw M g * wt L (M + r₂ : ℕ) (lr g) ≤ min 1 (A * dd g ^ M * max 1 (ad g)⁻¹ ^ M) * wt L r₂ (lr g) := by
      have ew : wt L (M + r₂ : ℕ) (lr g) = wt L M (lr g) * wt L r₂ (lr g) := by rw [wt_mul]; push_cast; rfl
      rw [ew, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_min ?_ ?_) w0
      · exact mul_le_one₀ (Tw_le M g) (wt_nonneg _ _ _) (by
          unfold wt; split_ifs
          · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (inf (lr g))]) (by simp)
          · exact zero_le_one)
      · unfold wt; split_ifs with hl
        · have k := Tw_key hL M hl
          rw [mul_pow, mul_pow] at k
          exact k.trans_eq (by simp [A, mul_pow])
        · have := normalizedMinimalVector_pos g
          have h2 : (0 : ℝ) ≤ A * dd g ^ M * max 1 (ad g)⁻¹ ^ M := by positivity
          simp only [mul_zero]
          exact h2
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have s0 : 0 ≤ min 1 (ad g) ^ S := pow_nonneg (le_min zero_le_one (ad_pos g).le) S
    calc ‖φ' g‖ ^ 2 * (Tw M g * wt L (M + r₂ : ℕ) (lr g) * min 1 (ad g) ^ S)
        = ‖φ' g‖ ^ 2 * min 1 (ad g) ^ S * (Tw M g * wt L (M + r₂ : ℕ) (lr g)) := by ring
      _ ≤ ‖φ' g‖ ^ 2 * min 1 (ad g) ^ S * (min 1 (A * dd g ^ M * max 1 (ad g)⁻¹ ^ M) * wt L r₂ (lr g)) :=
          mul_le_mul_of_nonneg_left q (mul_nonneg (sq_nonneg _) s0)
      _ = _ := by ring
  · have a0 := ad_pos g
    have mm : MM g ≤ max 1 (dd g)⁻¹ * (ad g)⁻¹ := (MM_le_max_mul_max g).trans_eq (by rw [max_eq_right (l.trans ((one_le_inv₀ a0).2 l))])
    exact min_product_le_mul_of_le_one a0 l (normalizedMinimalVector_pos g) (normalizedMinimalVector_mul_absDet_le (n := 2) (by norm_num) l) A0 (sq_nonneg _)
      ((norm_sq_le_of_MG hG g).trans (by gcongr; all_goals first | exact mm | exact zero_le_MM g)) rfl (by omega)
  · have a0 := ad_pos g
    have mm : MM g ≤ max 1 (dd g)⁻¹ * ad g := (MM_le_max_mul_max g).trans_eq (by rw [max_eq_left ((inv_le_one_of_one_le₀ l).trans l)])
    have hm : mv g ^ e = dd g ^ e * ad g := by rw [he]; exact mv_pow g
    exact min_product_le_mul_inv l (normalizedMinimalVector_pos g) hm A0 (sq_nonneg _) ((norm_sq_le_of_MG hG g).trans (by gcongr; all_goals first | exact mm | exact zero_le_MM g)) rfl (by omega) S
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply)
open SymplecticTransfer (eA)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem vG_em_eq_embM (l : n ≤ m) (h : G F n) : adelicMatrixHom₂ (em l h) = upperLeftEmbedMatrix m (adelicMatrixHom₂ h) := congrArg Units.val (toAdelicGL_blockEmbedding l h)
theorem level_one_lastBasisVector : Lev 1 (rv (eA m F)) := fun i => by
  simp only [rv, eA, Nat.cast_one, one_mul]; split_ifs
  · exact (map_one (φK F)).symm ▸ (one_mem (IntegralFiniteAdeles₃ F))
  · exact (map_zero (φK F)).symm ▸ (zero_mem (IntegralFiniteAdeles₃ F))
theorem norm_inf_lastBasisVector_le_one : ‖inf (rv (eA m F))‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
  simp only [inf, rv, eA]; split_ifs
  · rw [map_one]; exact norm_one.le
  · rw [map_zero]; simp
theorem lr_em (l : n < m) (h : G F n) : lr (em l.le h) = rv (eA m F) := by
  rw [lr, act, vG_em_eq_embM, rationalVector_lastBasisVector]
  funext j
  rw [eA_vecMul_eq_last_row (by omega), upperLeftEmbedMatrix_apply, dif_neg (by simp; omega), ← eA_vecMul_eq_last_row (by omega) (1 : Matrix _ _ (AdeleRingProduct F)), vecMul_one]
theorem mv_em1 (l : n < m) {u : GG F m} (hu : u ∈ AdelicColumnRadical m F n) (h : G F n) : mv (u.1 * em l.le h) ≤ 1 := by
  have e : act (rv (eA m F)) (scA 1 * (u.1 * em l.le h)) = rv (eA m F) := by
    rw [adelicScalar_one, one_mul, ← lr, lr_N (by omega) u.1 (LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent (mem_adelicColumnRadical.1 hu)), lr_em l]
  have := mv_le (g := u.1 * em l.le h) (ξ := eA m F) (fun z => by
    have := congrFun z ⟨m - 1, by omega⟩; simp [eA] at this; omega) (one_mem _) (by rw [e]; exact level_one_lastBasisVector)
  rw [e] at this
  exact this.trans norm_inf_lastBasisVector_le_one
theorem vG_inv_eq_jG_inv (g : G F m) : adelicMatrixHom₂ g⁻¹ = ((jG g)⁻¹ : GL (Fin m) (AdeleRingProduct F)).val := by rw [← map_inv]; rfl
theorem mv_em2 (l : n < m) {u : GG F m} (hu : u ∈ AdelicColumnRadical m F (n + 1)) (h : G F n) : mv (iT (u.1 * em l.le h)) ≤ 1 := by
  let i : Fin m := ⟨n, l⟩
  have hc := mem_adelicColumnRadical.1 (inv_mem hu)
  have e : act (rv (Pi.single i 1)) (scA 1 * iT (u.1 * em l.le h)) = rv (Pi.single i 1) := by
    rw [adelicScalar_one, one_mul, act, vG_iT_eq_transpose, _root_.mul_inv_rev, map_mul, vG_inv_eq_jG_inv, vG_inv_eq_jG_inv, toAdelicGL_blockEmbedding, ← map_inv, emb_val,
      show ((jG u.1)⁻¹ : GL (Fin m) (AdeleRingProduct F)) = jH u⁻¹ from (map_inv jH u).symm]
    funext j
    have r1 : rv (Pi.single i (1 : F)) = (Pi.single i 1 : AdelicRowVector F (Fin m)) := funext fun j => by
      by_cases h : j = i
      · subst h; simp [rv]
      · simp [rv, h]
    rw [r1, single_one_vecMul, Matrix.row_apply, transpose_apply, Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
    · rw [show ((jH u⁻¹ : GL (Fin m) (AdeleRingProduct F))).val i i = 1 from (hc i i (.inr (by simp [i]))).trans (if_pos rfl), mul_one,
        upperLeftEmbedMatrix_apply, dif_neg (by simp [i])]
      by_cases hj : j = i
      · subst hj; simp
      · rw [one_apply_ne hj, Pi.single_eq_of_ne hj]
    · rw [show ((jH u⁻¹ : GL (Fin m) (AdeleRingProduct F))).val k i = 0 from (hc k i (.inr (by simp [i]))).trans (if_neg (Ne.symm hk)),
        mul_zero]
  have := mv_le (g := iT (u.1 * em l.le h)) (ξ := Pi.single i 1) (by simp) (one_mem _) (by
    rw [e]; intro j; simp only [rv, Pi.single_apply]; split_ifs
    · simp [one_mem (IntegralFiniteAdeles₃ F)]
    · simp [zero_mem (IntegralFiniteAdeles₃ F)])
  rw [e] at this
  refine this.trans ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_)
  simp only [inf, rv, Pi.single_apply]; split_ifs
  · rw [map_one]; exact norm_one.le
  · rw [map_zero]; simp
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply)
open SymplecticTransfer (eA)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
def ext (l : n ≤ m) {X : Type} [Zero X] (x : Fin n → X) : Fin m → X := fun j => if h : j.1 < n then x ⟨j, h⟩ else 0
theorem sum_ext (l : n ≤ m) {X : Type} [NonUnitalNonAssocSemiring X] (z : Fin n → X) (c : Fin m → X) :
    ∑ i, ext l z i * c i = ∑ i : Fin n, z i * c (Fin.castLE l i) := by
  refine (Finset.sum_of_injOn (Fin.castLE l) (Fin.castLE_injective l).injOn (by simp) (fun j _ hj => ?_)
    fun i _ => ?_).symm
  · have : ¬ j.1 < n := fun c => hj ⟨⟨j, c⟩, by simp, rfl⟩
    simp [ext, this]
  · simp [ext]
theorem ext_ne (l : n ≤ m) {ξ : Fin n → F} (h : ξ ≠ 0) : ext l ξ ≠ 0 := fun e => h (funext fun i => by
  simpa [ext] using congrFun e (Fin.castLE l i))
theorem rationalVector_extend (l : n ≤ m) (ξ : Fin n → F) : rv (ext l ξ) = ext l (rv ξ) := funext fun j => by
  simp only [rv, ext]; split_ifs <;> simp
theorem smul_ext (l : n ≤ m) (a : AdeleRingProduct F) (x : AdelicRowVector F (Fin n)) : a • ext l x = ext l (a • x) := funext fun j => by
  simp only [ext, Pi.smul_apply]; split_ifs <;> simp
theorem nrm_ext (l : n ≤ m) (x : AdelicRowVector F (Fin n)) : ‖inf (ext l x)‖ = ‖inf x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · simp only [inf, ext]; split_ifs
    · exact norm_le_pi_norm (inf x) _
    · simp
  · refine le_trans (le_of_eq ?_) (norm_le_pi_norm (inf (ext l x)) (Fin.castLE l i))
    simp [inf, ext]
theorem lev_ext (l : n ≤ m) {N : ℕ} {x : AdelicRowVector F (Fin n)} (h : Lev N x) : Lev N (ext l x) := fun j => by
  simp only [ext]; split_ifs
  · exact h _
  · simpa using zero_mem (IntegralFiniteAdeles₃ F)
theorem act_ext (l : n < m) {u : GG F m} (hu : u ∈ AdelicColumnRadical m F n) (h : G F n) (z : AdelicRowVector F (Fin n)) :
    act (ext l.le z) (iT (u.1 * em l.le h)) = ext l.le (act z (iT h)) := by
  have hc := mem_adelicColumnRadical.1 (inv_mem hu)
  rw [act, vG_iT_eq_transpose, _root_.mul_inv_rev, map_mul, vG_inv_eq_jG_inv, vG_inv_eq_jG_inv, toAdelicGL_blockEmbedding, ← map_inv, emb_val,
    show ((jG u.1)⁻¹ : GL (Fin m) (AdeleRingProduct F)) = jH u⁻¹ from (map_inv jH u).symm, transpose_mul, ← vecMul_vecMul]
  have e1 : ext l.le z ᵥ* ((jH u⁻¹ : GL (Fin m) (AdeleRingProduct F)).val)ᵀ = ext l.le z := funext fun j => by
    rw [vecMul, dotProduct, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), transpose_apply]
    · by_cases e : j.1 < n
      · rw [(hc j j (.inr e)).trans (if_pos rfl), mul_one]
      · simp [ext, e]
    · rw [transpose_apply]
      by_cases e : i.1 < n
      · rw [(hc j i (.inr e)).trans (if_neg hi), mul_zero]
      · simp [ext, e]
  rw [e1]
  funext j
  rw [vecMul, dotProduct, sum_ext]
  simp only [transpose_apply, upperLeftEmbedMatrix_apply, Fin.val_castLE]
  by_cases e : j.1 < n
  · simp only [ext, e, true_and, Fin.is_lt, dite_true, act, vG_iT_eq_transpose, vG_inv_eq_jG_inv, vecMul, dotProduct, transpose_apply]
  · simp only [ext, e, false_and, dite_false]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [one_apply_ne (fun c => e (by rw [c]; exact i.2)), mul_zero]
theorem mv_em3 (hn : 0 < n) (l : n < m) {u : GG F m} (hu : u ∈ AdelicColumnRadical m F n) (h : G F n) :
    mv (iT (u.1 * em l.le h)) ≤ mv (iT h) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_csInf (minimalVectorSet_nonempty _) ?_
  rintro _ ⟨ξ, a, t, b, c, rfl⟩
  have e : act (rv (ext l.le ξ)) (scA t * iT (u.1 * em l.le h)) = ext l.le (act (rv ξ) (scA t * iT h)) := by
    rw [act_sc_mul, act_sc_mul, rationalVector_extend, act_ext l hu, smul_ext]
  have := mv_le (ext_ne l.le a) b (by rw [e]; exact lev_ext l.le c)
  rwa [e, nrm_ext] at this
theorem tG_mul_em (l : n ≤ m) (u : GG F m) (h : G F n) : tG (u.1 * em l h) = Real.log (ad h) / (m * dK F) := by
  rw [logNormDet_mul, tG_eq_zero_of_mem_G1, zero_add, tG, det_em, Fintype.card_fin]; rfl
theorem tG_eq_log_ad_div (h : G F n) : tG h = Real.log (ad h) / (n * dK F) := by rw [tG, Fintype.card_fin]; rfl
theorem exp_div (a : ℝ) (ha : 0 < a) (c : ℝ) : Real.exp (Real.log a / c) = a ^ (1 / c) := by
  rw [Real.rpow_def_of_pos ha]; ring_nf
theorem bd1 (l : n < m) {u : GG F m} (hu : u ∈ AdelicColumnRadical m F n) (h : G F n) :
    dd (u.1 * em l.le h) ≤ ad h ^ (-(1 / (m * dK F : ℝ))) := by
  rw [normalizedMinimalVector_eq, tG_mul_em, Real.rpow_def_of_pos (ad_pos h), show -(Real.log (ad h) / (m * dK F)) =
    Real.log (ad h) * -(1 / (m * dK F : ℝ)) by ring]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (mv_em1 l hu h)
theorem bd2 (l : n < m) {u : GG F m} (hu : u ∈ AdelicColumnRadical m F (n + 1)) (h : G F n) :
    dd' (u.1 * em l.le h) ≤ ad h ^ (1 / (m * dK F : ℝ)) := by
  rw [dd', normalizedMinimalVector_eq, tG_iT_eq_neg, neg_neg, tG_mul_em, Real.rpow_def_of_pos (ad_pos h), div_eq_mul_one_div]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (mv_em2 l hu h)
theorem bd3 (hn : 0 < n) (l : n < m) {u : GG F m} (hu : u ∈ AdelicColumnRadical m F n) (h : G F n) :
    dd' (u.1 * em l.le h) ≤ ad h ^ (-(1 / (n * dK F : ℝ) - 1 / (m * dK F))) * dd' h := by
  rw [dd', normalizedMinimalVector_eq, tG_iT_eq_neg, neg_neg, tG_mul_em, dd', normalizedMinimalVector_eq, tG_iT_eq_neg, neg_neg, tG_eq_log_ad_div, Real.rpow_def_of_pos (ad_pos h), ← mul_assoc,
    ← Real.exp_add, show Real.log (ad h) * -(1 / (n * dK F : ℝ) - 1 / (m * dK F)) + Real.log (ad h) / (n * dK F) =
      Real.log (ad h) / (m * dK F) by ring]
  exact mul_le_mul_of_nonneg_left (mv_em3 hn l hu h) (Real.exp_pos _).le
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem le_pow_of {X T ε : ℝ} (T0 : 0 < T) (ε0 : 0 ≤ ε) (h1 : X ≤ 1) (h : T < 1 → X ≤ T ^ ε) : X ≤ T ^ ε := by
  by_cases t : T < 1
  · exact h t
  · exact h1.trans (Real.one_le_rpow (not_lt.1 t) ε0)
theorem le_min_rpow_of_le_rpow {a D X p e ε : ℝ} (a0 : 0 < a) (D0 : 0 < D) (ε0 : 0 < ε) (εp : ε ≤ p) (εe : ε ≤ 1 - e) (e0 : 0 ≤ e)
    (h1 : X ≤ 1) (h2 : X ≤ a ^ (-p)) (h3 : X ≤ a ^ p) (h4 : X ≤ a ^ (-e) * D) :
    X ≤ (min (min 1 D) (min a a⁻¹)) ^ ε := by
  have e1 : ε ≤ 1 := by linarith
  have kD : X ≤ D ^ ε := le_pow_of D0 ε0.le h1 fun d1 => by
    by_cases ha : 1 ≤ a
    · calc X ≤ a ^ (-e) * D := h4
        _ ≤ 1 * D := by gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith)
        _ = D ^ (1 : ℝ) := by simp
        _ ≤ D ^ ε := Real.rpow_le_rpow_of_exponent_ge D0 d1.le e1
    · by_cases ad : a ≤ D
      · exact h3.trans ((Real.rpow_le_rpow a0.le ad (by linarith)).trans (Real.rpow_le_rpow_of_exponent_ge D0 d1.le εp))
      · calc X ≤ a ^ (-e) * D := h4
          _ ≤ D ^ (-e) * D ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos D0 (not_le.1 ad).le (by linarith : -e ≤ 0)) D0.le
          _ = D ^ (1 - e) := by rw [← Real.rpow_add D0]; ring_nf
          _ ≤ D ^ ε := Real.rpow_le_rpow_of_exponent_ge D0 d1.le εe
  have kA : X ≤ a ^ ε := le_pow_of a0 ε0.le h1 fun a1 =>
    h3.trans (Real.rpow_le_rpow_of_exponent_ge a0 a1.le εp)
  have kB : X ≤ a⁻¹ ^ ε := le_pow_of (inv_pos.2 a0) ε0.le h1 fun a1 => by
    refine h2.trans ?_
    rw [Real.rpow_neg a0.le, ← Real.inv_rpow a0.le]
    exact Real.rpow_le_rpow_of_exponent_ge (inv_pos.2 a0) a1.le εp
  have k1 : X ≤ (1 : ℝ) ^ ε := by rw [Real.one_rpow]; exact h1
  rcases min_choice (min 1 D) (min a a⁻¹) with c | c <;> rw [c]
  · rcases min_choice 1 D with c' | c' <;> rw [c'] <;> assumption
  · rcases min_choice a a⁻¹ with c' | c' <;> rw [c'] <;> assumption
theorem realS2 {a D X e ε : ℝ} (a0 : 0 < a) (D0 : 0 < D) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1) (p : ℝ)
    (εp : ε ≤ p) (h1 : X ≤ 1) (h2 : X ≤ a ^ (-p)) (h4 : X ≤ a ^ (-e) * D) :
    X ≤ (min (min 1 a⁻¹) (D * max 1 a⁻¹)) ^ ε := by
  have Y0 : 0 < D * max 1 a⁻¹ := mul_pos D0 (lt_max_of_lt_left one_pos)
  have kD : X ≤ (D * max 1 a⁻¹) ^ ε := le_pow_of Y0 ε0.le h1 fun d1 => by
    refine le_trans ?_ (by simpa using Real.rpow_le_rpow_of_exponent_ge Y0 d1.le ε1)
    refine h4.trans ?_
    by_cases ha : 1 ≤ a
    · rw [max_eq_left (inv_le_one_of_one_le₀ ha)]
      rw [mul_one]; exact mul_le_of_le_one_left D0.le (Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith))
    · rw [max_eq_right ((one_le_inv₀ a0).2 (not_le.1 ha).le), mul_comm D]
      gcongr
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge a0 (not_le.1 ha).le (by linarith)
  have kB : X ≤ a⁻¹ ^ ε := le_pow_of (inv_pos.2 a0) ε0.le h1 fun a1 => by
    refine h2.trans ?_
    rw [Real.rpow_neg a0.le, ← Real.inv_rpow a0.le]
    exact Real.rpow_le_rpow_of_exponent_ge (inv_pos.2 a0) a1.le εp
  have k1 : X ≤ (1 : ℝ) ^ ε := by rw [Real.one_rpow]; exact h1
  rcases min_choice (min 1 a⁻¹) (D * max 1 a⁻¹) with c | c <;> rw [c]
  · rcases min_choice 1 a⁻¹ with c' | c' <;> rw [c'] <;> assumption
  · assumption
def AuxRealFunction (h : G F n) : ℝ := min (min 1 (dd' h)) (min (ad h) (ad h)⁻¹)
def SumSquaresSize (h : G F n) : ℝ := min (min 1 (ad h)⁻¹) (dd' h * max 1 (ad h)⁻¹)
theorem size_pos_of_rank_pos (hn : 0 < n) (h : G F n) : 0 < AuxRealFunction h := by
  have : NeZero n := ⟨hn.ne'⟩
  have := dd'_pos h; have := ad_pos h; unfold AuxRealFunction; positivity
theorem sumSquaresSize_pos (hn : 0 < n) (h : G F n) : 0 < SumSquaresSize h := by
  have : NeZero n := ⟨hn.ne'⟩
  have := dd'_pos h; have := ad_pos h; unfold SumSquaresSize; positivity
theorem exists_mul_size_pow_le_small (hn : 0 < n) : ∃ c > (0 : ℝ), ∀ h : G F n, c * AuxRealFunction h ^ n ≤ small h := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C, C0, hC⟩ := trans (F := F) hn
  refine ⟨min 1 C⁻¹, by positivity, fun h => ?_⟩
  set s := AuxRealFunction h
  have s0 := size_pos_of_rank_pos hn h
  have s1 : s ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have sn : s ^ n ≤ s := pow_le_of_le_one s0.le s1 hn.ne'
  have c1 : min 1 C⁻¹ * s ^ n ≤ s := (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans sn
  have sd : s ≤ dd' h := (min_le_left _ _).trans (min_le_right _ _)
  have dd1 : min 1 C⁻¹ * s ^ n ≤ dd h := by
    calc _ ≤ C⁻¹ * s ^ (n - 1) := mul_le_mul (min_le_right _ _) (pow_le_pow_of_le_one s0.le s1 (by omega))
            (by positivity) (by positivity)
      _ ≤ C⁻¹ * dd' h ^ (n - 1) := by gcongr
      _ ≤ C⁻¹ * (C * dd h) := by gcongr; exact hC h
      _ = dd h := by field_simp
  unfold small
  refine le_min (le_min (c1.trans s1) (le_min dd1 (c1.trans sd))) (le_min (c1.trans ?_) (c1.trans ?_))
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
theorem exists_mul_sumSquaresSize_pow_le_small (hn : 0 < n) : ∃ c > (0 : ℝ), ∀ h : G F n, c * SumSquaresSize h ^ n ≤ small2 h := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨C, C0, hC⟩ := trans (F := F) hn
  refine ⟨min 1 C⁻¹, by positivity, fun h => ?_⟩
  set s := SumSquaresSize h
  set Y := max 1 (ad h)⁻¹
  have Y1 : 1 ≤ Y := le_max_left _ _
  have s0 := sumSquaresSize_pos hn h
  have s1 : s ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have sn : s ^ n ≤ s := pow_le_of_le_one s0.le s1 hn.ne'
  have c1 : min 1 C⁻¹ * s ^ n ≤ s := (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans sn
  have sd : s ≤ dd' h * Y := min_le_right _ _
  have d0 := dd'_pos h
  have YY : Y ≤ Y ^ n := le_self_pow₀ Y1 hn.ne'
  have dd1 : min 1 C⁻¹ * s ^ n ≤ dd h * Y ^ n := by
    calc _ ≤ C⁻¹ * s ^ (n - 1) := mul_le_mul (min_le_right _ _) (pow_le_pow_of_le_one s0.le s1 (by omega))
            (by positivity) (by positivity)
      _ ≤ C⁻¹ * (dd' h * Y) ^ (n - 1) := by gcongr
      _ = C⁻¹ * dd' h ^ (n - 1) * Y ^ (n - 1) := by ring
      _ ≤ C⁻¹ * (C * dd h) * Y ^ n := mul_le_mul (mul_le_mul_of_nonneg_left (hC h) (inv_nonneg.2 C0.le))
          (pow_le_pow_right₀ Y1 (Nat.sub_le n 1)) (by positivity) (by have := normalizedMinimalVector_pos h; positivity)
      _ = dd h * Y ^ n := by field_simp
  have dd2 : min 1 C⁻¹ * s ^ n ≤ dd' h * Y ^ n :=
    c1.trans (sd.trans (mul_le_mul_of_nonneg_left YY d0.le))
  unfold small2
  rw [min_mul_of_nonneg (dd h) (dd' h) (by positivity : (0 : ℝ) ≤ Y ^ n)]
  exact le_min (le_min (c1.trans s1) (c1.trans ((min_le_left _ _).trans (min_le_right _ _)))) (le_min dd1 dd2)
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem pow_step {X S σ c : ℝ} {n N N' : ℕ} (X0 : 0 ≤ X) (S0 : 0 < S) (S1 : S ≤ 1) (c0 : 0 < c) {ε : ℝ} (ε0 : 0 < ε)
    (hX : X ≤ S ^ ε) (hc : c * S ^ n ≤ σ) (hN : (n * N : ℝ) ≤ ε * N') : X ^ N' ≤ (c⁻¹) ^ N * σ ^ N := by
  calc X ^ N' ≤ (S ^ ε) ^ N' := pow_le_pow_left₀ X0 hX N'
    _ = S ^ (ε * N') := by rw [← Real.rpow_natCast, ← Real.rpow_mul S0.le]
    _ ≤ S ^ ((n * N : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_ge S0 S1 (by push_cast; linarith)
    _ = (S ^ n) ^ N := by rw [Real.rpow_natCast, pow_mul]
    _ ≤ (c⁻¹ * σ) ^ N := pow_le_pow_left₀ (by positivity) (by rw [← div_eq_inv_mul, le_div_iff₀' c0]; exact hc) N
    _ = _ := mul_pow _ _ _
theorem ex_N (n N : ℕ) {ε : ℝ} (ε0 : 0 < ε) : ∃ N' : ℕ, (n * N : ℝ) ≤ ε * N' :=
  ⟨⌈(n * N : ℝ) / ε⌉₊, by rw [← div_le_iff₀' ε0]; exact Nat.le_ceil _⟩
theorem normalizedMinimalVector_unipotent_succ_le_small_pow (hn : 0 < n) (l : n < m) (N : ℕ) : ∃ N' : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (h : G F n) (u : GG F m),
    u ∈ AdelicColumnRadical m F (n + 1) → min 1 (min (dd (u.1 * em l.le h)) (dd' (u.1 * em l.le h))) ^ N' ≤ K * small h ^ N := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨hn.ne'⟩
  have d1 : (1 : ℝ) ≤ dK F := by exact_mod_cast AutomorphicRepresentationsGL.dK_pos (K := F)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have mn : (n : ℝ) ≤ m := by exact_mod_cast l.le
  have q1 : 1 / (n * dK F : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have pq : 1 / (m * dK F : ℝ) ≤ 1 / (n * dK F) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  set p := 1 / (m * dK F : ℝ)
  set q := 1 / (n * dK F : ℝ)
  have p0 : 0 < p := one_div_pos.2 (by nlinarith)
  have q0 : 0 < q := one_div_pos.2 (by nlinarith)
  obtain ⟨c, c0, hc⟩ := exists_mul_size_pow_le_small (F := F) hn
  obtain ⟨N', hN'⟩ := ex_N n N (mul_pos p0 q0)
  refine ⟨N', (c⁻¹) ^ N, by positivity, fun h u hu => ?_⟩
  have := normalizedMinimalVector_pos (u.1 * em l.le h); have := dd'_pos (u.1 * em l.le h)
  have X0 : 0 ≤ min 1 (min (dd (u.1 * em l.le h)) (dd' (u.1 * em l.le h))) := by positivity
  refine pow_step X0 (size_pos_of_rank_pos hn h) ((min_le_left _ _).trans (min_le_left _ _)) c0 (mul_pos p0 q0) ?_ (hc h) hN'
  refine le_min_rpow_of_le_rpow (ad_pos h) (dd'_pos h) (mul_pos p0 q0) (mul_le_of_le_one_right p0.le q1) (by nlinarith) (by linarith)
    (min_le_left _ _) (((min_le_right _ _).trans (min_le_left _ _)).trans (bd1 l (adelicColumnRadical_anti (Nat.le_succ n) hu) h))
    (((min_le_right _ _).trans (min_le_right _ _)).trans (bd2 l hu h))
    (((min_le_right _ _).trans (min_le_right _ _)).trans (bd3 hn l (adelicColumnRadical_anti (Nat.le_succ n) hu) h))
theorem normalizedMinimalVector_unipotent_le_small_pow (hn : 0 < n) (l : n < m) (N : ℕ) : ∃ N' : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (h : G F n) (u : GG F m),
    u ∈ AdelicColumnRadical m F n → min 1 (min (dd (u.1 * em l.le h)) (dd' (u.1 * em l.le h))) ^ N' ≤ K * small2 h ^ N := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨hn.ne'⟩
  have d1 : (1 : ℝ) ≤ dK F := by exact_mod_cast AutomorphicRepresentationsGL.dK_pos (K := F)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have mn : (n : ℝ) ≤ m := by exact_mod_cast l.le
  have q1 : 1 / (n * dK F : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
  have pq : 1 / (m * dK F : ℝ) ≤ 1 / (n * dK F) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  set p := 1 / (m * dK F : ℝ)
  set q := 1 / (n * dK F : ℝ)
  have p0 : 0 < p := one_div_pos.2 (by nlinarith)
  have q0 : 0 < q := one_div_pos.2 (by nlinarith)
  obtain ⟨c, c0, hc⟩ := exists_mul_sumSquaresSize_pow_le_small (F := F) hn
  obtain ⟨N', hN'⟩ := ex_N n N (mul_pos p0 q0)
  refine ⟨N', (c⁻¹) ^ N, by positivity, fun h u hu => ?_⟩
  have := normalizedMinimalVector_pos (u.1 * em l.le h); have := dd'_pos (u.1 * em l.le h)
  have X0 : 0 ≤ min 1 (min (dd (u.1 * em l.le h)) (dd' (u.1 * em l.le h))) := by positivity
  refine pow_step X0 (sumSquaresSize_pos hn h) ((min_le_left _ _).trans (min_le_left _ _)) c0 (mul_pos p0 q0) ?_ (hc h) hN'
  refine realS2 (ad_pos h) (dd'_pos h) (mul_pos p0 q0) (by nlinarith) (by linarith) (by linarith) p
    (mul_le_of_le_one_right p0.le q1) (min_le_left _ _)
    (((min_le_right _ _).trans (min_le_left _ _)).trans (bd1 l hu h))
    (((min_le_right _ _).trans (min_le_right _ _)).trans (bd3 hn l hu h))
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk xM xk_val_eq_xM xM_apply_eq_dite uniT_xk supA_xk_eq_dotProduct embed_mul_columnUnipotent xk_map_zero)
open SymplecticTransfer (eA)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ} {χ : AddChar (AdeleRingProduct F) ℂ}
theorem map_xk {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (l : n < m) (x : Fin n → A) :
    GeneralLinearGroup.map f (xk l x) = xk l (fun i => f (x i)) := Units.ext (Matrix.ext fun a b => by
  show f ((xk l x).val a b) = _
  rw [xk_val_eq_xM, xk_val_eq_xM, xM_apply_eq_dite, xM_apply_eq_dite]; split_ifs <;> simp [one_apply])
theorem det_columnUnipotent₂ {A : Type} [CommRing A] (l : n < m) (x : Fin n → A) : (xk l x).val.det = 1 := (uniT_xk l x).det
def yk (l : n < m) (x : Fin n → AdeleRingProduct F) : GG F m := mk1 (xk l x) (det_columnUnipotent₂ l x)
theorem jH_yk_eq_xk (l : n < m) (x : Fin n → AdeleRingProduct F) : jH (yk l x) = xk l x := jH_mk1_eq_self _ _
theorem yk_mem_VV (l : n < m) (x : Fin n → AdeleRingProduct F) : yk l x ∈ AdelicColumnRadical m F n := mem_adelicColumnRadical.2 (by
  rw [jH_yk_eq_xk]; intro i j hij
  rw [xk_val_eq_xM, xM_apply_eq_dite, dif_neg (by omega)]; simp [one_apply, eq_comm])
theorem superdiagonalSum_columnUnipotent₂ (l : n < m) (x : Fin n → AdeleRingProduct F) : sA (yk l x) = x ⬝ᵥ eA n (AdeleRingProduct F) := by rw [sA, jH_yk_eq_xk, supA_xk_eq_dotProduct]
theorem blockEmbedding_mul_columnUnipotent (l : n < m) (h : G F n) (x : Fin n → AdeleRingProduct F) :
    em l.le h * (yk l x).1 = (yk l ((jG h).val *ᵥ x)).1 * em l.le h := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
  rw [map_mul, map_mul, toAdelicGL_blockEmbedding, show jG (yk l x).1 = xk l x from jH_yk_eq_xk l x,
    show jG (yk l ((jG h).val *ᵥ x)).1 = xk l ((jG h).val *ᵥ x) from jH_yk_eq_xk l _, embed_mul_columnUnipotent])
theorem partialWhittakerCoefficient_mul_columnUnipotent (hχ : IsNondegenerateAdeleCharacter χ) {φ : G F m → ℂ} (hφ : IsMirabolicAutomorphic φ) (l : n < m) (h : G F n) (x : Fin n → AdeleRingProduct F) :
    PartialWhittakerCoefficient χ n φ (em l.le h * (yk l x).1) = χ (lr h ⬝ᵥ x) * PartialWhittakerCoefficient χ n φ (em l.le h) := by
  rw [blockEmbedding_mul_columnUnipotent, W_V hχ hφ (yk_mem_VV l _), superdiagonalSum_columnUnipotent₂, dotProduct_comm, dotProduct_mulVec, lr, act, rationalVector_lastBasisVector]; rfl
theorem yk_finite_part (l : n < m) (y : Fin n → FiniteAdeles₄ F) : (yk l fun i => ((0 : ArchimedeanCompletionProduct F), y i)).1 = (1, xk l y) := by
  show LocalHarmonicAnalysis.FlathNumberField.tG (xk l _) = _
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · show GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eR w) (xk l _) = 1
    rw [map_xk]; simp only [LocalHarmonicAnalysis.FlathNumberField.eR]; simp; exact xk_map_zero (A := ℝ) l
  · show GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) (xk l _) = 1
    rw [map_xk]; simp only [LocalHarmonicAnalysis.FlathNumberField.eC]; simp; exact xk_map_zero (A := ℂ) l
  · show GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct F) (FiniteAdeles₄ F)) (xk l _) = _
    rw [map_xk]; rfl
theorem continuous_columnUnipotent₄ (l : n < m) : Continuous (xk l : (Fin n → FiniteAdeles₄ F) → GL (Fin m) (FiniteAdeles₄ F)) := by
  have c : Continuous fun x : Fin n → FiniteAdeles₄ F => xM l x := by
    refine continuous_matrix fun a b => ?_
    simp only [xM_apply_eq_dite]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨c, c.comp continuous_neg⟩
end RankinSelbergTheory.C2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (xk xk_map_zero)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem additiveCharacter_finite_component (b : Bool) (y : FiniteAdeles₄ F) : χb F b ((0 : ArchimedeanCompletionProduct F), y) = finiteAdeleAddChar (if b then y else -y) := by
  have e : ∀ z : FiniteAdeles₄ F, χK F ((0 : ArchimedeanCompletionProduct F), z) = finiteAdeleAddChar z := fun z => by
    rw [χK_ap]; simp [trI]
  cases b
  · simp only [χb, Bool.false_eq_true, ↓reduceIte, AddChar.inv_apply]
    rw [show -((0 : ArchimedeanCompletionProduct F), y) = ((0 : ArchimedeanCompletionProduct F), -y) by simp, e]
  · simp [χb, e]
theorem fix_W {U : Subgroup (GF F m)} {φ : G F m → ℂ} (hφ : Fix U φ) (χ : AddChar (AdeleRingProduct F) ℂ) (k : ℕ) :
    Fix U (PartialWhittakerCoefficient χ k φ) := fun u hu g => by
  simp only [PartialWhittakerCoefficient]
  exact integral_congr_ae (.of_forall fun v => by simp only; rw [← mul_assoc, hφ u hu])
theorem lev_W (l : n < m) (b : Bool) {U : Subgroup (GF F m)} (hU : IsOpen (U : Set (GF F m))) :
    ∃ L : ℕ, 0 < L ∧ ∀ φ : G F m → ℂ, Au φ → Fix U φ → ∀ h, PartialWhittakerCoefficient (χb F b) n φ (em l.le h) ≠ 0 → Lev L (lr h) := by
  have hop : ∀ i : Fin n, {t : FiniteAdeles₄ F | xk l (Pi.single i t : Fin n → FiniteAdeles₄ F) ∈ U} ∈ 𝓝 0 := fun i =>
    ((hU.preimage ((continuous_columnUnipotent₄ l).comp (continuous_single i))).mem_nhds (by
      simp only [mem_preimage, Function.comp, Pi.single_zero, xk_map_zero]; exact one_mem U))
  choose M M0 hM using fun i => RankinSelbergTheory.D.small (K := F) (hop i)
  obtain ⟨N, N0, hN⟩ := RankinSelbergTheory.D.exists_level_annihilator_integers (K := F)
  refine ⟨N * ∏ i, M i, Nat.mul_pos N0 (Finset.prod_pos fun i _ => M0 i), fun φ hφ hf h hne i => ?_⟩
  have hA := pa_of_au hφ
  set z := (lr h i).2
  have key : ∀ v ∈ IntegralFiniteAdeles₃ F, finiteAdeleAddChar (v * ((M i : FiniteAdeles₄ F) * z)) = 1 := fun v hv => by
    have w1 : ∀ v' ∈ IntegralFiniteAdeles₃ F, finiteAdeleAddChar (z * ((M i : FiniteAdeles₄ F) * v')) = 1 := fun v' hv' => by
      let x : Fin n → AdeleRingProduct F := fun j => ((0 : ArchimedeanCompletionProduct F), (Pi.single i ((M i : FiniteAdeles₄ F) * v') : Fin n → FiniteAdeles₄ F) j)
      have e1 := partialWhittakerCoefficient_mul_columnUnipotent (ps_b b) hA l h x
      rw [show (yk l x).1 = (1, xk l (Pi.single i ((M i : FiniteAdeles₄ F) * v'))) from yk_finite_part l _,
        fix_W hf _ n _ (hM i v' hv') _] at e1
      have e2 : lr h ⬝ᵥ x = ((0 : ArchimedeanCompletionProduct F), z * ((M i : FiniteAdeles₄ F) * v')) := by
        rw [dotProduct, Finset.sum_eq_single i (fun j _ hj => by
          simp only [x, Pi.single_eq_of_ne hj]; rw [Prod.mk_zero_zero, mul_zero]) (by simp)]
        exact Prod.ext (mul_zero _) (by simp [x, z])
      have := (mul_eq_right₀ hne).1 e1.symm
      rw [e2, additiveCharacter_finite_component] at this
      split_ifs at this with hb
      · exact Circle.ext this
      · have h2 : finiteAdeleAddChar (-(z * ((M i : FiniteAdeles₄ F) * v'))) = 1 := Circle.ext this
        rw [AddChar.map_neg_eq_inv, inv_eq_one] at h2
        exact h2
    have := w1 v hv
    rwa [show z * ((M i : FiniteAdeles₄ F) * v) = v * ((M i : FiniteAdeles₄ F) * z) by ring] at this
  have := hN _ key
  have e : ((N * ∏ i, M i : ℕ) : FiniteAdeles₄ F) * z = ((∏ j ∈ Finset.univ.erase i, M j : ℕ) : FiniteAdeles₄ F) * ((N : FiniteAdeles₄ F) * ((M i : FiniteAdeles₄ F) * z)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; push_cast; ring
  rw [e]
  exact mul_mem (natCast_mem _ _) this
end RankinSelbergTheory.C2
end
end
