import Gln.Functoriality.SmallRank.RealGroups.GodementSections.FiniteDifferences
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem iwasawaDiagonal_blockEmbed (t : G 𝕜 n) : (∀ a : Fin n, dI (em t) a.castSucc = dI t a) ∧ dI (em t) (Fin.last n) = 1 := by
  obtain ⟨b, k, hk, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ t
  have e : em (b * k) = L.emb 1 b * L.emb 1 k := by rw [GaugeIntegrability₃.em_eq, map_mul]
  have hb' := L.emb_tri (l := 1) hb
  have hk' := (L.emb_K (l := 1) hk).1
  have e2 : (L.emb 1 b).val = LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix (n + 1) b.val := by rw [← GaugeIntegrability₃.em_eq]; rfl
  rw [e]
  refine ⟨fun a => ?_, ?_⟩
  · rw [B.dI_triangular_mul_compact hb' hk', e2, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, B.dI_triangular_mul_compact hb hk]; simp
  · rw [B.dI_triangular_mul_compact hb' hk', e2, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]; simp
theorem gg_zero_em (β : ℝ) (t : G 𝕜 n) : gg β 0 (em t) = gg β 0 t * ‖dt t‖ ^ (dk 𝕜 * (1 / 2 : ℝ)) := by
  have e : ‖dt t‖ = ∏ a, dI t a := by rw [dt, ← minorBound_zero_eq_norm_det]; simp [RowExteriorNorm]
  simp only [gg, pow_zero, inv_one, Finset.prod_const_one, mul_one, Fin.prod_univ_castSucc, (iwasawaDiagonal_blockEmbed t).1, (iwasawaDiagonal_blockEmbed t).2,
    Real.one_rpow, max_self, GaugeIntegrability₃.rho_succ]
  rw [e, ← Real.finset_prod_rpow _ _ fun a _ => (B.iwasawaDiag_pos t a).le, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [mul_add, Real.rpow_add (B.iwasawaDiag_pos t a)]; ring
def HasPolynomialGrowthAwayFromDetZero (ε : ℝ) (f : G 𝕜 m → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ ∃ (C : ℝ) (p : ℕ), 0 ≤ C ∧ ∀ x, ε ≤ ‖dt x‖ → f x ≤ C * (1 + ‖EuclideanFourierIntegrals.mv x‖) ^ p
variable {ε : ℝ} {f g : G 𝕜 m → ℝ}
theorem HasPolynomialGrowthAwayFromDetZero.const {c : ℝ} (h : 0 ≤ c) : HasPolynomialGrowthAwayFromDetZero ε fun _ : G 𝕜 m => c := ⟨fun _ => h, c, 0, h, fun x _ => by simp⟩
theorem HasPolynomialGrowthAwayFromDetZero.mono (hg : HasPolynomialGrowthAwayFromDetZero ε g) (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, ε ≤ ‖dt x‖ → f x ≤ g x) : HasPolynomialGrowthAwayFromDetZero ε f := by
  obtain ⟨-, C, p, C0, hC⟩ := hg
  exact ⟨h0, C, p, C0, fun x hx => (h x hx).trans (hC x hx)⟩
theorem HasPolynomialGrowthAwayFromDetZero.mul (hf : HasPolynomialGrowthAwayFromDetZero ε f) (hg : HasPolynomialGrowthAwayFromDetZero ε g) : HasPolynomialGrowthAwayFromDetZero ε fun x => f x * g x := by
  obtain ⟨f0, C, p, C0, hC⟩ := hf
  obtain ⟨g0, D, q, D0, hD⟩ := hg
  refine ⟨fun x => mul_nonneg (f0 x) (g0 x), C * D, p + q, by positivity, fun x hx => ?_⟩
  exact (mul_le_mul (hC x hx) (hD x hx) (g0 x) (by positivity)).trans (le_of_eq (by ring))
theorem HasPolynomialGrowthAwayFromDetZero.add (hf : HasPolynomialGrowthAwayFromDetZero ε f) (hg : HasPolynomialGrowthAwayFromDetZero ε g) : HasPolynomialGrowthAwayFromDetZero ε fun x => f x + g x := by
  obtain ⟨f0, C, p, C0, hC⟩ := hf
  obtain ⟨g0, D, q, D0, hD⟩ := hg
  refine ⟨fun x => add_nonneg (f0 x) (g0 x), C + D, p + q, by positivity, fun x hx => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖EuclideanFourierIntegrals.mv x‖ := by linarith [norm_nonneg (EuclideanFourierIntegrals.mv x)]
  have a := pow_le_pow_right₀ h1 (Nat.le_add_right p q)
  have b := pow_le_pow_right₀ h1 (Nat.le_add_left q p)
  calc _ ≤ C * (1 + ‖EuclideanFourierIntegrals.mv x‖) ^ p + D * (1 + ‖EuclideanFourierIntegrals.mv x‖) ^ q := add_le_add (hC x hx) (hD x hx)
    _ ≤ C * (1 + ‖EuclideanFourierIntegrals.mv x‖) ^ (p + q) + D * (1 + ‖EuclideanFourierIntegrals.mv x‖) ^ (p + q) := by gcongr
    _ = _ := by ring
theorem HasPolynomialGrowthAwayFromDetZero.prod {ι : Type} (s : Finset ι) {F : ι → G 𝕜 m → ℝ} (h : ∀ i, HasPolynomialGrowthAwayFromDetZero ε (F i)) : HasPolynomialGrowthAwayFromDetZero ε fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.induction_on with
  | empty => simpa using HasPolynomialGrowthAwayFromDetZero.const zero_le_one
  | insert a s ha ih => simpa only [Finset.prod_insert ha] using (h a).mul ih
theorem HasPolynomialGrowthAwayFromDetZero.sum {ι : Type} (s : Finset ι) {F : ι → G 𝕜 m → ℝ} (h : ∀ i, HasPolynomialGrowthAwayFromDetZero ε (F i)) : HasPolynomialGrowthAwayFromDetZero ε fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.induction_on with
  | empty => simpa using HasPolynomialGrowthAwayFromDetZero.const le_rfl
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih
theorem HasPolynomialGrowthAwayFromDetZero.pow (hf : HasPolynomialGrowthAwayFromDetZero ε f) (k : ℕ) : HasPolynomialGrowthAwayFromDetZero ε fun x => f x ^ k := by
  simpa using HasPolynomialGrowthAwayFromDetZero.prod (Finset.range k) (F := fun _ => f) fun _ => hf
theorem HasPolynomialGrowthAwayFromDetZero.rpow (hf : HasPolynomialGrowthAwayFromDetZero ε f) {r : ℝ} (hr : 0 ≤ r) : HasPolynomialGrowthAwayFromDetZero ε fun x => f x ^ r :=
  (((HasPolynomialGrowthAwayFromDetZero.const zero_le_one).add hf).pow ⌈r⌉₊).mono (fun x => Real.rpow_nonneg (hf.1 x) _) fun x _ => by
    have := hf.1 x
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow this (by linarith) hr).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil r))
theorem polynomialGrowth_norm_entry (a b) : HasPolynomialGrowthAwayFromDetZero ε fun x : G 𝕜 m => ‖x.val a b‖ := ⟨fun _ => norm_nonneg _, 1, 1, zero_le_one, fun x _ => by
  have := (norm_le_pi_norm (EuclideanFourierIntegrals.mv x a) b).trans (norm_le_pi_norm (EuclideanFourierIntegrals.mv x) a)
  rw [pow_one, one_mul]; exact this.trans (by linarith)⟩
theorem polynomialGrowth_norm_det {M : G 𝕜 m → Matrix (Fin m) (Fin m) 𝕜} (h : ∀ a b, HasPolynomialGrowthAwayFromDetZero ε fun x => ‖M x a b‖) : HasPolynomialGrowthAwayFromDetZero ε fun x => ‖(M x).det‖ :=
  (HasPolynomialGrowthAwayFromDetZero.sum Finset.univ fun σ : Equiv.Perm (Fin m) => HasPolynomialGrowthAwayFromDetZero.prod Finset.univ fun i => h (σ i) i).mono (fun _ => norm_nonneg _) fun x _ => by
    rw [det_apply']
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul, norm_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
theorem PG_norm_dt_rpow (h : 0 < ε) (r : ℝ) : HasPolynomialGrowthAwayFromDetZero ε fun x : G 𝕜 m => ‖dt x‖ ^ r := by
  rcases le_total 0 r with hr | hr
  · exact (polynomialGrowth_norm_det (M := fun x => x.val) polynomialGrowth_norm_entry).rpow hr
  · exact (HasPolynomialGrowthAwayFromDetZero.const (c := ε ^ r) (by positivity)).mono (fun _ => by positivity) fun x hx => Real.rpow_le_rpow_of_nonpos h hx hr
theorem polynomialGrowth_norm_inv_entry (h : 0 < ε) (a b) : HasPolynomialGrowthAwayFromDetZero ε fun x : G 𝕜 m => ‖(x⁻¹).val a b‖ := by
  have h1 : HasPolynomialGrowthAwayFromDetZero ε fun x : G 𝕜 m => ‖(x.val.updateRow b (Pi.single a 1)).det‖ := polynomialGrowth_norm_det fun i j => by
    by_cases e : i = b
    · simp only [e, updateRow_self]; exact HasPolynomialGrowthAwayFromDetZero.const (norm_nonneg _)
    · simp only [updateRow_ne e]; exact polynomialGrowth_norm_entry i j
  refine ((PG_norm_dt_rpow h (-1)).mul h1).mono (fun _ => norm_nonneg _) fun x _ => le_of_eq ?_
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul, norm_mul, norm_inv,
    Real.rpow_neg_one, dt]
section
open scoped Matrix.Norms.Operator
theorem op_le (X : Matrix (Fin m) (Fin m) 𝕜) : ‖X‖ ≤ ∑ a, ∑ b, ‖X a b‖ := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖X i j‖₊) ≤ ∑ a, ∑ b, ‖X a b‖₊ := Finset.sup_le fun a _ =>
    Finset.single_le_sum (f := fun a => ∑ b, ‖X a b‖₊) (fun _ _ => zero_le) (Finset.mem_univ a)
  exact (NNReal.coe_le_coe.2 this).trans (le_of_eq (by simp))
theorem PG_hL_of_pos (h : 0 < ε) : HasPolynomialGrowthAwayFromDetZero ε (hL : G 𝕜 m → ℝ) :=
  (((HasPolynomialGrowthAwayFromDetZero.const zero_le_one).add (HasPolynomialGrowthAwayFromDetZero.sum Finset.univ fun a => HasPolynomialGrowthAwayFromDetZero.sum Finset.univ fun b => polynomialGrowth_norm_entry a b)).add
    (HasPolynomialGrowthAwayFromDetZero.sum Finset.univ fun a => HasPolynomialGrowthAwayFromDetZero.sum Finset.univ fun b => polynomialGrowth_norm_inv_entry h a b)).mono (fun x => zero_le_one.trans (one_le_hL₂ x)) fun x _ =>
    add_le_add (add_le_add le_rfl (op_le _)) (op_le _)
end
theorem exists_PG_gg_mul_le (h : 0 < ε) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) : ∃ P : G 𝕜 m → ℝ, HasPolynomialGrowthAwayFromDetZero ε P ∧ ∀ g x, gg β N (g * x) ≤ P x * gg β N g := by
  have T : HasPolynomialGrowthAwayFromDetZero ε fun x : G 𝕜 m => Bd x ^ 2 := ((((HasPolynomialGrowthAwayFromDetZero.const (c := 1 + m) (by positivity)).mul (PG_hL_of_pos h)).pow m).pow 2)
  refine ⟨_, ?_, fun g x => SchwartzFiniteDifferences.gauge_le_of_iwasawaDiagonal_comparable N (one_le_pow₀ (Bd_ge x)) hβ (SchwartzFiniteDifferences.dI_mul_le_Bd_sq_mul g x) (SchwartzFiniteDifferences.dI_le_Bd_sq_mul_dI_mul g x)⟩
  exact (HasPolynomialGrowthAwayFromDetZero.prod _ fun a => (T.rpow (abs_nonneg _)).mul (T.rpow (by positivity))).mul (HasPolynomialGrowthAwayFromDetZero.prod _ fun p => (T.pow 2).pow N)
theorem base_int (hw : IwasawaMeasureFormula) : ∃ D : ℕ, Integrable (fun x : G 𝕜 m => ph0 D (EuclideanFourierIntegrals.mv x) * ‖dt x‖ ^ (dk 𝕜 * m)) (μG 𝕜 m) := by
  obtain ⟨-, -, ⟨c, -, c1, h⟩, -⟩ := hw 𝕜 m
  refine ⟨Module.finrank ℝ (SquareArraySpace 𝕜 m) + 1, ?_, ?_⟩
  · exact (((continuous_decayWeight _).comp EuclideanFourierIntegrals.mv_c).mul (EuclideanFourierIntegrals.continuous_glDet.norm.pow _)).aestronglyMeasurable
  · have : (volume : Measure (Fin m → 𝕜)).IsAddHaarMeasure := inferInstance
    have : (volume : Measure (SquareArraySpace 𝕜 m)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    have i : Integrable (ph0 (Module.finrank ℝ (SquareArraySpace 𝕜 m) + 1) : SquareArraySpace 𝕜 m → ℝ) := by
      refine (integrable_one_add_norm (μ := volume) (r := (Module.finrank ℝ (SquareArraySpace 𝕜 m) + 1 : ℕ)) (by push_cast; linarith)).congr
        (.of_forall fun x => ?_)
      simp only [ph0]; rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    have h2 := h (fun x => ENNReal.ofReal (ph0 (Module.finrank ℝ (SquareArraySpace 𝕜 m) + 1) x)) (continuous_decayWeight _).measurable.ennreal_ofReal
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => by have := decayWeight_pos (Module.finrank ℝ (SquareArraySpace 𝕜 m) + 1) (EuclideanFourierIntegrals.mv x); positivity)]
    simp only [ENNReal.ofReal_mul (decayWeight_pos _ _).le]
    refine lt_of_eq_of_lt h2 (ENNReal.mul_lt_top c1.lt_top ?_)
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun x => (decayWeight_pos _ x).le)).1 i.2
theorem cut_int (hw : IwasawaMeasureFormula) (h : 0 < ε) {φ : SquareArraySpace 𝕜 m → ℂ} (hφ : IsContinuousRapidlyDecreasing φ) (hf : HasPolynomialGrowthAwayFromDetZero ε f) : ∃ H : G 𝕜 m → ℝ, Integrable H (μG 𝕜 m) ∧
    (∀ x, 0 ≤ H x) ∧ ∀ x, ε ≤ ‖dt x‖ → ‖φ (EuclideanFourierIntegrals.mv x)‖ * f x ≤ H x := by
  obtain ⟨D, hD⟩ := base_int (𝕜 := 𝕜) (m := m) hw
  obtain ⟨-, C, p, C0, hC⟩ := hf.mul (PG_norm_dt_rpow h (-(dk 𝕜 * m : ℕ)))
  obtain ⟨B, B0, hB⟩ := hφ.2 (D + p)
  refine ⟨_, hD.const_mul (B * C), fun x => by have := decayWeight_pos D (EuclideanFourierIntegrals.mv x); positivity, fun x hx => ?_⟩
  have d : 0 < ‖dt x‖ := h.trans_le hx
  have h1 := hC x hx
  beta_reduce at h1
  rw [Real.rpow_neg d.le, Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
  have := decayWeight_pos (D + p) (EuclideanFourierIntegrals.mv x)
  calc _ ≤ (B * ph0 (D + p) (EuclideanFourierIntegrals.mv x)) * (C * (1 + ‖EuclideanFourierIntegrals.mv x‖) ^ p * ‖dt x‖ ^ (dk 𝕜 * m)) :=
        mul_le_mul (hB _) h1 (hf.1 x) (by positivity)
    _ = _ := by unfold ph0; rw [pow_add]; field_simp
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
def IsGaugeBoundedWeight (β σ : ℝ) (w : G 𝕜 n → ℂ) : Prop := Measurable w ∧ ∀ N, ∃ A : ℝ, 0 ≤ A ∧ ∀ t, ‖w t‖ ≤ A * (gg β N t * ‖dt t‖ ^ (dk 𝕜 * (σ - 1 / 2)))
theorem wt_of {b α β} {w : G 𝕜 n → ℂ} (h : WhittakerWithSharpGauge b α w) (hβ : α < β) (s : ℂ) : IsGaugeBoundedWeight β s.re fun t => w t * ab (dt t) (s - 1 / 2) := by
  refine ⟨h.cont.measurable.mul ((EuclideanFourierIntegrals.measurable_absPow _).comp EuclideanFourierIntegrals.continuous_glDet.measurable), fun N => ?_⟩
  obtain ⟨A, A0, hA⟩ := whittaker_norm_le_gauge h hβ N
  refine ⟨A, A0, fun t => ?_⟩
  rw [norm_mul, EuclideanFourierIntegrals.ab_nrm (EuclideanFourierIntegrals.glDet_ne_zero t), ← mul_assoc, show (s - 1 / 2).re = s.re - 1 / 2 by simp]
  gcongr; exact hA t
theorem dom_int (hI : GaugeIntegrability₂) {β β' σ : ℝ} (h0 : 0 ≤ β) (h0' : 0 ≤ β') (h : β + β' < σ) : ∃ N, Integrable (fun t : G 𝕜 n =>
    (gg β' N t * ‖dt t‖ ^ (dk 𝕜 * (σ - 1 / 2))) * (((1 + ‖lr t‖) ^ N)⁻¹ * gg β 0 (em t))) (νS 𝕜 n) := by
  obtain ⟨N, -, i⟩ := (hI 𝕜 n β' β σ h0' h0).1 (by linarith)
  refine ⟨N, i.congr (.of_forall fun t => ?_)⟩
  have p : 0 < ‖dt t‖ := norm_pos_iff.2 (EuclideanFourierIntegrals.glDet_ne_zero t)
  have : ‖dt t‖ ^ (dk 𝕜 * σ) = ‖dt t‖ ^ (dk 𝕜 * (σ - 1 / 2)) * ‖dt t‖ ^ (dk 𝕜 * (1 / 2 : ℝ)) := by
    rw [← Real.rpow_add p]; congr 1; ring
  simp only [gg_zero_em, this]; ring
def ct (k : ℕ) (lam : 𝕜 → ℂ) : 𝕜 → ℂ := {d : 𝕜 | 1 / ((k : ℝ) + 1) ≤ ‖d‖}.indicator lam
theorem Lm_ct_of_Lm {σ} {lam : 𝕜 → ℂ} (h : IsMultiplierOfExponent m σ lam) (k : ℕ) : IsMultiplierOfExponent m σ (ct k lam) :=
  ⟨h.1.indicator (measurableSet_le measurable_const measurable_norm), fun d hd => (norm_indicator_le_norm_self _ _).trans (h.2 d hd)⟩
theorem cutoff_eventually_eq (lam : 𝕜 → ℂ) {d : 𝕜} (hd : d ≠ 0) : ∀ᶠ k in atTop, ct k lam d = lam d := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds (norm_pos_iff.2 hd))] with k hk
  exact indicator_of_mem (by exact hk) _
theorem Wp_lim (hI : GaugeIntegrability₂) {b α σ} {W : G 𝕜 m → ℂ} (h0 : 0 ≤ α) (h : WhittakerWithSharpGauge b α W) (hσ : α < σ) {lam} (hl : IsMultiplierOfExponent m σ lam)
    {f : SquareArraySpace 𝕜 m → ℂ} (hf : IsContinuousRapidlyDecreasing f) (g : G 𝕜 m) : Tendsto (fun k => TwistedMatrixConvolution f W (ct k lam) g) atTop (𝓝 (TwistedMatrixConvolution f W lam g)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun k => (measurable_twistedConvolution_integrand h.cont (Lm_ct_of_Lm hl k).1 hf.1 g).aestronglyMeasurable)
    (Wp_int hI h0 h hσ hl hf g).norm (fun k => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · simp only [norm_mul]; gcongr; exact norm_indicator_le_norm_self _ _
  · exact tendsto_const_nhds.congr' ((cutoff_eventually_eq lam (EuclideanFourierIntegrals.glDet_ne_zero x)).mono fun k hk => by simp only [hk])
theorem ms2 {W : G 𝕜 m → ℂ} {lam : 𝕜 → ℂ} {f : SquareArraySpace 𝕜 m → ℂ} (hW : Continuous W) (hl : Measurable lam) (hf : Continuous f)
    {τ : G 𝕜 n → G 𝕜 m} (hτ : Continuous τ) :
    Measurable fun p : G 𝕜 n × G 𝕜 m => f (EuclideanFourierIntegrals.mv p.2) * W (τ p.1 * p.2) * lam (dt p.2) :=
  (((hf.comp EuclideanFourierIntegrals.mv_c).comp continuous_snd).measurable.mul
    (hW.comp ((hτ.comp continuous_fst).mul continuous_snd)).measurable).mul (hl.comp (EuclideanFourierIntegrals.continuous_glDet.comp continuous_snd).measurable)
instance : SFinite (μG 𝕜 m) := by unfold μG; infer_instance
theorem Wp_m {W : G 𝕜 m → ℂ} {lam : 𝕜 → ℂ} {f : SquareArraySpace 𝕜 m → ℂ} (hW : Continuous W) (hl : Measurable lam) (hf : Continuous f)
    {τ : G 𝕜 n → G 𝕜 m} (hτ : Continuous τ) : Measurable fun t => TwistedMatrixConvolution f W lam (τ t) :=
  (ms2 hW hl hf hτ).stronglyMeasurable.integral_prod_right'.measurable
theorem out_lim (hI : GaugeIntegrability₂) {b α β β' σ σ'} {W : G 𝕜 (n + 1) → ℂ} (h0 : 0 ≤ α) (h : WhittakerWithSharpGauge b α W) (hβ : α < β) (hσ : β < σ)
    (h0' : 0 ≤ β') (hs : β + β' < σ') {lam} (hl : IsMultiplierOfExponent (n + 1) σ lam) {f} (hf : IsContinuousRapidlyDecreasing f) {w : G 𝕜 n → ℂ} (hw : IsGaugeBoundedWeight β' σ' w)
    {τ : G 𝕜 n → G 𝕜 (n + 1)} (hτ : Continuous τ) (hb : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ lam, IsMultiplierOfExponent (n + 1) σ lam → ∀ t : G 𝕜 n,
      ‖TwistedMatrixConvolution f W lam (τ t)‖ ≤ C * ((1 + ‖lr t‖) ^ N)⁻¹ * gg β 0 (em t)) :
    Tendsto (fun k => ∫ t, TwistedMatrixConvolution f W (ct k lam) (τ t) * w t ∂νS 𝕜 n) atTop (𝓝 (∫ t, TwistedMatrixConvolution f W lam (τ t) * w t ∂νS 𝕜 n)) := by
  obtain ⟨N, i⟩ := dom_int (𝕜 := 𝕜) (n := n) hI (β := β) (by linarith) h0' hs
  obtain ⟨C, C0, hC⟩ := hb N
  obtain ⟨A, A0, hA⟩ := hw.2 N
  refine tendsto_integral_of_dominated_convergence _
    (fun k => ((Wp_m h.cont (Lm_ct_of_Lm hl k).1 hf.1 hτ).mul hw.1).aestronglyMeasurable) (i.const_mul (C * A))
    (fun k => .of_forall fun t => ?_) (.of_forall fun t => (Wp_lim hI h0 h (hβ.trans hσ) hl hf _).mul_const _)
  rw [norm_mul]
  have := EuclideanFourierIntegrals.gauge_nonneg_gl β 0 (em t)
  exact (mul_le_mul (hC _ (Lm_ct_of_Lm hl k) t) (hA t) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
theorem fubini_convolution_integral (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) {b α β β' σ σ'} {W : G 𝕜 (n + 1) → ℂ} (h0 : 0 ≤ α) (h : WhittakerWithSharpGauge b α W) (hβ : α < β)
    (h0' : 0 ≤ β') (hs : β + β' < σ') {lam} (hl : IsMultiplierOfExponent (n + 1) σ lam) {f} (hf : IsContinuousRapidlyDecreasing f) {w : G 𝕜 n → ℂ} (hv : IsGaugeBoundedWeight β' σ' w)
    {τ : G 𝕜 n → G 𝕜 (n + 1)} (hτ : Continuous τ) (hg : ∀ N t, gg β N (τ t) = gg β N (em t)) (k : ℕ) :
    ∫ t, TwistedMatrixConvolution f W (ct k lam) (τ t) * w t ∂νS 𝕜 n =
      ∫ x, f (EuclideanFourierIntegrals.mv x) * ct k lam (dt x) * ∫ t, W (τ t * x) * w t ∂νS 𝕜 n ∂μG 𝕜 (n + 1) := by
  have := (hw 𝕜 n).1
  obtain ⟨N, i, -⟩ := (hI 𝕜 n β β' σ' (by linarith) h0').1 hs
  obtain ⟨A, A0, hA⟩ := hv.2 0
  obtain ⟨B, B0, hB⟩ := whittaker_norm_le_gauge h hβ N
  have e0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨P, hP, hP'⟩ := exists_PG_gg_mul_le (𝕜 := 𝕜) (m := n + 1) e0 (β := β) (by linarith) N
  obtain ⟨H, iH, H0, hH⟩ := cut_int hw e0 hf (hP.mul (PG_norm_dt_rpow e0 (dk 𝕜 * (σ + (((n + 1 : ℕ) : ℝ) - 1) / 2))))
  have I : Integrable (fun p : G 𝕜 n × G 𝕜 (n + 1) => f (EuclideanFourierIntegrals.mv p.2) * W (τ p.1 * p.2) * ct k lam (dt p.2) * w p.1)
      ((νS 𝕜 n).prod (μG 𝕜 (n + 1))) := by
    refine ((i.const_mul (B * A)).mul_prod iH).mono'
      ((ms2 h.cont (Lm_ct_of_Lm hl k).1 hf.1 hτ).mul (hv.1.comp measurable_fst)).aestronglyMeasurable (.of_forall fun p => ?_)
    have g1 := EuclideanFourierIntegrals.gauge_nonneg_gl β N (em p.1)
    have g2 := EuclideanFourierIntegrals.gauge_nonneg_gl β' 0 p.1
    have := H0 p.2
    have := hP.1 p.2
    by_cases hx : 1 / ((k : ℝ) + 1) ≤ ‖dt p.2‖
    · have a1 : ‖W (τ p.1 * p.2)‖ ≤ B * (P p.2 * gg β N (em p.1)) := (hB _).trans (by rw [← hg]; gcongr; exact hP' _ _)
      have a2 := (Lm_ct_of_Lm hl k).2 _ (EuclideanFourierIntegrals.glDet_ne_zero p.2)
      have a3 := hH p.2 hx
      simp only [norm_mul]
      calc _ ≤ ‖f (EuclideanFourierIntegrals.mv p.2)‖ * (B * (P p.2 * gg β N (em p.1))) * ‖dt p.2‖ ^ (dk 𝕜 * (σ + (((n + 1 : ℕ) : ℝ) - 1) / 2)) *
            (A * (gg β' 0 p.1 * ‖dt p.1‖ ^ (dk 𝕜 * (σ' - 1 / 2)))) := by gcongr; exact hA _
        _ = (B * A * (gg β N (em p.1) * gg β' 0 p.1 * ‖dt p.1‖ ^ (dk 𝕜 * (σ' - 1 / 2)))) *
            (‖f (EuclideanFourierIntegrals.mv p.2)‖ * (P p.2 * ‖dt p.2‖ ^ (dk 𝕜 * (σ + (((n + 1 : ℕ) : ℝ) - 1) / 2)))) := by ring
        _ ≤ _ := by gcongr
    · rw [ct, indicator_of_notMem (by exact hx), mul_zero, zero_mul, norm_zero]; positivity
  simp only [TwistedMatrixConvolution, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap (f := fun t x => f (EuclideanFourierIntegrals.mv x) * W (τ t * x) * ct k lam (dt x) * w t) I]
  congr 1; funext x; congr 1; funext t; ring
theorem functionalEquation_twistedMatrixConvolution (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) {b b' α α' σ} {s c : ℂ} {W : G 𝕜 (n + 1) → ℂ} {w : G 𝕜 n → ℂ} (h0 : 0 ≤ α) (h0' : 0 ≤ α')
    (h : WhittakerWithSharpGauge b α W) (h' : WhittakerWithSharpGauge b' α' w) (hs : α + α' < s.re) (hs' : s.re < 1 - α - α') (hσ : α < σ) {lam} (hl : IsMultiplierOfExponent (n + 1) σ lam)
    (Ψ : SchwartzMatrixSpace 𝕜 (n + 1) (n + 1)) (hA : AdjacentRankFunctionalEquation s c W w) :
    AdjacentRankRankinSelbergIntegral (1 - s) (contragredientWhittaker (TwistedMatrixConvolution Ψ W lam)) (contragredientWhittaker w) = c * AdjacentRankRankinSelbergIntegral s (TwistedMatrixConvolution Ψ W lam) w := by
  obtain ⟨ε, e0, e1, e2, e3⟩ : ∃ ε > (0 : ℝ), (α + ε) + (α' + ε) < s.re ∧ (α + ε) + (α' + ε) < (1 - s).re ∧ α + ε < σ := by
    refine ⟨min (min ((s.re - α - α') / 3) ((1 - s.re - α - α') / 3)) ((σ - α) / 2), by
      refine lt_min (lt_min ?_ ?_) ?_ <;> linarith, ?_⟩
    have a1 := min_le_left (min ((s.re - α - α') / 3) ((1 - s.re - α - α') / 3)) ((σ - α) / 2)
    have a2 := min_le_right (min ((s.re - α - α') / 3) ((1 - s.re - α - α') / 3)) ((σ - α) / 2)
    have a3 := min_le_left ((s.re - α - α') / 3) ((1 - s.re - α - α') / 3)
    have a4 := min_le_right ((s.re - α - α') / 3) ((1 - s.re - α - α') / 3)
    simp only [Complex.sub_re, Complex.one_re]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have w1 := wt_of h' (β := α' + ε) (by linarith) s
  have w2 := wt_of (SchwartzFiniteDifferences.whittaker_contragredient h') (β := α' + ε) (by linarith) (1 - s)
  have c2 : Continuous fun t : G 𝕜 n => Jn (n + 1) 𝕜 * tr (em t) := continuous_const.mul (SchwartzFiniteDifferences.tr_cont.comp GaugeIntegrability₃.em_cont)
  have hb := Wp_em hI h0 h (β := α + ε) (by linarith) e3 Ψ
  have l1 := out_lim hI h0 h (β := α + ε) (by linarith) e3 (by linarith) e1 hl (isContinuousRapidlyDecreasing_schwartz Ψ) w1 GaugeIntegrability₃.em_cont fun N => by
    obtain ⟨C, C0, hC⟩ := hb N
    exact ⟨C, C0, fun lam hl t => (hC lam hl t).1⟩
  have l2 := out_lim hI h0 h (β := α + ε) (by linarith) e3 (by linarith) e2 hl (isContinuousRapidlyDecreasing_schwartz Ψ) w2 c2 fun N => by
    obtain ⟨C, C0, hC⟩ := hb N
    exact ⟨C, C0, fun lam hl t => (hC lam hl t).2⟩
  have := tendsto_nhds_unique (l2.congr fun k => ?_) (l1.const_mul c)
  · simpa only [AdjacentRankRankinSelbergIntegral, contragredientWhittaker, mul_assoc] using this
  rw [fubini_convolution_integral hw hI h0 h (by linarith) (by linarith) e1 hl (isContinuousRapidlyDecreasing_schwartz Ψ) w1 GaugeIntegrability₃.em_cont fun _ _ => rfl,
    fubini_convolution_integral hw hI h0 h (by linarith) (by linarith) e2 hl (isContinuousRapidlyDecreasing_schwartz Ψ) w2 c2 fun _ _ => SchwartzFiniteDifferences.gg_Jn_mul_tr _ _ _, ← integral_const_mul]
  congr 1; funext x
  have := hA x
  simp only [AdjacentRankRankinSelbergIntegral, contragredientWhittaker, SymplecticTransfer.rt, mul_assoc] at this ⊢
  rw [this]; ring
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
def PP (h : G 𝕜 n) (y : Fin n → 𝕜) : G 𝕜 (n + 1) := xu y * em h
theorem em_mul (x y : G 𝕜 n) : em (x * y) = em x * em y := map_mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ) x y
theorem em_one : em (1 : G 𝕜 n) = 1 := map_one (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ)
theorem PP_inv_mul_uN (t : G 𝕜 n) (Y : NP n → 𝕜) (y) : PP (t⁻¹ * uN Y) y = em t⁻¹ * uN (cat Y (t.val *ᵥ y)) := by
  rw [GaugeTorusIntegral.unipotentOfCoordinates_eq, GaugeTorusIntegral.unipotentOfCoordinates_eq, ← uG_cat_zero_mul_uG_cat_zero, ← xu_eq_uG_cat, ← embed_unitriangularOf n.le_succ, ← mul_assoc, blockEmbed_mul_columnUnipotent, mulVec_mulVec, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_mulVec, PP, em_mul, mul_assoc]; rfl
theorem cat_c : Continuous fun p : (NP n → 𝕜) × (Fin n → 𝕜) => cat p.1 p.2 := continuous_pi fun q => by
  unfold cat; split_ifs <;> fun_prop
theorem continuous_xu : Continuous (xu : (Fin n → 𝕜) → G 𝕜 (n + 1)) := by
  rw [show (xu : (Fin n → 𝕜) → G 𝕜 (n + 1)) = fun z => uG (cat 0 z) from funext xu_eq_uG_cat]
  exact continuous_unitriangularOf.comp (cat_c.comp (continuous_const.prodMk continuous_id))
theorem continuous_PP {X : Type} [TopologicalSpace X] {h : X → G 𝕜 n} {y : X → Fin n → 𝕜} (hh : Continuous h) (hy : Continuous y) :
    Continuous fun x => PP (h x) (y x) := (continuous_xu.comp hy).mul (GaugeIntegrability₃.em_cont.comp hh)
def appendColumnLinearEquiv : ((NP n → 𝕜) × (Fin n → 𝕜)) ≃ₗ[ℝ] (NP (n + 1) → 𝕜) where
  toFun p := cat p.1 p.2
  invFun y := (ct1 y, ct2 y)
  map_add' p q := cat_add _ _ _ _
  map_smul' c p := cat_smul _ _ _
  left_inv p := Prod.ext (topBlock_appendColumn _ _) (lastColumn_appendColumn _ _)
  right_inv y := appendColumn_topBlock_lastColumn y
theorem lint_cat : ∃ d : ℝ≥0, ∀ f : (NP (n + 1) → 𝕜) → ℝ≥0∞, Measurable f →
    ∫⁻ Y : NP n → 𝕜, ∫⁻ z : Fin n → 𝕜, f (cat Y z) = d * ∫⁻ Y, f Y := by
  have : ((volume : Measure (NP n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨d, -, hd⟩ := GaugeTorusIntegral.haar_map ((volume : Measure (NP n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))) volume appendColumnLinearEquiv
  refine ⟨d, fun f hf => ?_⟩
  have := lintegral_map (μ := (volume : Measure (NP n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))) hf (cat_c (𝕜 := 𝕜) (n := n)).measurable
  rw [show (fun p : (NP n → 𝕜) × (Fin n → 𝕜) => cat p.1 p.2) = appendColumnLinearEquiv from rfl, hd, lintegral_smul_measure] at this
  rw [← lintegral_prod (fun p : (NP n → 𝕜) × (Fin n → 𝕜) => f (cat p.1 p.2)) (hf.comp cat_c.measurable).aemeasurable]
  exact this.symm
def jc (t : G 𝕜 n) : ℝ≥0 := (‖dt t‖₊ ^ dk 𝕜)⁻¹
theorem lint_mv (t : G 𝕜 n) {f : (Fin n → 𝕜) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, f (t.val *ᵥ y) = jc t * ∫⁻ y, f y := by
  have mm : Measurable fun y : Fin n → 𝕜 => t.val *ᵥ y := (continuous_const.matrix_mulVec continuous_id).measurable
  have e : (volume : Measure (Fin n → 𝕜)).map (fun y => t.val *ᵥ y) = jc t • volume := by
    ext s hs
    rw [Measure.map_apply mm hs]
    have := LocalHarmonicAnalysis.Lr.A.pre_lin (volume : Measure (Fin n → 𝕜)) (Matrix.toLin' t.val) (by rw [LinearMap.det_toLin']; exact EuclideanFourierIntegrals.glDet_ne_zero t) s
    rw [LinearMap.det_toLin'] at this
    exact this
  rw [← lintegral_map hf mm, e, lintegral_smul_measure]; rfl
theorem lintegral_mirabolic_decomposition (hw : IwasawaMeasureFormula) : ∃ c : ℝ≥0, ∀ (t : G 𝕜 n) (H : G 𝕜 (n + 1) → ℝ≥0∞), Measurable H →
    ∫⁻ Y : NP n → 𝕜, ∫⁻ g, ∫⁻ y : Fin n → 𝕜, H (PP (t⁻¹ * uN Y) y * g) ∂volume ∂νS 𝕜 (n + 1) =
      (c * jc t : ℝ≥0) * ∫⁻ x, H x ∂μG 𝕜 (n + 1) := by
  obtain ⟨sf, ⟨c, c0, c1, h⟩, -⟩ := hw 𝕜 (n + 1)
  obtain ⟨d, hd⟩ := lint_cat (𝕜 := 𝕜) (n := n)
  lift c to ℝ≥0 using c1
  have c0' : c ≠ 0 := by simpa using c0
  refine ⟨d * c⁻¹, fun t H hH => ?_⟩
  have hl := SchwartzFiniteDifferences.μG_left (𝕜 := 𝕜) (n := n + 1)
  have m0 : Continuous fun p : ((NP n → 𝕜) × G 𝕜 (n + 1)) × (Fin n → 𝕜) => em t⁻¹ * (uN (cat p.1.1 p.2) * p.1.2) :=
    continuous_const.mul ((GaugeTorusIntegral.continuous_unipotentOfCoordinates₂.comp (cat_c.comp (continuous_fst.fst.prodMk continuous_snd))).mul continuous_fst.snd)
  have e1 : ∀ (Y : NP n → 𝕜) (g : G 𝕜 (n + 1)), ∫⁻ y : Fin n → 𝕜, H (PP (t⁻¹ * uN Y) y * g) =
      jc t * ∫⁻ z : Fin n → 𝕜, H (em t⁻¹ * (uN (cat Y z) * g)) := fun Y g => by
    simp only [PP_inv_mul_uN, mul_assoc]
    exact lint_mv t (f := fun z => H (em t⁻¹ * (uN (cat Y z) * g)))
      (hH.comp (m0.comp ((continuous_const (y := (Y, g))).prodMk continuous_id)).measurable)
  simp only [e1, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [lintegral_lintegral_swap (hH.comp m0.measurable).lintegral_prod_right'.aemeasurable]
  have e2 : ∀ g : G 𝕜 (n + 1), ∫⁻ Y : NP n → 𝕜, ∫⁻ z : Fin n → 𝕜, H (em t⁻¹ * (uN (cat Y z) * g)) =
      d * ∫⁻ Y, H (em t⁻¹ * (uN Y * g)) := fun g => hd (fun Y => H (em t⁻¹ * (uN Y * g)))
    (hH.comp (continuous_const.mul (GaugeTorusIntegral.continuous_unipotentOfCoordinates₂.mul continuous_const)).measurable)
  simp only [e2, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [← lintegral_mul_left_eq_self H (em t⁻¹), h (fun x => H (em t⁻¹ * x)) (hH.comp (measurable_const_mul _)), ← mul_assoc, ← mul_assoc]
  congr 1
  norm_cast
  field_simp
theorem MI' (hw : IwasawaMeasureFormula) : ∃ c : ℝ≥0, ∀ (t : G 𝕜 n) (H : G 𝕜 (n + 1) → ℂ), Integrable H (μG 𝕜 (n + 1)) →
    ∫ Y : NP n → 𝕜, ∫ g, ∫ y : Fin n → 𝕜, H (PP (t⁻¹ * uN Y) y * g) ∂volume ∂νS 𝕜 (n + 1) =
      (c * jc t : ℝ≥0) * ∫ x, H x ∂μG 𝕜 (n + 1) := by
  obtain ⟨c, hc⟩ := lintegral_mirabolic_decomposition (𝕜 := 𝕜) (n := n) hw
  have sf := (hw 𝕜 (n + 1)).1
  refine ⟨c, fun t H hH => ?_⟩
  set T : (NP n → 𝕜) × G 𝕜 (n + 1) × (Fin n → 𝕜) → G 𝕜 (n + 1) := fun p => PP (t⁻¹ * uN p.1) p.2.2 * p.2.1 with hT
  have mm : Measurable T := ((continuous_PP (continuous_const.mul (GaugeTorusIntegral.continuous_unipotentOfCoordinates₂.comp continuous_fst)) continuous_snd.snd).mul
    continuous_snd.fst).measurable
  have e : (volume.prod ((νS 𝕜 (n + 1)).prod volume)).map T = (c * jc t) • μG 𝕜 (n + 1) := by
    ext s hs
    have ms : Measurable fun p => s.indicator (1 : G 𝕜 (n + 1) → ℝ≥0∞) (T p) := (measurable_one.indicator hs).comp mm
    rw [Measure.smul_apply, ← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) mm,
      lintegral_prod _ ms.aemeasurable, ENNReal.smul_def, smul_eq_mul, ← hc t _ (measurable_one.indicator hs)]
    exact lintegral_congr fun Y => lintegral_prod _ (ms.comp measurable_prodMk_left).aemeasurable
  have i0 : Integrable H ((volume.prod ((νS 𝕜 (n + 1)).prod volume)).map T) := by rw [e]; exact hH.smul_measure_nnreal
  have i := (integrable_map_measure i0.1 mm.aemeasurable).1 i0
  have e2 := integral_map mm.aemeasurable i0.1
  rw [e, integral_smul_nnreal_measure, integral_prod (fun p => H (T p)) i] at e2
  rw [show ((c * jc t : ℝ≥0) : ℂ) * ∫ x, H x ∂μG 𝕜 (n + 1) = (c * jc t) • ∫ x, H x ∂μG 𝕜 (n + 1) by
    rw [NNReal.smul_def, Complex.real_smul], e2]
  refine integral_congr_ae (i.prod_right_ae.mono fun Y hY => ?_)
  exact (integral_prod (fun q => H (T (Y, q))) hY).symm
theorem PP_castSucc_castSucc (h : G 𝕜 n) (y) (a b : Fin n) : (PP h y).val a.castSucc b.castSucc = h.val a b := by
  simp [PP, xu_eq_uG_cat, GodementSections.em, mul_apply, Fin.sum_univ_castSucc, e11, e12, blockEmbedding_castSucc_castSucc, blockEmbedding_last_castSucc, uG0, one_apply]
theorem PP_castSucc_last (h : G 𝕜 n) (y) (a : Fin n) : (PP h y).val a.castSucc (Fin.last n) = y a := by
  simp [PP, xu_eq_uG_cat, GodementSections.em, mul_apply, Fin.sum_univ_castSucc, e11, e12, blockEmbedding_castSucc_last, blockEmbedding_last_last, uG0, one_apply]
theorem mirabolic_mul_top_rows (h : G 𝕜 n) (y) (g : G 𝕜 (n + 1)) : (fun r : Fin n => EuclideanFourierIntegrals.mv (PP h y * g) r.castSucc) = hy h y g := by
  funext r c
  simp [EuclideanFourierIntegrals.mv, hy, mul_apply, Fin.sum_univ_castSucc, PP_castSucc_castSucc, PP_castSucc_last]
theorem mv_PP_mul_last (h : G 𝕜 n) (y) (g : G 𝕜 (n + 1)) : EuclideanFourierIntegrals.mv (PP h y * g) (Fin.last n) = lr g := by
  funext c
  rw [GaugeIntegrability₃.lr_ap g (Fin.last n) rfl]
  simp [EuclideanFourierIntegrals.mv, PP, xu_eq_uG_cat, GodementSections.em, mul_apply, Fin.sum_univ_castSucc, e21, e22, blockEmbedding_last_castSucc, blockEmbedding_last_last]
theorem dt_PP_mul (h : G 𝕜 n) (y) (g : G 𝕜 (n + 1)) : dt (PP h y * g) = dt h * dt g := by
  rw [PP, EuclideanFourierIntegrals.determinant_map_mul, EuclideanFourierIntegrals.determinant_map_mul, dt_xu_eq_one, one_mul]; congr 1; exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_det _ _
theorem mirabolic_add (h : G 𝕜 n) (y q) : PP h (y + q) = xu q * PP h y := by
  rw [PP, PP, add_comm y q, ← mul_assoc]; congr 1; exact LocalHarmonicAnalysis.MirabolicRankinSelberg.columnUnipotent_add _ _ _
theorem blockEmbed_inv_mul_mirabolic (h : G 𝕜 n) (y) (g : G 𝕜 (n + 1)) : em h⁻¹ * (PP h y * g) = xu ((h⁻¹).val *ᵥ y) * g := by
  rw [PP, ← mul_assoc, ← mul_assoc, blockEmbed_mul_columnUnipotent, mul_assoc (xu _), ← em_mul, inv_mul_cancel, em_one, mul_one]
theorem y_int : ∃ D : ℕ, ∀ M, ∀ (h : G 𝕜 n) (g : G 𝕜 (n + 1)), Integrable fun y => ph0 (M + D) (EuclideanFourierIntegrals.mv (PP h y * g)) := by
  refine ⟨Module.finrank ℝ (Fin n → 𝕜) + 1, fun M h g => ?_⟩
  set D := M + (Module.finrank ℝ (Fin n → 𝕜) + 1) with hD
  have i : Integrable (ph0 D : (Fin n → 𝕜) → ℝ) := by
    refine (integrable_one_add_norm (μ := volume) (r := (D : ℕ)) (by
      rw [hD]; push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])).congr (.of_forall fun x => ?_)
    simp only [ph0]; rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  set C : ℝ := ∑ c, ‖(g⁻¹).val c (Fin.last n)‖
  have C0 : 0 ≤ C := by positivity
  refine (i.const_mul ((1 + C) ^ D)).mono' ((continuous_decayWeight D).comp (EuclideanFourierIntegrals.mv_c.comp
    ((continuous_PP continuous_const continuous_id).mul continuous_const))).aestronglyMeasurable (.of_forall fun y => ?_)
  set X := EuclideanFourierIntegrals.mv (PP h y * g)
  have n1 : ‖y‖ ≤ C * ‖X‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => by
    rw [← PP_castSucc_last h y a, ← mul_inv_cancel_right (PP h y) g, Units.val_mul, mul_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul, mul_comm]; gcongr
    exact (norm_le_pi_norm (X a.castSucc) c).trans (norm_le_pi_norm X _)
  have n2 : 1 + ‖y‖ ≤ (1 + C) * (1 + ‖X‖) := by nlinarith [norm_nonneg X]
  rw [Real.norm_of_nonneg (decayWeight_pos _ _).le, ph0, ph0, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← mul_pow]
  gcongr
def InnerFourierTransform (b : Bool) (h : G 𝕜 n) (g : G 𝕜 (n + 1)) (f : SquareArraySpace 𝕜 (n + 1) → ℂ) : ℂ := ∫ y, f (EuclideanFourierIntegrals.mv (PP h y * g)) * ps b (lr h⁻¹ ⬝ᵥ y)
theorem exists_enorm_La_le_lintegral (b : Bool) (Ψ : SchwartzMatrixSpace 𝕜 (n + 1) (n + 1)) (N M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h g, ‖InnerFourierTransform b h g Ψ‖ₑ ≤
    ENNReal.ofReal (C * ((1 + ‖lr h⁻¹‖) ^ N)⁻¹) * ∫⁻ y, ENNReal.ofReal (ph0 M (EuclideanFourierIntegrals.mv (PP h y * g))) := by
  obtain ⟨D, hD⟩ := y_int (𝕜 := 𝕜) (n := n)
  obtain ⟨C, C0, hC⟩ := fn_bd Ψ N (M + D) (r0 𝕜) r0_pos
  refine ⟨C, C0, fun h g => ?_⟩
  have pb : ∀ (f : SquareArraySpace 𝕜 (n + 1) → ℂ) (B : ℝ), (∀ x, ‖f x‖ ≤ B * ph0 (M + D) x) → ∀ y,
      ‖f (EuclideanFourierIntegrals.mv (PP h y * g)) * ps b (lr h⁻¹ ⬝ᵥ y)‖ ≤ B * ph0 (M + D) (EuclideanFourierIntegrals.mv (PP h y * g)) := fun f B hB y => by
    rw [norm_mul, norm_additiveCharacter, mul_one]; exact hB _
  have := hC (InnerFourierTransform b h g) (∫ y, ph0 (M + D) (EuclideanFourierIntegrals.mv (PP h y * g))) ‖lr h⁻¹‖ (integral_nonneg fun y => (decayWeight_pos (M + D) (EuclideanFourierIntegrals.mv (PP h y * g))).le) (norm_nonneg _)
    (fun f B hf B0 hB => ?_) fun hr => ?_
  · rw [← ofReal_norm_eq_enorm]
    refine (ENNReal.ofReal_le_ofReal this).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal (hD M h g) (.of_forall fun y => (decayWeight_pos _ _).le)]
    gcongr with y
    unfold ph0
    gcongr
    · linarith [norm_nonneg (EuclideanFourierIntegrals.mv (PP h y * g))]
    · omega
  · rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hD M h g).const_mul B) (.of_forall (pb f B hB))
  · obtain ⟨j, c, h1, h2⟩ := pick _ hr
    refine ⟨el j.castSucc (Fin.last n) c, el_el_eq_zero (Fin.castSucc_lt_last j).ne c, fun y => (norm_el_le _ _ c y).trans (by gcongr), fun f hf => ?_⟩
    obtain ⟨B, B0, hB⟩ := hf.2 (M + D)
    have i1 : Integrable fun y => f (EuclideanFourierIntegrals.mv (PP h y * g)) * ps b (lr h⁻¹ ⬝ᵥ y) :=
      ((hD M h g).const_mul B).mono' ((hf.1.comp (EuclideanFourierIntegrals.mv_c.comp ((continuous_PP continuous_const continuous_id).mul continuous_const))).mul
        ((ps_c b).comp (continuous_const.dotProduct continuous_id))).aestronglyMeasurable (.of_forall (pb f B hB))
    have e : ∀ y, dl (el j.castSucc (Fin.last n) c) f (EuclideanFourierIntegrals.mv (PP h y * g)) * ps b (lr h⁻¹ ⬝ᵥ y) =
        - (f (EuclideanFourierIntegrals.mv (PP h (y + Pi.single j c) * g)) * ps b (lr h⁻¹ ⬝ᵥ (y + Pi.single j c))) -
          f (EuclideanFourierIntegrals.mv (PP h y * g)) * ps b (lr h⁻¹ ⬝ᵥ y) := fun y => by
      rw [mirabolic_add, mul_assoc (xu _), mv_xu_single_mul, dotProduct_add, ps_add, h2, ps_r0, dl]; ring
    simp only [InnerFourierTransform, e]
    rw [integral_sub (by exact (i1.comp_add_right (Pi.single j c)).neg) i1, integral_neg,
      integral_add_right_eq_self (fun y => f (EuclideanFourierIntegrals.mv (PP h y * g)) * ps b (lr h⁻¹ ⬝ᵥ y))]
    ring
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
def FourierKernelIntegrand (b : Bool) (W : G 𝕜 (n + 1) → ℂ) (v : G 𝕜 n → ℂ) (lam : 𝕜 → ℂ) (Ψ : SquareArraySpace 𝕜 (n + 1) → ℂ) (g : G 𝕜 (n + 1)) (h : G 𝕜 n) : ℂ :=
  W g * InnerFourierTransform b h g Ψ * lam (dt h * dt g) * (v h⁻¹ * (‖dt h⁻¹‖ ^ dk 𝕜 : ℝ))
theorem measurable_uncurry_kernelIntegrand {b} {W : G 𝕜 (n + 1) → ℂ} {v : G 𝕜 n → ℂ} {lam : 𝕜 → ℂ} {Ψ : SquareArraySpace 𝕜 (n + 1) → ℂ} (hW : Continuous W) (hv : Measurable v)
    (hl : Measurable lam) (hΨ : Continuous Ψ) : Measurable (Function.uncurry (FourierKernelIntegrand b W v lam Ψ)) := by
  have c1 : Continuous fun p : (G 𝕜 (n + 1) × G 𝕜 n) × (Fin n → 𝕜) => Ψ (EuclideanFourierIntegrals.mv (PP p.1.2 p.2 * p.1.1)) * ps b (lr p.1.2⁻¹ ⬝ᵥ p.2) :=
    (hΨ.comp (EuclideanFourierIntegrals.mv_c.comp ((continuous_PP continuous_fst.snd continuous_snd).mul continuous_fst.fst))).mul
      ((ps_c b).comp ((EuclideanFourierIntegrals.lr_c.comp continuous_fst.snd.inv).dotProduct continuous_snd))
  have m1 : Measurable fun p : G 𝕜 (n + 1) × G 𝕜 n => InnerFourierTransform b p.2 p.1 Ψ := c1.stronglyMeasurable.integral_prod_right'.measurable
  exact (((hW.comp continuous_fst).measurable.mul m1).mul
    (hl.comp ((EuclideanFourierIntegrals.continuous_glDet.comp continuous_snd).mul (EuclideanFourierIntegrals.continuous_glDet.comp continuous_fst)).measurable)).mul
    ((hv.comp continuous_snd.inv.measurable).mul
      (Complex.continuous_ofReal.comp ((EuclideanFourierIntegrals.continuous_glDet.comp continuous_snd.inv).norm.pow _)).measurable)
theorem inv_mul_unipotent_inv (t : G 𝕜 n) (Y : NP n → 𝕜) : (t⁻¹ * uN Y)⁻¹ = (uN Y)⁻¹ * t := by simp
theorem em_uni {u : G 𝕜 n} (hu : UniT u) : UniT (em u) := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu
theorem jacobian_mul_norm_det_pow (t : G 𝕜 n) : (jc t : ℝ) * ‖dt t‖ ^ dk 𝕜 = 1 := by
  have : ‖dt t‖ ≠ 0 := norm_ne_zero_iff.2 (EuclideanFourierIntegrals.glDet_ne_zero t)
  simp only [jc, NNReal.coe_inv, NNReal.coe_pow, coe_nnnorm]; field_simp
theorem KF_int (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) {b b' α β β' σ σ'} {W : G 𝕜 (n + 1) → ℂ} (h0 : 0 ≤ α) (h : WhittakerWithSharpGauge b' α W) (hβ : α < β) (hσ : β < σ)
    (h0' : 0 ≤ β') (hs : β + β' < σ') {lam} (hl : IsMultiplierOfExponent (n + 1) σ lam) (Ψ : SchwartzMatrixSpace 𝕜 (n + 1) (n + 1)) {v : G 𝕜 n → ℂ} (hv : IsGaugeBoundedWeight β' σ' v) :
    Integrable (Function.uncurry (FourierKernelIntegrand b W v lam Ψ)) ((νS 𝕜 (n + 1)).prod (μG 𝕜 n)) := by
  have sf := (hw 𝕜 (n + 1)).1
  have hm := measurable_uncurry_kernelIntegrand (b := b) h.cont hv.1 hl.1 Ψ.continuous
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  obtain ⟨N, iN⟩ := dom_int (𝕜 := 𝕜) (n := n) hI (β := β) (by linarith) h0' hs
  obtain ⟨M, C1, C10, hM⟩ := exists_integrable_mj_integral_le (𝕜 := 𝕜) (m := n + 1) hI (β := β) (σ := σ) (by linarith) hσ
  obtain ⟨A, A0, hA⟩ := whittaker_norm_le_gauge h hβ 0
  obtain ⟨A', A0', hA'⟩ := hv.2 N
  obtain ⟨C, C0, hC⟩ := exists_enorm_La_le_lintegral b Ψ N M
  obtain ⟨c, -, c1, hc⟩ := GaugeTorusIntegral.exists_lintegral_eq_mul_lintegral_uN hw 𝕜 n
  obtain ⟨c', hc'⟩ := lintegral_mirabolic_decomposition (𝕜 := 𝕜) (n := n) hw
  set a : G 𝕜 n → ℝ := fun t => A * C * A' * (gg β' N t * ‖dt t‖ ^ (dk 𝕜 * (σ' - 1 / 2))) * ((1 + ‖lr t‖) ^ N)⁻¹ with ha
  have a0 : ∀ t, 0 ≤ a t := fun t => by have := EuclideanFourierIntegrals.gauge_nonneg_gl β' N t; positivity
  have pw : ∀ (t : G 𝕜 n) (Y : NP n → 𝕜) g, ‖FourierKernelIntegrand b W v lam Ψ g (t⁻¹ * uN Y)‖ₑ ≤ ENNReal.ofReal (a t * ‖dt t‖ ^ dk 𝕜) *
      ∫⁻ y, ENNReal.ofReal (mj M β σ (em t) (PP (t⁻¹ * uN Y) y * g)) := fun t Y g => by
    have hu := SchwartzFiniteDifferences.uni_inv (GaugeTorusIntegral.uniT_uN Y)
    set x := t⁻¹ * uN Y with hx
    have ex : x⁻¹ = (uN Y)⁻¹ * t := inv_mul_unipotent_inv t Y
    have g0 := EuclideanFourierIntegrals.gauge_nonneg_gl β 0 g
    have g1 := EuclideanFourierIntegrals.gauge_nonneg_gl β' N t
    set r : ℝ := gg β 0 g * ‖dt x * dt g‖ ^ (dk 𝕜 * (σ + (((n + 1 : ℕ) : ℝ) - 1) / 2)) with hr
    have e : ∀ y, mj M β σ (em t) (PP x y * g) = r * ph0 M (EuclideanFourierIntegrals.mv (PP x y * g)) := fun y => by
      have : gg β 0 (em t * (PP x y * g)) = gg β 0 g := by
        rw [← SchwartzFiniteDifferences.gauge_unipotent_mul β 0 (em_uni hu), ← mul_assoc, ← em_mul, ← ex, blockEmbed_inv_mul_mirabolic, SchwartzFiniteDifferences.gauge_unipotent_mul β 0 (uniT_xu _)]
      rw [mj, this, dt_PP_mul, hr]; ring
    simp only [e, ENNReal.ofReal_mul (show 0 ≤ r by positivity), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have b1 := hC x g
    have b2 : ‖W g * lam (dt x * dt g) * (v x⁻¹ * (‖dt x⁻¹‖ ^ dk 𝕜 : ℝ))‖ ≤
        A * A' * (gg β' N t * ‖dt t‖ ^ (dk 𝕜 * (σ' - 1 / 2))) * ‖dt t‖ ^ dk 𝕜 * r := by
      have b3 := hA' x⁻¹
      rw [ex, SchwartzFiniteDifferences.gauge_unipotent_mul _ _ hu, EuclideanFourierIntegrals.glDet_unipotent_mul hu] at b3
      rw [norm_mul, norm_mul, norm_mul, ex, EuclideanFourierIntegrals.glDet_unipotent_mul hu, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ (A * gg β 0 g) * ‖dt x * dt g‖ ^ (dk 𝕜 * (σ + (((n + 1 : ℕ) : ℝ) - 1) / 2)) *
            (A' * (gg β' N t * ‖dt t‖ ^ (dk 𝕜 * (σ' - 1 / 2))) * ‖dt t‖ ^ dk 𝕜) := by
            gcongr
            · exact hA g
            · exact hl.2 _ (mul_ne_zero (EuclideanFourierIntegrals.glDet_ne_zero _) (EuclideanFourierIntegrals.glDet_ne_zero _))
        _ = _ := by rw [hr]; ring
    rw [ex, EuclideanFourierIntegrals.lr_uni hu] at b1
    rw [show FourierKernelIntegrand b W v lam Ψ g x = (W g * lam (dt x * dt g) * (v x⁻¹ * (‖dt x⁻¹‖ ^ dk 𝕜 : ℝ))) * InnerFourierTransform b x g Ψ by unfold FourierKernelIntegrand; ring,
      enorm_mul, ← ofReal_norm_eq_enorm]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal b2) b1).trans (le_of_eq ?_)
    rw [← mul_assoc (ENNReal.ofReal _), ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (a0 t) (by positivity))]
    congr 2; simp only [ha]; ring
  have mjm : ∀ t : G 𝕜 n, Measurable fun x => ENNReal.ofReal (mj M β σ (em t) x) := fun t =>
    ((((continuous_decayWeight M).comp EuclideanFourierIntegrals.mv_c).mul ((SchwartzFiniteDifferences.continuous_gauge_gl₂ β 0).comp (continuous_const.mul continuous_id))).measurable.mul
      (EuclideanFourierIntegrals.continuous_glDet.norm.measurable.pow_const _)).ennreal_ofReal
  rw [HasFiniteIntegral, lintegral_prod_symm _ hm.enorm.aemeasurable, hc _ hm.enorm.lintegral_prod_left']
  refine ENNReal.mul_lt_top c1.lt_top (lt_of_le_of_lt (lintegral_mono fun t => ?_) (iN.const_mul (c' * C1 * (A * C * A'))).2)
  have g0 := EuclideanFourierIntegrals.gauge_nonneg_gl β 0 (em t)
  calc _ ≤ ∫⁻ Y : NP n → 𝕜, ∫⁻ g, ENNReal.ofReal (a t * ‖dt t‖ ^ dk 𝕜) *
        ∫⁻ y, ENNReal.ofReal (mj M β σ (em t) (PP (t⁻¹ * uN Y) y * g)) ∂volume ∂νS 𝕜 (n + 1) :=
        lintegral_mono fun Y => lintegral_mono fun g => pw t Y g
    _ = ENNReal.ofReal (a t * ‖dt t‖ ^ dk 𝕜) * ((c' * jc t : ℝ≥0) * ENNReal.ofReal (∫ x, mj M β σ (em t) x ∂μG 𝕜 (n + 1))) := by
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [hc' t _ (mjm t), ofReal_integral_eq_lintegral_ofReal (hM _).1 (.of_forall (mj_nonneg₂ _ _ _ _))]
    _ ≤ ENNReal.ofReal (a t * ‖dt t‖ ^ dk 𝕜) * ((c' * jc t : ℝ≥0) * ENNReal.ofReal (C1 * gg β 0 (em t))) := by
        gcongr; exact (hM _).2
    _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (a0 t) (by positivity)),
          ← ofReal_norm_eq_enorm]
        refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_abs_self _))
        have := jacobian_mul_norm_det_pow t
        simp only [ha, NNReal.coe_mul]
        linear_combination (c' * C1 * (A * C * A') * (gg β' N t * ‖dt t‖ ^ (dk 𝕜 * (σ' - 1 / 2))) * (((1 + ‖lr t‖) ^ N)⁻¹ *
          gg β 0 (em t))) * this
theorem KF_eq {b} {W : G 𝕜 (n + 1) → ℂ} {v : G 𝕜 n → ℂ} (lam : 𝕜 → ℂ) (Ψ : SquareArraySpace 𝕜 (n + 1) → ℂ) (hW : GodementSections.IsUnipotentEquivariant b W) (hv : GodementSections.IsUnipotentEquivariant (!b) v)
    (t : G 𝕜 n) (Y : NP n → 𝕜) (g) : FourierKernelIntegrand b W v lam Ψ g (t⁻¹ * uN Y) =
      (∫ y, (fun x => Ψ (EuclideanFourierIntegrals.mv x) * W (em t * x) * lam (dt x)) (PP (t⁻¹ * uN Y) y * g)) * (v t * (‖dt t‖ ^ dk 𝕜 : ℝ)) := by
  have hu := SchwartzFiniteDifferences.uni_inv (GaugeTorusIntegral.uniT_uN Y)
  set x := t⁻¹ * uN Y with hx
  have ex : x⁻¹ = (uN Y)⁻¹ * t := inv_mul_unipotent_inv t Y
  simp only [FourierKernelIntegrand, InnerFourierTransform, ← integral_mul_const, ← integral_const_mul]
  congr 1; funext y
  have e1 : W (em x⁻¹ * (PP x y * g)) = ps b (lr x⁻¹ ⬝ᵥ y) * W g := by rw [blockEmbed_inv_mul_mirabolic, hW _ (uniT_xu _), superdiagonalSum_columnUnipotent]
  have e2 : W (em x⁻¹ * (PP x y * g)) = ps b (supA ((uN Y)⁻¹).val) * W (em t * (PP x y * g)) := by
    rw [ex, em_mul, mul_assoc, hW _ (em_uni hu)]; congr 2; exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup _ _
  have e3 : v x⁻¹ = ps (!b) (supA ((uN Y)⁻¹).val) * v t := by rw [ex, hv _ hu]
  have e4 : dt x⁻¹ = dt t := by rw [ex, EuclideanFourierIntegrals.glDet_unipotent_mul hu]
  have e5 := EuclideanFourierIntegrals.ps_neg b (supA ((uN Y)⁻¹).val)
  rw [e3, e4, dt_PP_mul]
  linear_combination (Ψ (EuclideanFourierIntegrals.mv (PP x y * g)) * lam (dt x * dt g) * v t * (‖dt t‖ ^ dk 𝕜 : ℝ)) *
    (ps (!b) (supA ((uN Y)⁻¹).val) * (e2 - e1) + W (em t * (PP x y * g)) * e5)
theorem unfold (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) : ∃ c : ℂ, ∀ {b α α' σ} {s : ℂ} {W : G 𝕜 (n + 1) → ℂ} {w : G 𝕜 n → ℂ} {lam}, 0 ≤ α → 0 ≤ α' →
    WhittakerWithSharpGauge b α W → WhittakerWithSharpGauge (!b) α' w → α + α' < s.re → α < σ → IsMultiplierOfExponent (n + 1) σ lam → ∀ Ψ : SchwartzMatrixSpace 𝕜 (n + 1) (n + 1),
    ∫ g, ∫ h, FourierKernelIntegrand b W (fun t => w t * ab (dt t) (s - 1 / 2)) lam Ψ g h ∂μG 𝕜 n ∂νS 𝕜 (n + 1) = c * AdjacentRankRankinSelbergIntegral s (TwistedMatrixConvolution Ψ W lam) w := by
  have sf := (hw 𝕜 (n + 1)).1
  obtain ⟨c, -, hc⟩ := GaugeTorusIntegral.integral_eq_integral_inv_mul_unipotent hw 𝕜 n
  obtain ⟨c', hc'⟩ := MI' (𝕜 := 𝕜) (n := n) hw
  refine ⟨c * c', fun {b α α' σ s W w lam} h0 h0' h h' hs hσ hl Ψ => ?_⟩
  obtain ⟨ε, e0, e1, e3⟩ : ∃ ε > (0 : ℝ), (α + ε) + (α' + ε) < s.re ∧ α + ε < σ :=
    ⟨min ((s.re - α - α') / 3) ((σ - α) / 2), lt_min (by linarith) (by linarith),
      by have := min_le_left ((s.re - α - α') / 3) ((σ - α) / 2); linarith,
      by have := min_le_right ((s.re - α - α') / 3) ((σ - α) / 2); linarith⟩
  have I := KF_int (b := b) hw hI h0 h (β := α + ε) (by linarith) e3 (by linarith) e1 hl Ψ (wt_of h' (β := α' + ε) (by linarith) s)
  have nv : GodementSections.IsUnipotentEquivariant (!b) fun t => w t * ab (dt t) (s - 1 / 2) := fun u hu g => by simp only [h'.ne u hu, EuclideanFourierIntegrals.glDet_unipotent_mul hu, mul_assoc]
  rw [integral_integral_swap I, (hc (fun h => ∫ g, FourierKernelIntegrand b W (fun t => w t * ab (dt t) (s - 1 / 2)) lam Ψ g h ∂νS 𝕜 (n + 1)) I.integral_prod_right).2, mul_assoc, AdjacentRankRankinSelbergIntegral, ← integral_const_mul (c' : ℂ)]
  congr 2; funext t
  simp only [KF_eq lam Ψ h.ne nv, integral_mul_const]
  rw [hc' t _ (Wp_int hI h0 h hσ hl (isContinuousRapidlyDecreasing_schwartz Ψ) (em t))]
  have := congrArg (fun x : ℝ => (x : ℂ)) (jacobian_mul_norm_det_pow t)
  simp only [TwistedMatrixConvolution, NNReal.coe_mul, Complex.ofReal_mul, Complex.ofReal_one] at this ⊢
  linear_combination (c' * (∫ x, Ψ (EuclideanFourierIntegrals.mv x) * W (em t * x) * lam (dt x) ∂μG 𝕜 (n + 1)) * w t * ab (dt t) (s - 1 / 2)) * this
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
theorem tens_ex {V E F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : SchwartzMap E ℂ) (g : SchwartzMap F ℂ) (L : V →L[ℝ] E) (R : V →L[ℝ] F)
    (h : ∀ x, ‖x‖ ≤ (1 + ‖L x‖) * (1 + ‖R x‖)) : ∃ Ψ : SchwartzMap V ℂ, ∀ x, Ψ x = f (L x) * g (R x) := by
  refine ⟨⟨fun x => f (L x) * g (R x), ((f.smooth ⊤).comp L.contDiff).mul ((g.smooth ⊤).comp R.contDiff), fun k N => ?_⟩, fun _ => rfl⟩
  choose A A0 hA using schwartz_one_add_norm_pow_mul_iteratedFDeriv_le f k
  choose B B0 hB using schwartz_one_add_norm_pow_mul_iteratedFDeriv_le g k
  refine ⟨∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (A i * ‖L‖ ^ i) * (B (N - i) * ‖R‖ ^ (N - i)), fun x => ?_⟩
  have e := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) ((f.smooth N).comp L.contDiff) ((g.smooth N).comp R.contDiff) x (n := N) le_rfl
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (h x) k) e (norm_nonneg _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have a1 : ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖ ^ i := by
    rw [L.iteratedFDeriv_comp_right (f.smooth i) x le_rfl]
    simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i f (L x)) fun _ => L
  have a2 : ‖iteratedFDeriv ℝ (N - i) (g ∘ R) x‖ ≤ ‖iteratedFDeriv ℝ (N - i) g (R x)‖ * ‖R‖ ^ (N - i) := by
    rw [R.iteratedFDeriv_comp_right (g.smooth (N - i : ℕ)) x le_rfl]
    simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ (N - i) g (R x)) fun _ => R
  calc _ ≤ ((1 + ‖L x‖) * (1 + ‖R x‖)) ^ k * ((N.choose i : ℝ) * (‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖ ^ i) *
        (‖iteratedFDeriv ℝ (N - i) g (R x)‖ * ‖R‖ ^ (N - i))) := by gcongr
    _ = (N.choose i : ℝ) * (((1 + ‖L x‖) ^ k * ‖iteratedFDeriv ℝ i f (L x)‖) * ‖L‖ ^ i) *
        (((1 + ‖R x‖) ^ k * ‖iteratedFDeriv ℝ (N - i) g (R x)‖) * ‖R‖ ^ (N - i)) := by rw [mul_pow]; ring
    _ ≤ _ := by
      have := A0 i
      gcongr
      · exact hA _ _
      · exact hB _ _
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
def RowTensorProduct (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (Θ : (Fin (n + 1) → 𝕜) → ℂ) (X : SquareArraySpace 𝕜 (n + 1)) : ℂ :=
  Φ (fun r => X r.castSucc) * Θ (X (Fin.last n))
theorem exists_schwartz_rowTensorProduct (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (Θ : SchwartzMap (Fin (n + 1) → 𝕜) ℂ) : ∃ Ψ : SchwartzMatrixSpace 𝕜 (n + 1) (n + 1), ⇑Ψ = RowTensorProduct Φ Θ := by
  obtain ⟨Ψ, h⟩ := tens_ex (V := SquareArraySpace 𝕜 (n + 1)) Φ Θ (ContinuousLinearMap.pi fun r : Fin n => ContinuousLinearMap.proj r.castSucc)
    (ContinuousLinearMap.proj (Fin.last n)) fun X => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => by
      set L : SquareArraySpace 𝕜 (n + 1) →L[ℝ] (Fin n → Fin (n + 1) → 𝕜) := ContinuousLinearMap.pi fun r : Fin n => ContinuousLinearMap.proj r.castSucc
      have p := norm_nonneg (L X)
      have q := norm_nonneg (X (Fin.last n))
      show _ ≤ (1 + ‖L X‖) * (1 + ‖X (Fin.last n)‖)
      refine Fin.lastCases ?_ (fun a => ?_) a
      · nlinarith
      · have : ‖X a.castSucc‖ ≤ ‖L X‖ := norm_le_pi_norm (L X) a
        nlinarith
  exact ⟨Ψ, funext h⟩
theorem matrixFourierTransform_Tn (b : Bool) (Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ) (Θ : (Fin (n + 1) → 𝕜) → ℂ) :
    matrixFourierTransform b (RowTensorProduct Φ Θ) = RowTensorProduct (matrixFourierTransform b Φ) (ft b Θ) := by
  funext Y
  have s1 : SigmaFinite (volume : Measure (Fin (n + 1) → 𝕜)) := inferInstance
  have s2 : SigmaFinite (volume : Measure (Fin n → Fin (n + 1) → 𝕜)) := Measure.pi.sigmaFinite _
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Fin (n + 1) → 𝕜) (Fin.last n)
  have e := mp.integral_comp' (fun p : (Fin (n + 1) → 𝕜) × (Fin n → Fin (n + 1) → 𝕜) =>
    (Θ p.1 * ps b (p.1 ⬝ᵥ Y (Fin.last n))) * (Φ p.2 * ps b (∑ i, p.2 i ⬝ᵥ Y i.castSucc)))
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : Fin (n + 1) → 𝕜 => Θ x * ps b (x ⬝ᵥ Y (Fin.last n)))
    (fun x : Fin n → Fin (n + 1) → 𝕜 => Φ x * ps b (∑ i, x i ⬝ᵥ Y i.castSucc))] at e
  have e2 : ∫ X, RowTensorProduct Φ Θ X * ps b (∑ i, X i ⬝ᵥ Y i) = (∫ x, Θ x * ps b (x ⬝ᵥ Y (Fin.last n))) *
      ∫ x : Fin n → Fin (n + 1) → 𝕜, Φ x * ps b (∑ i, x i ⬝ᵥ Y i.castSucc) := by
    rw [← e]
    congr 1; funext X
    have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin (n + 1) → 𝕜) (Fin.last n) X).1 = X (Fin.last n) := rfl
    have h2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin (n + 1) → 𝕜) (Fin.last n) X).2 = fun r => X r.castSucc :=
      funext fun r => show X ((Fin.last n).succAbove r) = _ by rw [Fin.succAbove_last]
    rw [h1, h2, Fin.sum_univ_castSucc, ps_add, RowTensorProduct]; ring
  rw [matrixFourierTransform, e2]
  simp only [RowTensorProduct, matrixFourierTransform, ft, Fintype.card_fin]
  ring
theorem ab_inv {x : 𝕜} (hx : x ≠ 0) (a : ℂ) : ab x⁻¹ a * ab x a = 1 := by
  rw [← EuclideanFourierIntegrals.ab_mul, inv_mul_cancel₀ hx, SchwartzFiniteDifferences.ab_one]
theorem zetaIntegral_godement_eq_twistedMatrixConvolution (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) : ∃ c : ℂ, ∀ {b α α' σ} {s : ℂ} {W : G 𝕜 (n + 1) → ℂ} {w : G 𝕜 n → ℂ} {χ lam : 𝕜 → ℂ} {Φ Θ},
    0 ≤ α → 0 ≤ α' → WhittakerWithSharpGauge b α W → WhittakerWithSharpGauge (!b) α' w → α + α' < s.re → α < σ → IsMultiplierOfExponent (n + 1) σ lam →
    (∀ x y, x ≠ 0 → y ≠ 0 → χ (x * y) = χ x * χ y) → (∀ x, x ≠ 0 → lam x = χ x * ab x (s + n / 2)) →
    ∀ Ψ : SchwartzMatrixSpace 𝕜 (n + 1) (n + 1), ⇑Ψ = RowTensorProduct Φ Θ → EqualRankRankinSelbergIntegral s W (God (!b) χ w Φ) Θ = c * AdjacentRankRankinSelbergIntegral s (TwistedMatrixConvolution Ψ W lam) w := by
  obtain ⟨c, hc⟩ := unfold (𝕜 := 𝕜) (n := n) hw hI
  refine ⟨c, fun {b α α' σ s W w χ lam Φ Θ} h0 h0' h h' hs hσ hl hm he Ψ hΨ => ?_⟩
  rw [← hc h0 h0' h h' hs hσ hl Ψ, EqualRankRankinSelbergIntegral]
  congr 1; funext g
  simp only [God, ← integral_mul_const, ← integral_const_mul, Bool.not_not]
  congr 1; funext x
  have dx := EuclideanFourierIntegrals.glDet_ne_zero x
  have dg := EuclideanFourierIntegrals.glDet_ne_zero g
  have e1 : InnerFourierTransform b x g Ψ = (∫ y, Φ (hy x y g) * ps b (lr x⁻¹ ⬝ᵥ y)) * Θ (lr g) := by
    simp only [InnerFourierTransform, hΨ, RowTensorProduct, mirabolic_mul_top_rows, mv_PP_mul_last, ← integral_mul_const]
    congr 1; funext y; ring
  have e2 : ((‖dt x⁻¹‖ ^ dk 𝕜 : ℝ) : ℂ) = ab (dt x)⁻¹ 1 := by simp [ab, EuclideanFourierIntegrals.glDet_inv]
  have e3 : ab (dt x) (s + n / 2) = ab (dt x) ((n - 1) / 2) * ab (dt x) (s - 1 / 2) * ab (dt x) 1 := by
    rw [← EuclideanFourierIntegrals.ab_add dx, ← EuclideanFourierIntegrals.ab_add dx]; congr 1; ring
  have e4 := ab_inv dx (s - 1 / 2)
  have e5 := ab_inv dx 1
  simp only [integral_mul_const, integral_const_mul]
  rw [FourierKernelIntegrand, e1, e2, he _ (mul_ne_zero dx dg), hm _ _ dx dg, EuclideanFourierIntegrals.ab_mul, e3, EuclideanFourierIntegrals.ab_add dg, EuclideanFourierIntegrals.glDet_inv]
  set I := ∫ y, Φ (hy x y g) * ps b (lr x⁻¹ ⬝ᵥ y)
  linear_combination (-(W g * I * Θ (lr g) * χ (dt x) * χ (dt g) * ab (dt x) ((n - 1) / 2) * ab (dt g) s * ab (dt g) (n / 2) * w x⁻¹)) *
    (ab (dt x)⁻¹ 1 * ab (dt x) 1 * e4 + e5)
theorem core (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) (hD : Dual) (C : CF 𝕜) {α α' : ℝ} (i) {u s c₁ c₂ : ℂ} {W : G 𝕜 (n + 1) → ℂ} {w : G 𝕜 n → ℂ}
    (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (hu : |u.re| ≤ α') (h0 : 0 ≤ α) (hs : α + α' < s.re) (hs' : s.re < 1 - α - α')
    (hW : WhittakerWithSharpGauge true α W) (hV : WhittakerWithSharpGauge false α' w) (h1 : AdjacentRankFunctionalEquation s c₁ W w) (h2 : GodementJacquetEquation (C.ch i (u + s)) c₂ W) (Θ : SchwartzMap (Fin (n + 1) → 𝕜) ℂ) :
    EqualRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) (contragredientWhittaker (God false (C.ch i u) w Φ)) (ft true Θ) =
      C.ch i 0 (-1) ^ n * c₁ * c₂ * EqualRankRankinSelbergIntegral s W (God false (C.ch i u) w Φ) Θ := by
  have h0' : 0 ≤ α' := (abs_nonneg _).trans hu
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨c, hc⟩ := zetaIntegral_godement_eq_twistedMatrixConvolution (𝕜 := 𝕜) (n := n) hw hI
  obtain ⟨Ψ, hΨ⟩ := exists_schwartz_rowTensorProduct Φ Θ
  set χ := C.ch i (u + s) with hχ
  have q := C.qc i u
  have a1 : ∀ x, x ≠ 0 → χ x = C.ch i u x * ab x s := fun x hx => SchwartzFiniteDifferences.characterFamily_add C i u s hx
  have a2 : ∀ x, x ≠ 0 → ‖χ x‖ = ‖x‖ ^ (dk 𝕜 * (u + s).re) := fun x hx => by
    rw [hχ, C.sh _ _ _ hx, norm_mul, C.nm _ _ hx, one_mul, EuclideanFourierIntegrals.ab_nrm hx]
  set l1 : 𝕜 → ℂ := fun x => χ x * ab x ((((n + 1 : ℕ) : ℂ) - 1) / 2) with hl1
  set l2 : 𝕜 → ℂ := fun x => (χ x)⁻¹ * ab x ((((n + 1 : ℕ) : ℂ) + 1) / 2) with hl2
  have L1 : IsMultiplierOfExponent (n + 1) (u + s).re l1 := ⟨(C.ms _ _).mul (EuclideanFourierIntegrals.measurable_absPow _), fun x hx => le_of_eq (by
    rw [norm_mul, a2 x hx, EuclideanFourierIntegrals.ab_nrm hx, ← Real.rpow_add (norm_pos_iff.2 hx)]; congr 1; simp; ring)⟩
  have L2 : IsMultiplierOfExponent (n + 1) (1 - (u + s).re) l2 := ⟨(C.ms _ _).inv.mul (EuclideanFourierIntegrals.measurable_absPow _), fun x hx => le_of_eq (by
    rw [norm_mul, norm_inv, a2 x hx, EuclideanFourierIntegrals.ab_nrm hx, ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_add (norm_pos_iff.2 hx)]
    congr 1; simp; ring)⟩
  have r1 : α < (u + s).re := by simp; linarith
  have r2 : α < 1 - (u + s).re := by simp; linarith
  have r3 : α + α' < (1 - s).re := by simp; linarith
  have A1 := hc (b := true) h0 h0' hW hV hs r1 L1 q.mul (fun x hx => by
    simp only [hl1]; rw [a1 x hx, mul_assoc, ← EuclideanFourierIntegrals.ab_add hx]; congr 2; push_cast; ring) Ψ hΨ
  have A2 := hc (b := false) (χ := fun x => (C.ch i u x)⁻¹) (Φ := matrixFourierTransform true Φ) (Θ := ft true Θ) h0 h0' (SchwartzFiniteDifferences.whittaker_contragredient hW) (SchwartzFiniteDifferences.whittaker_contragredient hV)
    r3 r2 L2 (fun x y hx hy => by rw [q.mul x y hx hy, mul_inv]) (fun x hx => by
      have e : ab x ((((n + 1 : ℕ) : ℂ) + 1) / 2) = ab x (1 - s + n / 2) * ab x s := by
        rw [← EuclideanFourierIntegrals.ab_add hx]; congr 1; push_cast; ring
      simp only [hl2]; rw [a1 x hx, e, mul_inv]; field_simp [EuclideanFourierIntegrals.ab_ne hx s]) (SchwartzFourierTransform.matrixFourierSchwartz true Ψ) (by rw [SchwartzFourierTransform.matrixFourierSchwartz_coe, hΨ, matrixFourierTransform_Tn])
  have B1 := functionalEquation_twistedMatrixConvolution hw hI h0 h0' hW hV hs hs' r1 L1 Ψ h1
  have B2 : TwistedMatrixConvolution (SchwartzFourierTransform.matrixFourierSchwartz true Ψ) (contragredientWhittaker W) l2 = fun g => c₂ * contragredientWhittaker (TwistedMatrixConvolution Ψ W l1) g := funext fun g => by
    have := h2 (Jn (n + 1) 𝕜 * tr g) Ψ
    simp only [TwistedMatrixConvolution, contragredientWhittaker, SchwartzFiniteDifferences.tr_mul, ← mul_assoc (Jn (n + 1) 𝕜), SchwartzFourierTransform.matrixFourierSchwartz_coe]
    exact this
  have e1 : (fun ξ => matrixFourierTransform false Φ (-ξ)) = matrixFourierTransform true Φ := funext fun ξ => by
    simp only [matrixFourierTransform, Pi.neg_apply, dotProduct_neg, Finset.sum_neg_distrib, SchwartzFiniteDifferences.ps_neg, Bool.not_false]
  have e2 : C.ch i 0 ((-1) ^ n) = C.ch i 0 (-1) ^ n := by
    clear * -
    induction n with
    | zero => simpa using (C.qc i 0).one
    | succ n ih => rw [pow_succ, (C.qc i 0).mul _ _ (by simp) (by simp), ih, pow_succ]
  have e3 : ∀ (a : ℂ) (V : G 𝕜 (n + 1) → ℂ), EqualRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) (fun g => a * V g) (ft true Θ) = a * EqualRankRankinSelbergIntegral (1 - s) (contragredientWhittaker W) V (ft true Θ) :=
    fun a V => by simp only [EqualRankRankinSelbergIntegral, ← integral_const_mul]; congr 1; funext g; ring
  have e4 : ∀ (a : ℂ) (V : G 𝕜 (n + 1) → ℂ), AdjacentRankRankinSelbergIntegral (1 - s) (fun g => a * V g) (contragredientWhittaker w) = a * AdjacentRankRankinSelbergIntegral (1 - s) V (contragredientWhittaker w) :=
    fun a V => by simp only [AdjacentRankRankinSelbergIntegral, ← integral_const_mul, mul_assoc]
  rw [hD 𝕜 C n false α' i u w Φ hu hV, e3, e1, e2, A2, B2, e4, B1, show God false = God (𝕜 := 𝕜) (n := n) (!true) from rfl, A1]
  ring
theorem equalRank_functionalEquation_step (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) (hD : Dual) : EqualRankFromAdjacentRank := by
  intro 𝕜 _ C n α α' i u s c₁ c₂ W w Φ hu h0 hs hs' hW hV h1 h2 g Θ
  obtain ⟨Φ', e⟩ := (godementTranslationProperty_holds 𝕜 C n false i u w Φ).1 g
  rw [e]
  exact core hw hI hD C i Φ' hu h0 hs hs' hW hV h1 h2 Θ
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
end
end
