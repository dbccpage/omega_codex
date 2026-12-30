import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.Unfolding
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerGodementJacquetUnfold
open ArtinGalois.LocalZetaUnfolding
variable {x : LF} {n : ℕ}

instance borelG : BorelSpace (x.G n) := ⟨rfl⟩

theorem continuous_of_mem_whittaker₂ {σ : Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) : Continuous W := by
  obtain ⟨Λ, a, _, rfl⟩ := hW
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_)
  refine ⟨(fun h => g⁻¹ * h) ⁻¹' {h | σ.π h a = a}, (σ.smooth a).preimage (by fun_prop), by simp, fun h hh => ?_⟩
  show Λ (σ.π h a) = Λ (σ.π g a)
  have e : h = g * (g⁻¹ * h) := by group
  rw [e, map_mul, Module.End.mul_apply]
  rw [show σ.π (g⁻¹ * h) a = a from hh]

theorem const_mul_mem_whittaker₂ {σ : Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (c : ℂ) (hW : W ∈ σ.Wh ψ) :
    (fun g => c * W g) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, h, rfl⟩ := hW
  refine ⟨c • Λ, a, fun u hu hd b => ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, h u hu hd b]; ring
  · funext g; simp

theorem whittaker_unipG_mul {σ : Irr x n} {D : Ms x} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ) (v : UnipotentIndex n → x.K) (g : x.G n) :
    W (unipotentGL₂ v * g) = psiN D v * W g := by
  obtain ⟨Λ, a, h, rfl⟩ := hW
  show Λ (σ.π (unipotentGL₂ v * g) a) = psiN D v * Λ (σ.π g a)
  rw [map_mul, Module.End.mul_apply, h _ (blockTriangular_unip v) (unip_diag v)]
  rfl

theorem mod_inv {f : x.G n → ℂ} (h : Mod f) : Mod fun g => f g⁻¹ := by
  obtain ⟨C, M, h⟩ := h
  exact ⟨C, M, fun g R h1 h2 => h g⁻¹ R h2 (by rw [inv_inv]; exact h1)⟩

theorem det_unipG_mul (v : UnipotentIndex n → x.K) (g : x.G n) : (unipotentGL₂ v * g).val.det = g.val.det := by
  rw [Units.val_mul, Matrix.det_mul, val_unipotentGL, det_unip, one_mul]

theorem det_unipG_mul_inv (v : UnipotentIndex n → x.K) (g : x.G n) : ((unipotentGL₂ v * g)⁻¹).val.det = (g⁻¹).val.det := by
  rw [Matrix.coe_units_inv, Matrix.coe_units_inv, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, det_unipG_mul]

theorem int_inv {μ : Measure (x.G n)} (hU : Uni) (hμ : μ.IsHaarMeasure) {F : x.G n → ℂ} (hc : Continuous F)
    (hi : Integrable F μ) : Integrable (fun g => F g⁻¹) μ := by
  have := hμ
  have hm : AEStronglyMeasurable (fun g => F g⁻¹) μ := (hc.comp continuous_inv).aestronglyMeasurable
  by_cases h0 : ∫ g, ‖F g‖ ∂μ = 0
  · rw [integral_eq_zero_iff_of_nonneg (fun g => norm_nonneg _) hi.norm] at h0
    have h1 : (fun g => ‖F g‖) = 0 := (hc.norm.ae_eq_iff_eq μ continuous_const).1 h0
    have h2 : (fun g => F g⁻¹) = fun _ => 0 := by
      funext g; exact norm_eq_zero.1 (congrFun h1 g⁻¹)
    rw [h2]; exact integrable_zero _ _ _
  · refine (integrable_norm_iff hm).1 (not_not.1 fun hn => h0 ?_)
    have := hU x n μ hμ (fun g => ((‖F g‖ : ℝ) : ℂ))
    rw [integral_complex_ofReal, integral_complex_ofReal] at this
    rw [← Complex.ofReal_inj.1 this, integral_undef hn]

theorem intN_const_mul₅ (D : Ms x) {m : ℕ} (c : ℂ) (f : x.G m → ℂ) : iwasawaIntegral₂ D (fun g => c * f g) = c * iwasawaIntegral₂ D f := by
  unfold iwasawaIntegral₂
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [mul_left_comm c, ← integral_const_mul (r := c)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [ev]
  split <;> simp

theorem ev_mul (c : ℂ) (W : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    ev (fun g => c * W g) M = c * ev W M := by
  simp only [ev]; split <;> simp

theorem psiJ_const_mul (D : Ms x) {m : ℕ} (j : ℕ) (c : ℂ) (W : x.G n → ℂ) (W' : x.G m → ℂ) (s : ℂ) :
    RankinSelbergIntegralLowerRank D j (fun g => c * W g) W' s = c * RankinSelbergIntegralLowerRank D j W W' s := by
  unfold RankinSelbergIntegralLowerRank
  rw [← intN_const_mul₅]
  congr 1
  funext h
  simp only [ev_mul, integral_const_mul]
  ring

theorem wnm_tilde_const_mul (m : ℕ) (c : ℂ) (W : x.G n → ℂ) :
    partialLongWeylTranslate m (tilde fun g => c * W g) = fun g => c * partialLongWeylTranslate m (tilde W) g := by
  have e : (tilde fun g => c * W g) = fun g => c * tilde W g := by funext g; exact ev_mul c W _
  funext g
  rw [e]
  exact ev_mul c _ _

theorem continuous_norm_det_cpow (e : ℂ) : Continuous fun g : x.G n => (‖g.val.det‖ : ℂ) ^ e := by
  refine Continuous.cpow ?_ continuous_const fun g => ?_
  · exact Complex.continuous_ofReal.comp (Units.continuous_val.matrix_det).norm
  · exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 (GeneralLinearGroup.det g).ne_zero)

theorem main (hUnf : HaarMeasureIwasawaFormula) (hU : Uni) (hHes : Hes) (hCore : Core) (hC : LocalCorrespondence.Checks) : LocIdM := by
  intro hG hConv x n σ μ D W φ hn hσ hμ hW hφ
  obtain ⟨c, hc⟩ := hUnf x n μ D hμ
  obtain ⟨r, V, hV, ⟨c1, hA⟩, ⟨c2, hB⟩⟩ := hCore hG hC x n σ D W φ hn hσ hW hφ
  have hn0 : 0 < n := by omega
  have hWc := continuous_of_mem_whittaker₂ hW
  have hWm : Mod W := hG x n σ D hn0 W hW
  obtain ⟨hφh, d1, hI1⟩ := hConv x n μ D W φ hn0 hμ hWc hWm hφ
  obtain ⟨-, d2, hI2⟩ :=
    hConv x n μ D (fun g => W g⁻¹) (godementJacquetFourier D φ) hn0 hμ (hWc.comp continuous_inv) (mod_inv hWm) hφh
  refine ⟨r, fun i g => c * V i g, fun i => const_mul_mem_whittaker₂ c (hV i),
    ⟨max c1 d1, fun s hs => ?_⟩, ⟨max c2 d2, fun s hs => ?_⟩⟩
  · have hs1 : c1 < s.re := (le_max_left _ _).trans_lt hs
    have hs2 : d1 < s.re := (le_max_right _ _).trans_lt hs
    simp only [psiJ_const_mul, ← Finset.mul_sum]
    have hA' := hA s hs1
    dsimp only at hA'
    unfold godementJacquetZeta₂
    rw [hc _ (hI1 s hs2), ← hA']
    congr 2
    funext g
    rw [PsiUnipotentIntegral, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [whittaker_unipG_mul hW, det_unipG_mul]
    simp only [Units.val_mul, val_unipotentGL]
    ring
  · have hs1 : c2 < s.re := (le_max_left _ _).trans_lt hs
    have hs2 : d2 < s.re := (le_max_right _ _).trans_lt hs
    simp only [wnm_tilde_const_mul, psiJ_const_mul, ← Finset.mul_sum]
    have hB' := hB s hs1
    dsimp only at hB'
    have hcont : Continuous fun g : x.G n =>
        godementJacquetFourier D φ g.val * W g⁻¹ * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) :=
      ((hφh.1.1.continuous.comp Units.continuous_val).mul (hWc.comp continuous_inv)).mul (continuous_norm_det_cpow _)
    unfold godementJacquetZeta₂
    rw [← hU x n μ hμ, hc _ (int_inv hU hμ hcont (hI2 s hs2)), ← hB']
    congr 2
    funext g
    rw [← hHes x n D φ g hφ, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [inv_inv, whittaker_unipG_mul hW, det_unipG_mul_inv]
    rw [_root_.mul_inv_rev]
    ring

end ArtinGaloisProofs.WhittakerGodementJacquetUnfold

theorem ArtinGalois.LocalZetaUnfolding.locJ_holds : ArtinGalois.LocalZetaUnfolding.LocalIdentityOfUnfolding := by
  unfold ArtinGalois.LocalZetaUnfolding.LocalIdentityOfUnfolding
  intro hC hUnf hU hHes hCore
  exact ArtinGaloisProofs.WhittakerGodementJacquetUnfold.main hUnf hU hHes hCore hC
