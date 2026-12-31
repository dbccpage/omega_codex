import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerZetaIntegral.WhittakerRightTranslate
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerZetaUnfolding
variable {x : LF} {n : ℕ}

local instance borelK' : BorelSpace x.K := ⟨rfl⟩
local instance borelSpaceIntegralPoints (m : ℕ) : BorelSpace (RamanujanSelberg.KO x.v m) := ⟨rfl⟩

def NonzeroDetMatrices (x : LF) (n : ℕ) : Set (Fin n → Fin n → x.K) := {M | (Matrix.of M).det ≠ 0}

theorem nonzeroDetMatrices_open : IsOpen (NonzeroDetMatrices x n) := by
  have hdet : Continuous (fun M : Fin n → Fin n → x.K => (Matrix.of M).det) :=
    (continuous_id (X := Matrix (Fin n) (Fin n) x.K)).matrix_det
  exact isOpen_compl_singleton.preimage hdet

def toG (M : NonzeroDetMatrices x n) : x.G n := GeneralLinearGroup.mkOfDetNeZero (Matrix.of M.1) M.2

theorem continuous_toGroup : Continuous (toG (x := x) (n := n)) := by
  rw [Units.continuous_iff]
  constructor
  · exact continuous_subtype_val
  · have e : (fun M : NonzeroDetMatrices x n => ((toG M)⁻¹ : x.G n).val) = fun M => (Matrix.of M.1)⁻¹ := by
      funext M; rw [Matrix.coe_units_inv]; rfl
    rw [e]
    refine continuous_iff_continuousAt.2 fun M => ?_
    have h1 : ContinuousAt Ring.inverse (Matrix.of M.1).det := by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ M.2
    have hv : Continuous (fun M : (NonzeroDetMatrices x n : Set (Fin n → Fin n → x.K)) => Matrix.of M.1) := continuous_subtype_val
    exact ContinuousAt.comp (g := Inv.inv) (f := fun M : (NonzeroDetMatrices x n : Set (Fin n → Fin n → x.K)) => Matrix.of M.1)
      (continuousAt_matrix_inv _ h1) hv.continuousAt

theorem ev_meas (f : x.G n → ℂ) (hf : Continuous f) :
    Measurable (fun M : Fin n → Fin n → x.K => ev f (Matrix.of M)) := by
  have e : (fun M : Fin n → Fin n → x.K => ev f (Matrix.of M)) =
      fun M => if h : M ∈ NonzeroDetMatrices x n then f (toG ⟨M, h⟩) else (fun _ : ((NonzeroDetMatrices x n)ᶜ : Set _) => (0 : ℂ)) ⟨M, h⟩ := by
    funext M
    by_cases h : (Matrix.of M).det ≠ 0
    · have h' : M ∈ NonzeroDetMatrices x n := h
      rw [dif_pos h']
      unfold ev; rw [dif_pos h]; rfl
    · have h' : M ∉ NonzeroDetMatrices x n := h
      rw [dif_neg h']
      unfold ev; rw [dif_neg h]
  rw [e]
  exact Measurable.dite (hf.comp continuous_toGroup).measurable measurable_const nonzeroDetMatrices_open.measurableSet

def realModulusWeight (a : Fin n → ℤ) : ℝ := ∏ i : Fin n, (x.q : ℝ) ^ (((n : ℤ) - 1 - 2 * i.val) * a i)

theorem wR_nonneg_weight (a : Fin n → ℤ) : 0 ≤ realModulusWeight (x := x) a :=
  Finset.prod_nonneg fun i _ => zpow_nonneg (by have := q_gt_one (x := x); linarith) _

def nu (D : Ms x) : Measure ((Fin n → ℤ) × RamanujanSelberg.KO x.v n) :=
  Measure.sum fun a => (ENNReal.ofReal (realModulusWeight (x := x) a) • D.dk n).map (Prod.mk a)

def diagonalPowerMulCompact (D : Ms x) (p : (Fin n → ℤ) × RamanujanSelberg.KO x.v n) : Matrix (Fin n) (Fin n) x.K :=
  diagonal (fun i => (D.ϖ ^ p.1 i).val) * p.2.1.val

theorem lint_nu (D : Ms x) (F : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞) :
    ∫⁻ p, F (diagonalPowerMulCompact D p) ∂nu D = iwasawaLintegral D F := by
  unfold nu iwasawaLintegral
  rw [lintegral_sum_measure]
  congr 1; funext a
  rw [(measurableEmbedding_prodMk_left a).lintegral_map, lintegral_smul_measure]
  rfl

theorem int_nu (D : Ms x) (f : x.G n → ℂ) (hi : Integrable (fun p => ev f (diagonalPowerMulCompact D p)) (nu D)) :
    ∫ p, ev f (diagonalPowerMulCompact D p) ∂nu D = iwasawaIntegral₂ D f := by
  unfold nu at hi ⊢
  rw [integral_sum_measure hi]
  unfold iwasawaIntegral₂
  congr 1; funext a
  rw [(measurableEmbedding_prodMk_left a).integral_map, integral_smul_measure,
    ENNReal.toReal_ofReal (wR_nonneg_weight a), Complex.real_smul]
  congr 1
  unfold realModulusWeight
  push_cast
  rfl

theorem ev_val_eq_apply (f : x.G n → ℂ) (g : x.G n) : ev f g.val = f g := by
  unfold ev
  have h : (g.val).det ≠ 0 := by
    rw [← GeneralLinearGroup.val_det_apply]; exact (GeneralLinearGroup.det g).ne_zero
  rw [dif_pos h]
  exact congrArg f (Units.ext rfl)

theorem measurable_ev_dM (D : Ms x) (f : x.G n → ℂ) (hf : Continuous f) :
    Measurable (fun p : (Fin n → ℤ) × RamanujanSelberg.KO x.v n => ev f (diagonalPowerMulCompact D p)) := by
  refine measurable_from_prod_countable_right fun a => ?_
  have e : (fun k : RamanujanSelberg.KO x.v n => ev f (diagonalPowerMulCompact D (a, k))) =
      fun k => f (ArtinGaloisProofs.ElementaryZetaIntegral.diagonalUnits (fun i => D.ϖ ^ a i) * k.1) := by
    funext k
    rw [← ev_val_eq_apply f]
    rfl
  rw [e]
  exact (hf.comp (continuous_const.mul continuous_subtype_val)).measurable

theorem integ_nu (D : Ms x) (f : x.G n → ℂ) (hf : Continuous f) (hfin : iwasawaLintegral D (fun M => ‖ev f M‖ₑ) ≠ ∞) :
    Integrable (fun p => ev f (diagonalPowerMulCompact D p)) (nu D) :=
  ⟨(measurable_ev_dM D f hf).aestronglyMeasurable, by
    unfold HasFiniteIntegral
    rw [lint_nu D (fun M => ‖ev f M‖ₑ)]
    exact lt_top_iff_ne_top.2 hfin⟩

theorem ev_sum {ι : Type} (s : Finset ι) (f : ι → x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    ev (fun g => ∑ i ∈ s, f i g) M = ∑ i ∈ s, ev (f i) M := by
  unfold ev; split_ifs <;> simp

theorem quotientIntegral_sum (D : Ms x) {ι : Type} (s : Finset ι) (f : ι → x.G n → ℂ) (hc : ∀ i, Continuous (f i))
    (hfin : ∀ i, iwasawaLintegral D (fun M => ‖ev (f i) M‖ₑ) ≠ ∞) :
    iwasawaIntegral₂ D (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, iwasawaIntegral₂ D (f i) := by
  have hi : ∀ i, Integrable (fun p => ev (f i) (diagonalPowerMulCompact D p)) (nu D) := fun i => integ_nu D _ (hc i) (hfin i)
  have hs : Integrable (fun p => ev (fun g => ∑ i ∈ s, f i g) (diagonalPowerMulCompact D p)) (nu D) := by
    simp only [ev_sum]; exact integrable_finsetSum s fun i _ => hi i
  rw [← int_nu D _ hs]
  simp only [ev_sum]
  rw [integral_finsetSum s fun i _ => hi i]
  exact Finset.sum_congr rfl fun i _ => int_nu D _ (hi i)

theorem int_eq_parts {X : Type} [MeasurableSpace X] {ν : Measure X} {u v : X → ℂ}
    (hu : Integrable u ν) (hv : Integrable v ν)
    (h1 : ∫⁻ p, ENNReal.ofReal (u p).re ∂ν = ∫⁻ p, ENNReal.ofReal (v p).re ∂ν)
    (h2 : ∫⁻ p, ENNReal.ofReal (-(u p).re) ∂ν = ∫⁻ p, ENNReal.ofReal (-(v p).re) ∂ν)
    (h3 : ∫⁻ p, ENNReal.ofReal (u p).im ∂ν = ∫⁻ p, ENNReal.ofReal (v p).im ∂ν)
    (h4 : ∫⁻ p, ENNReal.ofReal (-(u p).im) ∂ν = ∫⁻ p, ENNReal.ofReal (-(v p).im) ∂ν) :
    ∫ p, u p ∂ν = ∫ p, v p ∂ν := by
  apply Complex.ext
  · show RCLike.re (∫ p, u p ∂ν) = RCLike.re (∫ p, v p ∂ν)
    rw [← integral_re hu, ← integral_re hv,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu.re,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hv.re]
    simp only [RCLike.re_to_complex]
    rw [h1, h2]
  · show RCLike.im (∫ p, u p ∂ν) = RCLike.im (∫ p, v p ∂ν)
    rw [← integral_im hu, ← integral_im hv,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu.im,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hv.im]
    simp only [RCLike.im_to_complex]
    rw [h3, h4]

theorem ev_unip (f : x.G n → ℂ) (hN : ∀ v g, f (unipotentGL₂ v * g) = f g) (v : UnipotentIndex n → x.K)
    (M : Matrix (Fin n) (Fin n) x.K) : ev f (unip v * M) = ev f M := by
  unfold ev
  have hd : (unip v * M).det = M.det := by rw [Matrix.det_mul, det_unip, one_mul]
  by_cases hM : M.det ≠ 0
  · have h2 : (unip v * M).det ≠ 0 := by rw [hd]; exact hM
    rw [dif_pos hM, dif_pos h2]
    have e : GeneralLinearGroup.mkOfDetNeZero (unip v * M) h2 = unipotentGL₂ v * GeneralLinearGroup.mkOfDetNeZero M hM :=
      Units.ext (by rw [Units.val_mul, val_unipotentGL]; rfl)
    rw [e, hN]
  · have h2 : ¬ (unip v * M).det ≠ 0 := by rw [hd]; exact hM
    rw [dif_neg hM, dif_neg h2]

theorem quotientIntegral_mul_right₂ (hSw : Swap) (hUnf : HaarMeasureIwasawaFormula) (hn : 2 ≤ n) (D : Ms x) (f : x.G n → ℂ) (hf : Continuous f)
    (hN : ∀ v g, f (unipotentGL₂ v * g) = f g) (hfin : iwasawaLintegral D (fun M => ‖ev f M‖ₑ) ≠ ∞) (h : x.G n) :
    iwasawaIntegral₂ D (fun g => f (g * h)) = iwasawaIntegral₂ D f ∧ iwasawaLintegral D (fun M => ‖ev (fun g => f (g * h)) M‖ₑ) ≠ ∞ := by
  have hm := ev_meas f hf
  have key : ∀ φ : ℂ → ℝ≥0∞, Measurable φ →
      iwasawaLintegral D (fun M => φ (ev f (M * h.val))) = iwasawaLintegral D (fun M => φ (ev f M)) := fun φ hφ =>
    (hSw hUnf x n D (fun M => φ (ev f M)) hn (hφ.comp hm)).2 (fun v M => by simp only [ev_unip f hN]) h
  have e1 : ∀ M, ev (fun g => f (g * h)) M = ev f (M * h.val) := ev_mulR f h
  have hfin' : iwasawaLintegral D (fun M => ‖ev (fun g => f (g * h)) M‖ₑ) ≠ ∞ := by
    simp only [e1]; rw [key (fun z => ‖z‖ₑ) measurable_enorm]; exact hfin
  have hc' : Continuous (fun g => f (g * h)) := hf.comp (continuous_id.mul continuous_const)
  refine ⟨?_, hfin'⟩
  rw [← int_nu D _ (integ_nu D _ hc' hfin'), ← int_nu D f (integ_nu D f hf hfin)]
  have part : ∀ φ : ℂ → ℝ≥0∞, Measurable φ →
      ∫⁻ p, φ (ev (fun g => f (g * h)) (diagonalPowerMulCompact D p)) ∂nu D = ∫⁻ p, φ (ev f (diagonalPowerMulCompact D p)) ∂nu D := fun φ hφ => by
    rw [lint_nu D (fun M => φ (ev (fun g => f (g * h)) M)), lint_nu D (fun M => φ (ev f M))]
    simp only [e1]
    exact key φ hφ
  exact int_eq_parts (integ_nu D _ hc' hfin') (integ_nu D f hf hfin)
    (part (fun z => ENNReal.ofReal z.re) (ENNReal.measurable_ofReal.comp Complex.measurable_re))
    (part (fun z => ENNReal.ofReal (-z.re)) (ENNReal.measurable_ofReal.comp Complex.measurable_re.neg))
    (part (fun z => ENNReal.ofReal z.im) (ENNReal.measurable_ofReal.comp Complex.measurable_im))
    (part (fun z => ENNReal.ofReal (-z.im)) (ENNReal.measurable_ofReal.comp Complex.measurable_im.neg))

end ArtinGaloisProofs.WhittakerZetaUnfolding
