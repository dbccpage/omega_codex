import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.BorelIntegralFormula

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.GodementJacquet

theorem comb {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    ∏ i : UpperEntryIndex n, (x i.1.1 / x i.1.2) = ∏ i : Fin n, x i ^ ((n : ℝ) - 1 - 2 * (i.val : ℝ)) := by
  have h1 : ∏ i : UpperEntryIndex n, (x i.1.1 / x i.1.2) = ∏ a : Fin n, ∏ b : Fin n, if a < b then x a / x b else 1 := by
    rw [← Finset.prod_subtype (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2) (by simp) (fun q => x q.1 / x q.2),
      Finset.prod_filter, Fintype.prod_prod_type]
  have h2 : ∀ a b : Fin n, (if a < b then x a / x b else 1) = (if a < b then x a else 1) / (if a < b then x b else 1) := by
    intro a b; split_ifs <;> simp
  have h3 : ∀ a : Fin n, ∏ b : Fin n, (if a < b then x a else 1) = x a ^ (n - 1 - a.val) := by
    intro a; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  have h4 : ∀ b : Fin n, ∏ a : Fin n, (if a < b then x b else 1) = x b ^ b.val := by
    intro b; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have h5 : ∏ a : Fin n, ∏ b : Fin n, (if a < b then x b else 1) = ∏ b : Fin n, x b ^ b.val := by
    rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun b _ => h4 b
  rw [h1]
  simp only [h2, Finset.prod_div_distrib, h3, h5]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have h6 : ((n - 1 - a.val : ℕ) : ℝ) = (n : ℝ) - 1 - a.val := by
    have := a.isLt
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (hx a), h6]
  congr 1; ring

theorem prod_div_inv_mul_prod_rpow_inv_eq_one {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    (∏ i : UpperEntryIndex n, (x i.1.1 / x i.1.2)⁻¹) * ((∏ i : Fin n, x i ^ (2 * (i.val : ℝ) - n))⁻¹ * ∏ i : Fin n, (x i)⁻¹) = 1 := by
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, comb x hx, ← mul_inv, ← mul_inv, inv_eq_one, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Real.rpow_add_one (hx i).ne', ← Real.rpow_add (hx i)]
  have : (n : ℝ) - 1 - 2 * (i.val : ℝ) + (2 * (i.val : ℝ) - n + 1) = 0 := by ring
  rw [this, Real.rpow_zero]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem modulus_div (x y : 𝕜) : md (x / y) = md x / md y := by simp [md, div_pow]

section
variable (hsc : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ)
include hsc

theorem lintegral_pi_scale {ι : Type} [Fintype ι] (d : ι → 𝕜) (hd : ∀ i, d i ≠ 0) {G : (ι → 𝕜) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u, G (fun i => d i * u i) ∂(Measure.pi fun _ : ι => μ) = ENNReal.ofReal (∏ i, (md (d i))⁻¹) * ∫⁻ u, G u ∂(Measure.pi fun _ : ι => μ) := by
  have hm : Measurable (fun (u : ι → 𝕜) i => d i * u i) := measurable_pi_lambda fun i => (measurable_pi_apply i).const_mul _
  rw [← lintegral_map hG hm, scale μ (fun i x => d i * x) (fun i => measurable_const_mul _) (fun i => ENNReal.ofReal (md (d i))⁻¹)
    (fun i => by simpa using md_pos (hd i)) (fun i => ENNReal.ofReal_ne_top) (fun i => hsc _ (hd i)), lintegral_smul_measure,
    ENNReal.ofReal_prod_of_nonneg fun i _ => inv_nonneg.2 (modulus_nonneg₅ _)]
  rfl

def cR (d : Fin n → 𝕜) : ℝ := (wr d)⁻¹ * ∏ i, (md (d i))⁻¹

theorem lintegral_torus_scale (d : Fin n → 𝕜) (hd : ∀ i, d i ≠ 0) {J : (Fin n → 𝕜) → ℝ≥0∞} (hJ : Measurable J) :
    ∫⁻ t, J (fun i => d i * t i) * W t ∂(Measure.pi fun _ : Fin n => μ) = ENNReal.ofReal (cR d) * ∫⁻ t, J t * W t ∂(Measure.pi fun _ : Fin n => μ) := by
  have h1 : ∀ t : Fin n → 𝕜, J (fun i => d i * t i) * W t = ENNReal.ofReal (wr d)⁻¹ * (J (fun i => d i * t i) * W (fun i => d i * t i)) := by
    intro t
    have : W t = ENNReal.ofReal (wr d)⁻¹ * W (fun i => d i * t i) := by
      unfold W
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 (wr_pos_of_ne_zero hd).le), torusWeight_mul, inv_mul_cancel_left₀ (wr_pos_of_ne_zero hd).ne']
    rw [this]; ring
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_pi_scale μ hsc d hd (G := fun t => J t * W t) (hJ.mul W_meas), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (wr_pos_of_ne_zero hd).le)]
  rfl

theorem measurable_comp_borel_coordinates {F : GL (Fin n) 𝕜 → ℝ≥0∞} (hF : Measurable F) (t : Fin n → 𝕜) : Measurable fun u : UpperEntryIndex n → 𝕜 => F (TriangularCoordinateMap u t) :=
by
  have h : Measurable fun u : UpperEntryIndex n → 𝕜 => ((u, t) : (UpperEntryIndex n → 𝕜) × (Fin n → 𝕜)) := measurable_prodMk_right
  change Measurable (F ∘ (fun x : (UpperEntryIndex n → 𝕜) × (Fin n → 𝕜) => TriangularCoordinateMap x.1 x.2) ∘ fun u : UpperEntryIndex n → 𝕜 => ((u, t) : (UpperEntryIndex n → 𝕜) × (Fin n → 𝕜)))
  exact hF.comp (measurable_Ph₂.comp h)

theorem right_int {p : GL (Fin n) 𝕜} (hp : IsUpperTriangularGL p) {F : GL (Fin n) 𝕜 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (x * p) ∂mB μ n = ENNReal.ofReal (cR fun i => p.val i i) * ∫⁻ x, F x ∂mB μ n := by
  rw [formula μ (F := fun x => F (x * p)) (hF.comp (measurable_mul_const p)), formula μ hF, ← lintegral_torus_scale μ hsc _ (upperTriangular_diag_ne_zero hp) (H_meas μ hF)]
  refine lintegral_congr_ae ((ae_ne μ).mono fun t ht => ?_)
  beta_reduce
  simp only [right_eq hp _ ht]
  congr 1
  exact (shear μ (fun i : UpperEntryIndex n => n - i.1.2.val) (fR p t) (fR_meas p t) (fR_dep hp t)).lintegral_comp (measurable_comp_borel_coordinates μ hsc hF _)

theorem left_int {p : GL (Fin n) 𝕜} (hp : IsUpperTriangularGL p) {F : GL (Fin n) 𝕜 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (p * x) ∂mB μ n = ∫⁻ x, F x ∂mB μ n := by
  have hk : ENNReal.ofReal (∏ i : UpperEntryIndex n, (md (p.val i.1.1 i.1.1 / p.val i.1.2 i.1.2))⁻¹) * ENNReal.ofReal (cR fun i => p.val i i) = 1 := by
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => inv_nonneg.2 (modulus_nonneg₅ _))]
    simp only [modulus_div]
    unfold cR wr
    rw [prod_div_inv_mul_prod_rpow_inv_eq_one (fun i => md (p.val i i)) fun i => md_pos (upperTriangular_diag_ne_zero hp i), ENNReal.ofReal_one]
  rw [formula μ (F := fun x => F (p * x)) (hF.comp (measurable_const_mul p))]
  conv_rhs => rw [← one_mul (∫⁻ x, F x ∂mB μ n), ← hk, formula μ hF, mul_assoc, ← lintegral_torus_scale μ hsc _ (upperTriangular_diag_ne_zero hp) (H_meas μ hF)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ((ae_ne μ).mono fun t ht => ?_)
  beta_reduce
  rw [← mul_assoc]
  congr 1
  simp only [left_eq hp _ ht]
  rw [← lintegral_pi_scale μ hsc _ (fun i : UpperEntryIndex n => div_ne_zero (upperTriangular_diag_ne_zero hp i.1.1) (upperTriangular_diag_ne_zero hp i.1.2)) (measurable_comp_borel_coordinates μ hsc hF _)]
  exact (shear μ (fun i : UpperEntryIndex n => i.1.1.val) (fL p) (measurable_fL p) (fL_congr_of_eq_on_lower_rows hp)).lintegral_comp
    (f := fun u : UpperEntryIndex n → 𝕜 => F (TriangularCoordinateMap (fun i => p.val i.1.1 i.1.1 / p.val i.1.2 i.1.2 * u i) fun i => p.val i i * t i))
    ((measurable_comp_borel_coordinates μ hsc hF _).comp (measurable_pi_lambda fun i => (measurable_pi_apply i).const_mul _))

theorem inv {p : GL (Fin n) 𝕜} (hp : IsUpperTriangularGL p) : (mB μ n).map (p * ·) = mB μ n ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ (mB μ n).map (· * p) = c • mB μ n := by
  refine ⟨Measure.ext_of_lintegral _ fun F hF => ?_, ENNReal.ofReal (cR fun i => p.val i i), ?_, ENNReal.ofReal_ne_top,
    Measure.ext_of_lintegral _ fun F hF => ?_⟩
  · rw [lintegral_map hF (measurable_const_mul p)]; exact left_int μ hsc hp hF
  · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos (inv_pos.2 (wr_pos_of_ne_zero (upperTriangular_diag_ne_zero hp))) (Finset.prod_pos fun i _ => inv_pos.2 (md_pos (upperTriangular_diag_ne_zero hp i)))
  · rw [lintegral_map hF (measurable_mul_const p), lintegral_smul_measure]; exact right_int μ hsc hp hF
end

end GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure
