import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Space
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.BesselWhittakerMellinTransform

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open Maass.Automorphic
open Maass.Automorphic.Series hiding co
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold Topology

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Four
variable {κ : ArchimedeanType} {f g : ℍ → ℂ} {c e : ℤ → ℂ}

lemma int_ex (n : ℤ) : ∫ x in (0 : ℝ)..1, ex (n * x) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, ex_zero]
  · have h0 : (2 * π * I * n : ℂ) ≠ 0 := by simp [h, Real.pi_ne_zero]
    have e (x : ℝ) : ex (n * x) = exp (2 * π * I * n * x) := by simp [ex, mul_assoc]
    simp only [e, integral_exp_mul_complex h0]
    simp [mul_comm _ (n : ℂ), exp_int_mul_two_pi_mul_I]

lemma co_of_hasSum {φ : ℝ → ℂ} (H : ∀ x : ℝ, HasSum (fun n : ℤ => c n * ex (n * x)) (φ x)) (m : ℤ) : Series.co φ m = c m := by
  have s : Summable fun n => ‖c n‖ := by simpa [ex_zero] using (H 0).summable.norm
  have := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun (n : ℤ) (x : ℝ) => c n * ex (((n - m : ℤ) : ℝ) * x))
    (fun n => (continuous_const.mul (continuous_ex.comp (by fun_prop))).integrableOn_Ioc)
    (by simpa [norm_ex] using s)
  simp only [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul, int_ex, sub_eq_zero, mul_ite, mul_one, mul_zero] at this
  have h2 : HasSum (fun n => if n = m then c n else 0) (c m) := by
    simpa using hasSum_single (f := fun n => if n = m then c n else 0) m fun n h => ite_eq_right h
  rw [h2.unique this, Series.co]
  congr 1; ext x
  refine (HasSum.tsum_eq ?_).symm
  convert (H x).mul_left (ex (-(m * x))) using 2 with n
  rw [mul_left_comm, ← ex_add]; congr 2; push_cast; ring

variable (κ f) in
def F (z : ℍ) : ℂ := (√z.im : ℂ) ^ κ.k * f z
variable (κ f c) in
def Ser : Prop := ∀ x y : ℝ, 0 < y → HasSum (fun n : ℤ => c n * κ.W (|(n : ℝ)| * y) * ex (n * x)) (F κ f (pt x y))

lemma expands_iff : Expands κ f c ↔ c 0 = 0 ∧ (∃ C, ∀ n, ‖c n‖ ≤ C) ∧ Ser κ f c := by
  have e (n : ℤ) (x : ℝ) : exp (2 * π * I * n * x) = ex (n * x) := by simp [ex, mul_assoc]
  refine and_congr_right' (and_congr_right' ⟨fun h x y hy => ?_, fun h z => ?_⟩)
  · have := h (pt x y)
    rw [show (√(pt x y).im : ℂ) ^ κ.k * f (pt x y) = F κ f (pt x y) from rfl] at this
    simpa only [e, re_pt hy, im_pt hy] using this
  · simpa only [e, pt_re_im, F] using h z.re z.im z.im_pos

lemma norm_F (z : ℍ) : ‖F κ f z‖ = ‖f z‖ * √z.im ^ κ.k := by
  simp [F, mul_comm, abs_of_nonneg (Real.sqrt_nonneg _)]
lemma Ser.coeff (H : Ser κ f c) (n : ℤ) {y : ℝ} (hy : 0 < y) : coeff (F κ f) n y = c n * κ.W (|(n : ℝ)| * y) :=
  co_of_hasSum (c := fun n => c n * κ.W (|(n : ℝ)| * y)) (fun x => H x y hy) n
lemma Ser.coeff' (H : Ser κ f c) {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) : Series.coeff (F κ f) n (y / |(n : ℝ)|) = c n * κ.W y := by
  have : (0 : ℝ) < |(n : ℝ)| := by positivity
  rw [H.coeff n (div_pos hy this), mul_div_cancel₀ _ this.ne']

lemma unique (H : Expands κ f c) (H' : Expands κ f e) : c = e := by
  obtain ⟨y, hy, h⟩ := (s_bessel κ).2.2.1
  ext n
  by_cases hn : n = 0
  · rw [hn, H.1, H'.1]
  · exact mul_right_cancel₀ (ofReal_ne_zero.2 h) (((expands_iff.1 H).2.2.coeff' hn hy).symm.trans ((expands_iff.1 H').2.2.coeff' hn hy))
lemma co_eq (H : Expands κ f c) : co κ f = c := unique (Classical.epsilon_spec ⟨c, H⟩) H

variable (κ) in
lemma bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ f c C n, Ser κ f c → c 0 = 0 → IsWeightedBoundedBy κ f C → ‖c n‖ ≤ A * C := by
  obtain ⟨y, hy, h⟩ := (s_bessel κ).2.2.1
  refine ⟨|κ.W y|⁻¹, by positivity, fun f c C n H h0 hC => ?_⟩
  have b (n y) : ‖Series.coeff (F κ f) n y‖ ≤ C := norm_coeff_le (fun x => norm_F (κ := κ) (f := f) _ ▸ hC _) n
  rw [le_inv_mul_iff₀ (abs_pos.2 h)]
  by_cases hn : n = 0
  · simpa [hn, h0] using (norm_nonneg _).trans (b 0 1)
  · simpa [H.coeff' hn hy, mul_comm] using b n (y / |(n : ℝ)|)

lemma add (H : Expands κ f c) (H' : Expands κ g e) : Expands κ (f + g) (c + e) := by
  obtain ⟨h0, ⟨C, h1⟩, h2⟩ := H
  obtain ⟨h0', ⟨C', h1'⟩, h2'⟩ := H'
  refine ⟨by simp [h0, h0'], ⟨C + C', fun n => norm_add_le_of_le (h1 n) (h1' n)⟩, fun z => ?_⟩
  simpa only [Pi.add_apply, add_mul, mul_add] using (h2 z).add (h2' z)
lemma smul (H : Expands κ f c) (a : ℂ) : Expands κ (a • f) (a • c) := by
  obtain ⟨h0, ⟨C, h1⟩, h2⟩ := H
  refine ⟨by simp [h0], ⟨‖a‖ * C, fun n => by simpa using mul_le_mul_of_nonneg_left (h1 n) (norm_nonneg a)⟩, fun z => ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm _ a] using (h2 z).mul_left a

lemma F_pt {x y : ℝ} (hy : 0 < y) : F κ f (pt x y) = (√y : ℂ) ^ κ.k * f (pt x y) := by rw [F, im_pt hy]
lemma J_pt {x y : ℝ} (hy : 0 < y) : J • pt x y = pt (-x) y := UpperHalfPlane.ext (by simp [coe_J_smul, coe_pt hy, add_comm])
lemma F_dil {d : ℕ} (hd : 0 < d) {x y : ℝ} (hy : 0 < y) : F κ (act κ f (dg d 1)) (pt x y) = F κ f (pt (d * x) (d * y)) := by
  have h : 0 < d * y := by positivity
  rw [F_pt hy, F_pt h, act_dil κ f hd, Pi.smul_apply, dilateUpperHalfPlane, ofComplex_eq_pt (x := d * x) h (by rw [coe_pt hy]; push_cast; ring),
    Real.sqrt_mul (Nat.cast_nonneg d), ofReal_mul, mul_zpow, smul_eq_mul]
  ring
lemma F_fold {d : ℕ} (hd : 0 < d) (j : ℕ) {x y : ℝ} (hy : 0 < y) :
    F κ (act κ f (dg 1 d * up j)) (pt x y) = F κ f (pt (x / d + j / d) (y / d)) := by
  have h : 0 < y / d := by positivity
  rw [F_pt hy, F_pt h, act_diagMatrix_mul_upperUnipotent κ f hd, ofComplex_eq_pt (x := x / d + j / d) h (by rw [coe_pt hy]; push_cast; ring),
    Real.sqrt_div hy.le, ofReal_div, div_zpow, zpow_neg]
  ring

lemma shift (H : Expands κ f c) (x : ℚ) : Expands κ (act κ f (up x)) fun n => ex (n * x) * c n := by
  obtain ⟨h0, ⟨C, h1⟩, h2⟩ := expands_iff.1 H
  refine expands_iff.2 ⟨by simp [h0], ⟨C, by simpa [norm_ex] using h1⟩, fun u y hy => ?_⟩
  rw [F_pt hy, act_up, vadd_pt, ← F_pt hy]
  convert h2 (x + u) y hy using 2 with n
  rw [mul_add, ex_add]; ring
lemma conj_ex (x : ℝ) : conj (ex (-x)) = ex x := by simp [ex, ← exp_conj, map_ofNat]
lemma bar (H : Expands κ f c) : Expands κ (act κ f (dg (-1) 1)) (star c) := by
  obtain ⟨h0, ⟨C, h1⟩, h2⟩ := expands_iff.1 H
  refine expands_iff.2 ⟨by simp [h0], ⟨C, by simpa using h1⟩, fun u y hy => ?_⟩
  have := (h2 (-u) y hy).star
  rw [F_pt hy] at this ⊢
  simpa [act_J, J_pt hy, conj_ex] using this
lemma flip {t : ℝ} (H : Expands (.maass t) f c) : Expands (.maass t) ((ArchimedeanType.maass t).refl f) fun n => c (-n) := by
  obtain ⟨h0, ⟨C, h1⟩, h2⟩ := expands_iff.1 H
  refine expands_iff.2 ⟨by simp [h0], ⟨C, fun n => h1 _⟩, fun u y hy => ?_⟩
  have := (Equiv.neg ℤ).hasSum_iff.2 (h2 (-u) y hy)
  rw [F_pt hy] at this ⊢
  simpa [ArchimedeanType.refl, J_pt hy, Function.comp_def] using this

lemma dilate (H : Expands κ f c) {d : ℕ} (hd : 0 < d) : Expands κ (act κ f (dg d 1)) fun n => if (d : ℤ) ∣ n then c (n / d) else 0 := by
  obtain ⟨h0, ⟨C, h1⟩, h2⟩ := expands_iff.1 H
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  refine expands_iff.2 ⟨by simp [h0], ⟨C, fun n => ?_⟩, fun u y hy => ?_⟩
  · split_ifs; exacts [h1 _, h0 ▸ h1 0]
  rw [F_dil hd hy, ← (mul_right_injective₀ hd').hasSum_iff]
  · convert h2 (d * u) (d * y) (by positivity) using 2 with n
    simp [Int.mul_ediv_cancel_left _ hd', abs_mul, mul_assoc, mul_left_comm (d : ℝ)]
  · intro n hn
    simp [show ¬(d : ℤ) ∣ n from fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩]

lemma sum_ex {d : ℕ} (hd : 0 < d) (n : ℤ) : ∑ j ∈ Finset.range d, ex (n * ((j : ℝ) / d)) = if (d : ℤ) ∣ n then d else 0 := by
  have e (j : ℕ) : ex (n * ((j : ℝ) / d)) = ex (n / d) ^ j := by
    rw [ex, ex, ← exp_nat_mul]; congr 1; push_cast; ring
  simp only [e]
  split_ifs with h
  · simp [(ex_div_eq_one hd.ne').2 h]
  · rw [geom_sum_eq (mt (ex_div_eq_one hd.ne').1 h), ← e, div_self (by positivity), ex_eq_one.2 ⟨n, mul_one _⟩]; simp
lemma fold (H : Expands κ f c) {d : ℕ} (hd : 0 < d) : Expands κ (∑ j ∈ .range d, act κ f (dg 1 d * up j)) fun n => d * c (d * n) := by
  obtain ⟨h0, ⟨C, h1⟩, h2⟩ := expands_iff.1 H
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd'' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine expands_iff.2 ⟨by simp [h0], ⟨d * C, fun n => by simpa using mul_le_mul_of_nonneg_left (h1 _) (Nat.cast_nonneg d)⟩, fun u y hy => ?_⟩
  have := hasSum_sum fun (j : ℕ) (_ : j ∈ Finset.range d) => h2 (u / d + j / d) (y / d) (by positivity)
  simp only [mul_add, ex_add, ← mul_assoc _ (ex _), ← Finset.mul_sum, sum_ex hd, ← F_fold hd _ hy] at this
  rw [← (mul_right_injective₀ hd').hasSum_iff] at this
  · convert this using 1
    · ext n
      have e (a b : ℝ) : d * a * (b / d) = a * b := by field_simp
      simp [abs_mul, e]; ring
    · simp [F, Finset.mul_sum]
  · intro n hn
    simp [show ¬(d : ℤ) ∣ n from fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩]

end GeneralLinearForms.ClassicalNewforms.Four
