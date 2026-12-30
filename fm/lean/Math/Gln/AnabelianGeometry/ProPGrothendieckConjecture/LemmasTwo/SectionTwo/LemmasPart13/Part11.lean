import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open Filter
variable {p : ℕ} [Fact p.Prime]
theorem isAdditiveSmallNearOne_of_continuousAt {κ : ℚ_[p] → ℤ_[p]} (hc : ContinuousAt κ 1) (hm : ∀ x ≠ 0, ∀ y ≠ 0, κ (x * y) = κ x + κ y) : isAdditiveSmallNearOne fun z : ℤ_[p] => κ z := by
  have κ1 : κ 1 = 0 := by
    have := hm 1 one_ne_zero 1 one_ne_zero
    rw [mul_one] at this
    exact left_eq_add.1 this
  refine ⟨fun x hx y hy => ?_, fun m => ?_⟩
  · simp only [PadicInt.coe_mul]
    exact hm _ (fun o => hx (Subtype.ext o)) _ fun o => hy (Subtype.ext o)
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 hc ((p : ℝ) ^ (-(m : ℤ) + 1)) (zpow_pos (zero_lt_one.trans p1) _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one δ0 (inv_lt_one_of_one_lt₀ p1)
  refine ⟨N, fun x hx => ?_⟩
  have nx : ‖x‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := (PadicInt.norm_le_pow_iff_mem_span_pow x N).2 (Ideal.mem_span_singleton.2 hx)
  have a := hδ (x := ((1 + x : ℤ_[p]) : ℚ_[p])) (by
    rw [dist_eq_norm, PadicInt.coe_add, PadicInt.coe_one, add_sub_cancel_left, ← PadicInt.norm_def]
    refine nx.trans_lt ?_
    rwa [zpow_neg, zpow_natCast, ← inv_pow])
  rw [κ1, dist_zero_right] at a
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).1 ((PadicInt.norm_le_pow_iff_norm_lt_pow_add_one _ _).2 a))
theorem weighted_character_sum_normal_form {κ : ℚ_[p] → ℤ_[p]} (hm : ∀ x ≠ 0, ∀ y ≠ 0, κ (x * y) = κ x + κ y) (α β : ℤ_[p]) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    (x : ℤ_[p]) * κ (x / (x + y)) + y * κ (y / (x + y)) + x * α + y * β = knF (fun z : ℤ_[p] => κ z) α β x y := by
  have dv : ∀ a b : ℚ_[p], a ≠ 0 → b ≠ 0 → κ (a / b) = κ a - κ b := fun a b ha hb => by
    have := hm (a / b) (div_ne_zero ha hb) b hb
    rw [div_mul_cancel₀ _ hb] at this
    exact eq_sub_of_add_eq this.symm
  have s : ((x : ℚ_[p]) + y) ≠ 0 := by exact_mod_cast hxy
  rw [dv _ _ (Int.cast_ne_zero.2 hx) s, dv _ _ (Int.cast_ne_zero.2 hy) s]
  simp only [knF, PadicInt.coe_add, PadicInt.coe_intCast]
  ring
theorem isUnit_and_sum_eq_pow_mul_unit {v c : ℕ} (v1 : 1 ≤ v) {a b : ℤ} (pa : ¬ (p : ℤ) ∣ a) (em : emultiplicity (p : ℤ) (a + b) = v) (vc : v < c) (t : ℤ) :
    IsUnit ((b : ℤ_[p]) + (p : ℤ_[p]) ^ c * t) ∧ ∃ m1 : ℤ_[p], IsUnit m1 ∧ (a : ℤ_[p]) + (b + (p : ℤ_[p]) ^ c * t) = (p : ℤ_[p]) ^ v * m1 := by
  obtain ⟨⟨m0, h0⟩, h1⟩ := emultiplicity_eq_coe.1 em
  have pm : ¬ (p : ℤ) ∣ m0 := fun ⟨r, hr⟩ => h1 ⟨r, by rw [h0, hr]; ring⟩
  have pb : ¬ (p : ℤ) ∣ b := fun o => pa ((dvd_add_left o).1 (h0 ▸ (dvd_pow_self _ (by omega)).mul_right _))
  obtain ⟨c1, rfl⟩ : ∃ c1, c = v + 1 + c1 := ⟨c - v - 1, by omega⟩
  have h0' : (a : ℤ_[p]) + b = (p : ℤ_[p]) ^ v * m0 := by exact_mod_cast h0
  exact ⟨padicInt_isUnit_add_pow_mul (padicInt_isUnit_iff_not_dvd.2 ((padicInt_dvd_intCast_iff b).not.2 pb)) (by omega) _, _, padicInt_isUnit_add_pow_mul (padicInt_isUnit_iff_not_dvd.2 ((padicInt_dvd_intCast_iff m0).not.2 pm)) (i := 1 + c1) (by omega) t, by linear_combination h0'⟩
theorem eventually_injective_second_variable {k : ℤ_[p] → ℤ_[p]} (H : isAdditiveSmallNearOne k) {α β : ℤ_[p]} {n : ℤ → ℤ → ℤ_[p]} (nf : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → n x y = knF k α β x y) {v c : ℕ} (v1 : 1 ≤ v) {a b : ℤ}
    (pa : ¬ (p : ℤ) ∣ a) (em : emultiplicity (p : ℤ) (a + b) = v) (vc : v < c) (fin : {t : ℤ | k ((b : ℤ_[p]) + (p : ℤ_[p]) ^ c * t) - k ((a : ℤ_[p]) + (b + (p : ℤ_[p]) ^ c * t)) + β = 0}.Finite) :
    ∀ᶠ t : ℤ in cofinite, ∀ᶠ c' in atTop, ∀ a' s s' : ℤ, n (a + p ^ c' * a') (b + p ^ c * t + p ^ c' * s) = n (a + p ^ c' * a') (b + p ^ c * t + p ^ c' * s') → s = s' := by
  filter_upwards [fin.eventually_cofinite_notMem] with t ht
  obtain ⟨uB, m1, um, e⟩ := isUnit_and_sum_eq_pow_mul_unit v1 pa em vc t
  obtain ⟨w, hw⟩ : ∃ w : ℕ, ¬ (p : ℤ_[p]) ^ w ∣ k ((b : ℤ_[p]) + (p : ℤ_[p]) ^ c * t) - k ((a : ℤ_[p]) + (b + (p : ℤ_[p]) ^ c * t)) + β := by
    by_contra o
    push Not at o
    exact ht (padicInt_eq_zero_of_forall_pow_dvd₁₃ o)
  refine eventually_atTop.2 ⟨2 * v + 2 + w, fun c' hc' a' s s' E => ?_⟩
  have X0 : a + (p : ℤ) ^ c' * a' ≠ 0 := fun o => pa ((dvd_add_left ((dvd_pow_self _ (by omega)).mul_right _)).1 (o ▸ dvd_zero _))
  have Y0 : ∀ s : ℤ, b + (p : ℤ) ^ c * t + (p : ℤ) ^ c' * s ≠ 0 := fun s o => (padicInt_isUnit_add_pow_mul uB (i := c') (by omega) (s : ℤ_[p])).ne_zero (by exact_mod_cast congrArg (Int.cast : ℤ → ℤ_[p]) o)
  have XY0 : ∀ s : ℤ, (a + (p : ℤ) ^ c' * a') + (b + (p : ℤ) ^ c * t + (p : ℤ) ^ c' * s) ≠ 0 := fun s o => by
    obtain ⟨d, rfl⟩ : ∃ d, c' = v + 1 + d := ⟨c' - v - 1, by omega⟩
    have o' := congrArg (Int.cast : ℤ → ℤ_[p]) o
    push_cast at o'
    exact mul_ne_zero (pow_ne_zero v PadicInt.prime_p.ne_zero) (padicInt_isUnit_add_pow_mul um (i := 1 + d) (by omega) ((a' : ℤ_[p]) + s)).ne_zero (by linear_combination o' - e)
  rw [nf _ _ X0 (Y0 s) (XY0 s), nf _ _ X0 (Y0 s') (XY0 s')] at E
  push_cast at E
  exact Int.cast_injective (eq_of_weighted_character_sum_eq H uB um e hw hc' a' s s' E)
end ProPGrothendieck.MotivicMarkedExtensions.G
