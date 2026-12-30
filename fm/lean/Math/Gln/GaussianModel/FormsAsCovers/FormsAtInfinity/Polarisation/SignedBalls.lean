import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.PositiveDefinite

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open MeasureTheory Set Filter Real FormsAsCovers.Infinity.Unit
open scoped RealInnerProductSpace ComplexConjugate

variable {n : ℕ} {Ω : Type} [MeasureSpace Ω]

structure Spec (Θ : Ω → Atom n →+ ℝ) (f : Atom n → ℝ) (m : ℝ) (Z : Ω → ℂ) : Prop where
  sum : HasSum f m
  int (s) : Integrable fun w => expMulI (Θ w s) * Z w
  eq (s) : (f s : ℂ) = ∫ w, expMulI (Θ w s) * Z w

namespace Spec

variable {Θ : Ω → Atom n →+ ℝ} {f g : Atom n → ℝ} {m m' : ℝ} {Z Z' : Ω → ℂ}

theorem add (h : Spec Θ f m Z) (k : Spec Θ g m' Z') : Spec Θ (fun s => f s + g s) (m + m') fun w => Z w + Z' w :=
  ⟨h.sum.add k.sum, fun s => by simpa only [mul_add] using (h.int s).fun_add (k.int s), fun s => by
    simp only [mul_add, integral_add (h.int s) (k.int s), Complex.ofReal_add, h.eq, k.eq]⟩

theorem mul (h : Spec Θ f m Z) (c : ℝ) : Spec Θ (fun s => c * f s) (c * m) fun w => c * Z w :=
  ⟨h.sum.mul_left c, fun s => by simpa only [mul_left_comm] using (h.int s).const_mul c, fun s => by
    simp only [mul_left_comm _ (c : ℂ), integral_const_mul, Complex.ofReal_mul, h.eq]⟩

theorem shift (h : Spec Θ f m Z) (e) : Spec Θ (fun s => f (s + e)) m fun w => expMulI (Θ w e) * Z w :=
  ⟨(Equiv.addRight e).hasSum_iff.2 h.sum, fun s => by simpa [expMulI_add, mul_assoc] using h.int (s + e),
    fun s => by simpa [expMulI_add, mul_assoc] using h.eq (s + e)⟩

theorem nonneg (h : Spec Θ f m Z) (p : ∀ w, 0 ≤ (Z w).re) : 0 ≤ m := by
  rw [← h.sum.tsum_eq]
  refine fejer fun A => ?_
  have i := integrable_finsetSum (A ×ˢ A) fun z _ => h.int (z.1 - z.2)
  have e : ((∑ z ∈ A ×ˢ A, f (z.1 - z.2) : ℝ) : ℂ) = ∫ w, ∑ z ∈ A ×ˢ A, expMulI (Θ w (z.1 - z.2)) * Z w := by
    rw [integral_finsetSum _ fun z _ => h.int _]; simp only [Complex.ofReal_sum, h.eq]
  rw [← Finset.sum_product', ← Complex.ofReal_re (∑ _ ∈ _, _), e]
  refine le_of_le_of_eq (integral_nonneg fun w => ?_) (integral_re i)
  have c (a b : ℝ) : expMulI (a - b) = expMulI a * conj (expMulI b) := by
    simp [expMulI, ← Complex.exp_conj, ← Complex.exp_add, sub_mul]; rfl
  simp only [← Finset.sum_mul, Finset.sum_product, map_sub, c, ← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj]
  simpa using mul_nonneg (Complex.normSq_nonneg _) (p w)

theorem nonpos (h : Spec Θ f m Z) (k : Spec Θ g m' Z') (e) (l : ∀ w, (Z w).re ≤ (2 - 2 * cos (Θ w e)) * (Z' w).re) : m ≤ 0 := by
  have := ((k.mul 2).add ((((k.shift e).add (k.shift (-e))).add h).mul (-1))).nonneg fun w => by
    have := l w
    simp only [expMulI, map_neg, Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
      Complex.ofReal_im, cos_neg, sin_neg]
    linarith
  linarith

end Spec

def signed (k : Atom n →+ ℤ) (g : Atom n →+ Vec n) (α : Atom n →+ ℂ) (c : ℝ) (φ : Vec n → ℝ) (v : Vec n) (a : ℂ) (P : Vec n) (s : Atom n) : ℝ :=
  cos (k s * π) * (gauss (c • (a + α s)) * blur φ (v + g s) P)

def turn (k : Atom n →+ ℤ) (g : Atom n →+ Vec n) (α : Atom n →+ ℂ) (w : FrequencySpace n × ℂ) : Atom n →+ ℝ :=
  .mk' (fun s => k s * π + angle w.1 (g s) + ⟪(2 * π) • α s, w.2⟫) fun _ _ => by
    simp only [map_add, smul_add, inner_add_left, Int.cast_add]; ring

variable {k : Atom n →+ ℤ} {g : Atom n →+ Vec n} {α : Atom n →+ ℂ} {φ ψ β : Vec n → ℝ} {v P : Vec n} {a : ℂ} {F : FrequencySpace n → ℂ} {m : ℝ}

theorem spec_signed {c : ℝ} (p : 0 < c) (h : HasSpectrum φ F) (s : HasSum (signed k g α c φ v a P) m) :
    Spec (turn k g α) (signed k g α c φ v a P) m fun w =>
      (gaussianFactor₂ w.1 P * ((c ^ 2)⁻¹ * gauss (c⁻¹ • w.2)) : ℝ) * (expMulI (angle w.1 v + ⟪(2 * π) • a, w.2⟫) * F w.1) := by
  let G (b ζ : ℂ) : ℂ := ((c ^ 2)⁻¹ : ℝ) * (gauss (c⁻¹ • ζ) * expMulI ⟪(2 * π) • c • b, c⁻¹ • ζ⟫)
  have i (b) : Integrable (G b) :=
    ((integrable_gauss.ofReal.mul_bdd (g := fun ζ => expMulI ⟪(2 * π) • c • b, ζ⟫) (c := 1) (by fun_prop) (by simp [-Complex.inner])).comp_smul
      (inv_ne_zero p.ne')).const_mul _
  have j (b) : ∫ ζ, G b ζ = gauss (c • b) := by
    have e (w : ℂ) : ∫ ζ, gauss ζ * expMulI ⟪(2 * π) • w, ζ⟫ = gauss w := by
      rw [integral_gauss_mul_wave_eq_exp, gauss, norm_smul, Real.norm_of_nonneg (by positivity)]; congr 2; field_simp; ring
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun ζ => gauss ζ * expMulI ⟪(2 * π) • c • b, ζ⟫) p.le, e]
    simp [p.ne']
  have e (s) (w : FrequencySpace n × ℂ) : expMulI (turn k g α w s) * ((gaussianFactor₂ w.1 P * ((c ^ 2)⁻¹ * gauss (c⁻¹ • w.2)) : ℝ) *
      (expMulI (angle w.1 v + ⟪(2 * π) • a, w.2⟫) * F w.1)) = expMulI (k s * π) * (expMulI (angle w.1 (v + g s)) * (gaussianFactor₂ w.1 P * F w.1) * G (a + α s) w.2) := by
    have : ⟪(2 * π) • c • (a + α s), c⁻¹ • w.2⟫ = ⟪(2 * π) • a, w.2⟫ + ⟪(2 * π) • α s, w.2⟫ := by
      simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left]; field_simp
    simp only [G, this, turn, AddMonoidHom.mk'_apply, map_add, expMulI_add, Complex.ofReal_mul]; ring
  refine ⟨s, fun s => ?_, fun s => ?_⟩ <;> simp only [e]
  · exact (((h.blur P).int _).mul_prod (i _)).const_mul _
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul (fun ξ => expMulI (angle ξ (v + g s)) * (gaussianFactor₂ ξ P * F ξ)), j, ← (h.blur P).eq]
  simp only [signed, expMulI, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, sin_int_mul_pi, Complex.ofReal_mul (cos _),
    Complex.ofReal_mul (gauss _), Complex.ofReal_zero]
  ring

theorem chord_le (x δ : ℝ) (N : ℕ) : (2 + 2 * cos x) ^ (N + 1) ≤ 4 ^ (N + 1) * (2 + 2 * cos (x + δ)) + (4 * δ ^ 2) ^ (N + 1) := by
  have z (x) : 0 ≤ 2 + 2 * cos x := by linarith [neg_one_le_cos x]
  have h (x) : 2 + 2 * cos x = 4 * cos (x / 2) ^ 2 := by rw [cos_sq]; ring_nf
  have l : 2 + 2 * cos x ≤ 2 * (2 + 2 * cos (x + δ)) + 2 * δ ^ 2 := by
    rw [h, h]
    nlinarith [sq_le_sq.2 (abs_cos_sub_cos_le (x / 2) ((x + δ) / 2)), sq_nonneg (cos (x / 2) - 2 * cos ((x + δ) / 2))]
  have := z x; have := z (x + δ)
  obtain b | b := le_total (δ ^ 2) (2 + 2 * cos (x + δ))
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [pow_succ, pow_succ, mul_assoc]; gcongr <;> linarith [cos_le_one x]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    gcongr; linarith

theorem exists_mass_sub_le_pow_mul (N : ℕ) : ∃ C ≥ 0, ∀ {k : Atom n →+ ℤ} {g α φ ψ β v a P F} {A B : FrequencySpace n → ℝ} {e ε} {c : ℂ} {η m₁ m₂ m₃ : ℝ},
    HasSpectrum φ F → HasSpectrum ψ (A ·) → HasSpectrum β (B ·) → (∀ ξ, 0 ≤ B ξ) →
    (∀ ξ, ‖F ξ‖ - A ξ ≤ (2 + 2 * cos (angle ξ ε)) ^ (N + 1) * B ξ) → Odd (k e) → g e = c • P + ε → ‖c‖ ≤ η → ‖α e‖ ≤ η →
    HasSum (signed k g α 1 φ v a P) m₁ → HasSum (signed k g α 1 ψ 0 0 P) m₂ → HasSum (signed k g α 2 β 0 0 ((2⁻¹ : ℝ) • P)) m₃ →
    m₁ - m₂ ≤ C * (η ^ 2) ^ (N + 1) * m₃ := by
  refine ⟨4 * (4 * (20 * π)) ^ (N + 1) * (N + 1).factorial, by positivity, ?_⟩
  intro k g α φ ψ β v a P F A B e ε c η m₁ m₂ m₃ hφ hψ hβ B0 le odd ge hc hα s₁ s₂ s₃
  have t := spec_signed two_pos hβ s₃
  have := ((spec_signed one_pos hφ s₁).add (((spec_signed one_pos hψ s₂).add
    (t.mul (4 * (4 * (20 * π)) ^ (N + 1) * (N + 1).factorial * (η ^ 2) ^ (N + 1)))).mul (-1))).nonpos (t.mul (4 * 4 ^ (N + 1))) e ?_
  · linarith
  rintro ⟨ξ, ζ⟩
  simp only [Complex.add_re, Complex.re_ofReal_mul, map_zero, smul_zero, inner_zero_left, add_zero, expMulI_zero, one_mul, Complex.ofReal_re,
    one_pow, inv_one, one_smul]
  set X := 3 / 4 * ((angle ξ P ^ 2 + angle ξ (Complex.I • P) ^ 2) / (4 * π) + π * ‖ζ‖ ^ 2) with hX
  set W := gaussianFactor₂ ξ ((2⁻¹ : ℝ) • P) * gauss ((2⁻¹ : ℝ) • ζ) with hW
  have X0 : 0 ≤ X := by positivity
  have W0 : 0 < W := mul_pos (gaussian_factor_pos ..) (gauss_pos _)
  have eq : gaussianFactor₂ ξ P * gauss ζ = W * exp (-X) := by
    simp only [hW, hX, gaussianFactor₂, gauss, ← exp_add, smul_comm Complex.I (2⁻¹ : ℝ), map_smul, norm_smul, smul_eq_mul]
    congr 1; norm_num; ring
  let δ := angle ξ (c • P) + ⟪(2 * π) • α e, ζ⟫
  have cs : cos (turn k g α (ξ, ζ) e) = -cos (angle ξ ε + δ) := by
    obtain ⟨j, o⟩ := odd
    rw [← cos_add_pi, ← cos_add_int_mul_two_pi (_ + π) j]
    simp only [turn, AddMonoidHom.mk'_apply, ge, map_add, o, δ]; congr 1; push_cast; ring
  have small : δ ^ 2 ≤ 20 * π * η ^ 2 * X := by
    have p : angle ξ (c • P) = c.re * angle ξ P + c.im * angle ξ (Complex.I • P) := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]; congr 1; ext i
      simp [← mul_assoc, ← add_mul]
    have q : c.re ^ 2 + c.im ^ 2 ≤ η ^ 2 := le_of_eq_of_le (by rw [Complex.sq_norm, Complex.normSq_apply]; ring) (pow_le_pow_left₀ (norm_nonneg c) hc 2)
    have r : angle ξ (c • P) ^ 2 ≤ η ^ 2 * (angle ξ P ^ 2 + angle ξ (Complex.I • P) ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right q (by positivity))
      rw [p]; linarith [sq_nonneg (c.re * angle ξ (Complex.I • P) - c.im * angle ξ P)]
    have s : ⟪(2 * π) • α e, ζ⟫ ^ 2 ≤ (2 * π * η * ‖ζ‖) ^ 2 := by
      rw [← sq_abs]; gcongr
      refine (abs_real_inner_le_norm ..).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr
    have : 20 * π * η ^ 2 * X = 15 / 4 * (η ^ 2 * (angle ξ P ^ 2 + angle ξ (Complex.I • P) ^ 2) + (2 * π * η * ‖ζ‖) ^ 2) := by
      rw [hX]; field_simp; ring
    rw [this]
    linarith [sq_nonneg (angle ξ (c • P) - ⟪(2 * π) • α e, ζ⟫), sq_nonneg δ, show δ ^ 2 = (angle ξ (c • P) + ⟪(2 * π) • α e, ζ⟫) ^ 2 from rfl]
  have tiny : (4 * δ ^ 2) ^ (N + 1) * exp (-X) ≤ (4 * (20 * π)) ^ (N + 1) * (η ^ 2) ^ (N + 1) * (N + 1).factorial := calc
    _ ≤ (4 * (20 * π) * η ^ 2 * X) ^ (N + 1) * exp (-X) := by gcongr ?_ ^ _ * _; linarith
    _ ≤ _ := by
      rw [mul_pow, mul_pow, mul_assoc]; gcongr
      rw [exp_neg, mul_inv_le_iff₀ (exp_pos _), ← div_le_iff₀' (by positivity)]; exact pow_div_factorial_le_exp _ X0 _
  have z : 0 ≤ 2 + 2 * cos (angle ξ ε + δ) := by linarith [neg_one_le_cos (angle ξ ε + δ)]
  have key := mul_le_mul_of_nonneg_right (chord_le (angle ξ ε) δ N) (exp_pos (-X)).le
  rw [add_mul] at key
  have k₁ := mul_le_mul_of_nonneg_right (key.trans (add_le_add (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by linarith))) tiny))
    (mul_nonneg W0.le (B0 ξ))
  have k₂ := mul_le_mul_of_nonneg_left ((sub_le_sub_right ((Complex.re_le_norm (expMulI (angle ξ v + ⟪(2 * π) • a, ζ⟫) * F ξ)).trans_eq
    (by rw [norm_mul, norm_expMulI, one_mul])) _).trans (le ξ)) (mul_pos W0 (exp_pos (-X))).le
  rw [eq, cs, mul_left_comm (gaussianFactor₂ _ _), ← hW]
  linarith

end FormsAsCovers.Infinity.Polar
