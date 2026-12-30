import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreIsogenies.IsogenyPolynomialIdentity
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreIsogenies.PrimeOrderSubgroupSizes

open Complex Polynomial Finset
noncomputable section
namespace MumfordTateTateForms.LG.Sd
def vf {F : Type} [Field F] (t ω : F) : Fin 4 → F[X] :=
  ![1 - C ω * X, X + C (-(ω * t)), X - 1 + C (ω * (t - 1) / (1 - ω)), X - C t + C (ω * (t - t ^ 2) / (1 - ω * t))]
theorem veluFactor_map {F G : Type} [Field F] [Field G] (j : F →+* G) (t ω : F) (i) : (vf t ω i).map j = vf (j t) (j ω) i := by
  fin_cases i <;> simp [vf, -map_neg, -map_mul, -map_div₀] <;> simp
theorem veluFactor_congr_mod_maximal {p : ℕ} [Fact p.Prime] {t ω : ℂ_[p]} (g : Gd t) (a : ‖ω‖ < 1) (i) : PolynomialsCongruent (vf t ω i) (![1, X, X - 1, X - C t] i) := by
  have d : ∀ u v : ℂ_[p], ‖u‖ ≤ 1 → ‖v‖ < 1 → Sml (C (ω * u / (1 - v))) := fun u v k l => small_coeff_C_of_norm_lt_one (by
    rw [norm_div, n_one (x := 1 - v) (by simpa using l), div_one]; exact n_mul a k)
  fin_cases i
  · exact ⟨integral_polynomial_one, by simpa [vf] using (small_coeff_C_of_norm_lt_one (x := -ω) (by simpa using a)).mul integral_coeff_X⟩
  · exact ⟨integral_coeff_X, by simpa [vf] using small_coeff_C_of_norm_lt_one (x := -(ω * t)) (by rw [norm_neg]; exact n_mul a g.1.le)⟩
  · exact ⟨by simpa using integral_coeff_X_sub_C (p := p) (x := 1) (by simp), by simpa [vf] using d _ _ g.2.le a⟩
  · exact ⟨integral_coeff_X_sub_C g.1.le, by simpa [vf] using d _ _ (n_sub' g.1.le (n_pow g.1.le 2)) (n_mul a g.1.le)⟩
theorem veluFactor_eval_identity {t : ℂ} {v w : Fin 4 → ℂ} (n : v 0 ≠ 0) (ne : ∀ i, w i ≠ 0) (a : v 2 ^ 2 = v 1 ^ 2 - v 0 ^ 2) (b : v 3 ^ 2 = v 1 ^ 2 - t * v 0 ^ 2)
    (c : w 2 ^ 2 = w 1 ^ 2 - w 0 ^ 2) (d : w 3 ^ 2 = w 1 ^ 2 - t * w 0 ^ 2) (i) : fiT t ![0, 1, 1, 1] w i i ≠ 0 ∧
    ![-(w 0 / w 1) ^ 2, 1, 1, 1] i * fiT t v w i i = fiT t ![0, 1, 1, 1] w i i * (v 0 ^ 2 * (vf t ((w 0 / w 1) ^ 2) i).eval ((v 1 / v 0) ^ 2)) := by
  have n1 := ne 1
  have n2 := ne 2
  have n3 := ne 3
  have e2 : 1 - (w 0 / w 1) ^ 2 = (w 2 / w 1) ^ 2 := by field_simp; exact c.symm
  have e3 : 1 - (w 0 / w 1) ^ 2 * t = (w 3 / w 1) ^ 2 := by field_simp; linear_combination -d
  refine ⟨by fin_cases i <;> simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, ne], ?_⟩
  rw [vf, e2, e3]
  fin_cases i <;> simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> field_simp
  · ring
  · linear_combination w 2 ^ 2 * a
  · linear_combination w 3 ^ 2 * b
theorem fiT_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : R) (v w i i') : f (fiT t v w i i') = fiT (f t) (fun a => f (v a)) (fun a => f (w a)) i i' := by
  simp [fiT, sigmaMonomial, map_sigmaCoefficientMatrix]
theorem lifts_frobenius_map {p : ℕ} [Fact p.Prime] (j : ℂ →+* ℂ_[p]) {t t' μ κ ν : ℂ} {h : ℕ} {a b p₁ p₂ p₃ : ℂ[X]} (hp : p = 2 * h + 1) (g : Gd (j t)) (ha : a = C (ν ^ 2) * X * p₁ ^ 2)
    (cb : PolynomialsCongruent (b.map j) 1) (c1 : PolynomialsCongruent (p₁.map j) (X ^ h)) (c2 : PolynomialsCongruent (p₂.map j) ((X - 1) ^ h)) (c3 : PolynomialsCongruent (p₃.map j) ((X - C (j t)) ^ h))
    (e2 : a - b ^ 2 = C (ν ^ 2) * (X - 1) * p₂ ^ 2) (e3 : a - C t' * b ^ 2 = C (ν ^ 2) * (X - C t) * p₃ ^ 2)
    (d : derivative a * b - 2 * a * derivative b = C μ * (C (ν ^ 3) * (p₁ * p₂ * p₃)))
    (n : C (μ ^ 2) * a = (C (p : ℂ) * X - C (κ * μ)) * b ^ 2 - 4 * (X * (X - 1) * (X - C t)) * (derivative (derivative b) * b - derivative b ^ 2) -
      2 * derivative (X * (X - 1) * (X - C t)) * derivative b * b) :
    ‖j t' - j t ^ p‖ < 1 ∧ (∃ (ε : ℤˣ) (a b c : _), LiftsFrobenius (j t) (j t') (ε • j μ) (ε • j κ) a b c) ∧
      ∀ x u, ‖x‖ ≤ 1 → (b.map j).eval x ≠ 0 ∧ (u * (b.map j).eval x ^ 2 = (a.map j).eval x → ‖u - x ^ p‖ < 1) :=
  lifts_frobenius_of_polynomials (ν := j ν) hp g (by simp [ha]) cb c1 c2 c3 (by simpa using congrArg (map j) e2) (by simpa using congrArg (map j) e3)
    (by simpa using congrArg (map j) d) (by simpa [lq] using congrArg (map j) n)

theorem canonical_isogeny_of_moebius_velu (M : LegendreMoebiusStatement) (V : VeluIsogenyStatement) : CanonicalIsogenyLiftsFrobenius := fun q hq j g τ hτ q2 hg pg gd sm => by
  obtain ⟨h, hh⟩ := hq.out.odd_of_ne_two q2
  obtain ⟨m, pm, km⟩ := M.2.2.2.2.1 q g hq.out hg
  obtain ⟨hτ', -, -, -, dt, -⟩ := M.2.2.1 g (by rw [hg]; exact_mod_cast hq.out.pos) τ hτ
  have v := V h g m 1 τ hτ (.inr (hh ▸ ⟨hq.out, pm⟩)) (hh ▸ km) pg
  rw [← hh] at v
  have S := th_sig (τ := τ 0) hτ
  have S' := th_sig (τ := moebiusAction₄ g τ 0) hτ'
  simp only [tj] at gd ⊢
  generalize PeriodChangeMatrix g τ 0 0 = μ at *
  generalize PeriodChangeMatrix g τ 1 0 = κ at *
  have μ0 : μ ≠ 0 := fun k => hq.out.ne_zero (by rw [k, zero_mul, hg] at dt; exact_mod_cast dt.symm)
  obtain ⟨W, hW⟩ : ∃ W, W = fiW (thS (τ 0)) (fiL (thP (τ 0)) q m) (fiL (thE (τ 0)) q m) := ⟨_, rfl⟩
  replace v : Vel g 1 h τ _ _ μ κ fun k => W (k + 1) := (congrArg (Vel g 1 h τ _ _ μ κ) (funext₂ fun k i => hW ▸ raw_Y_nsmul_eq thFam q m (k + 1) i τ)).mp v
  have q1 : ∀ k, W k 2 ^ 2 = W k 1 ^ 2 - W k 0 ^ 2 := fun k => by simp only [hW, fiW, mul_pow, S.q1]; ring
  have q3 : ∀ k, W k 3 ^ 2 = W k 1 ^ 2 - thT (τ 0) * W k 0 ^ 2 := fun k => by simp only [hW, fiW, mul_pow, S.q2]; ring
  have A := (all_points_small_or_norm_eq (W := fun k i => j (W k i)) gd (fun a b i i' => by rw [← map_mul, hW, S.W_add, fiT_map]) (fun k => by simpa using congrArg j (q1 k))
    (fun k => by simpa using congrArg j (q3 k)) hq.out q2 (by simp [hW, fiW, S.s00]) (by simp [hW, fiW, S.o1])
    (fun a => funext fun i => by rw [hW, S.W_per hq.out.ne_zero]) fun a d => (map_ne_zero j).2 (hW ▸ S.W_ne hq.out ⟨h, hh⟩ pm d _)).resolve_right fun k => by
      have e := congrArg (fun x => ‖j x‖) (v.prd 1 2 3 (by decide))
      have d : ∀ a ∈ range h, ¬q ∣ a + 1 := fun a l => Nat.not_dvd_of_pos_of_lt a.succ_pos (by have := mem_range.1 l; omega)
      simp only [rt, Equiv.Perm.coe_one, id, Matrix.cons_val, sub_zero, mul_one, one_pow, one_mul, map_mul, map_pow, map_prod, norm_mul, norm_pow, norm_prod] at e
      rw [prod_congr rfl fun a l => by rw [k _ (d a l) 1, k _ (d a l) 2], prod_congr rfl (f := fun a => (‖j (W (a + 1) 3)‖ * _) ^ 4) fun a l => by rw [k _ (d a l) 3],
        mul_eq_right₀ (prod_ne_zero_iff.2 fun a l => by simpa using v.ne a (mem_range.1 l) 0)] at e
      exact sm.ne ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e)
  obtain ⟨f, hf⟩ : ∃ f : Fin 4 → ℂ[X], ∀ i, f i = ∏ k ∈ range h, vf (thT (τ 0)) ((W (k + 1) 0 / W (k + 1) 1) ^ 2) i := ⟨_, fun _ => rfl⟩
  have cg : ∀ i, PolynomialsCongruent ((f i).map j) (![1, X, X - 1, X - C (j (thT (τ 0)))] i ^ h) := fun i => by
    rw [hf, Polynomial.map_prod]
    refine PolynomialsCongruent.prod fun k _ => ?_
    rw [veluFactor_map]
    refine veluFactor_congr_mod_maximal gd ?_ i
    rw [map_pow, map_div₀, norm_pow, norm_div]
    exact pow_lt_one₀ (by positivity) ((div_lt_one ((norm_nonneg _).trans_lt (A _))).2 (A _)) two_ne_zero
  have E : ∀ z, thS (τ 0) 0 z ≠ 0 → ∀ i, (∏ k ∈ range h, ![-(W (k + 1) 0 / W (k + 1) 1) ^ 2, 1, 1, 1] i) * thS (moebiusAction₄ g τ 0) i (μ * z) =
      ![μ, 1, 1, 1] i * (exp (κ * μ / 2 * z ^ 2) * thS (τ 0) 0 z ^ (2 * h) * thS (τ 0) i z * (f i).eval (sx (thS (τ 0)) z)) := fun z n i => by
    have k := fun a (l : a ∈ range h) => veluFactor_eval_identity (v := (thS (τ 0) · z)) n (v.ne a (mem_range.1 l)) (S.q1 z) (S.q2 z) (q1 _) (q3 _) i
    have e := prod_congr rfl fun a l => (k a l).2
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, card_range, ← eval_prod, ← hf, ← pow_mul] at e
    refine mul_left_cancel₀ (prod_ne_zero_iff.2 fun a l => (k a l).1) ?_
    have e' := v.map i z
    rw [Equiv.Perm.coe_one, id] at e'
    rw [mul_left_comm, e', mul_left_comm, e, sx]; ring
  have b0 : f 0 ≠ 0 := fun k => by simpa [k] using (cg 0).ev (x := 0) (by simp)
  obtain ⟨c1, c2, c3, c4, c5⟩ := core S S' (μ := μ) (ν := (∏ k ∈ range h, -(W (k + 1) 0 / W (k + 1) 1) ^ 2) / μ) (β := κ * μ / 2) (m := 2 * h) (p₁ := f 1) (p₂ := f 2)
    (p₃ := f 3) b0 rfl fun z n => ⟨by rw [div_mul_eq_mul_div, div_eq_iff μ0, mul_comm _ μ]; exact E z n 0, by simpa using E z n 1, by simpa using E z n 2,
      by simpa using E z n 3⟩
  generalize (∏ k ∈ range h, -(W (k + 1) 0 / W (k + 1) 1) ^ 2) / μ = ν at *
  rw [← hh, show 2 * (κ * μ / 2) = κ * μ by ring] at c5
  obtain ⟨r1, r2, r3⟩ := lifts_frobenius_map j hh gd rfl (by simpa using cg 0) (cg 1) (cg 2) (cg 3) c2 c3 c4 c5
  refine ⟨r1, r2, fun z n k => ?_⟩
  obtain ⟨a, b⟩ := r3 _ (j (xc (moebiusAction₄ g τ) (μ * z))) k
  simp only [eval_map_apply] at a b
  obtain ⟨c, d⟩ := c1 z n ((map_ne_zero j).1 a)
  exact ⟨c, b (by rw [← map_pow, ← map_mul]; exact congrArg j d)⟩

end MumfordTateTateForms.LG.Sd
