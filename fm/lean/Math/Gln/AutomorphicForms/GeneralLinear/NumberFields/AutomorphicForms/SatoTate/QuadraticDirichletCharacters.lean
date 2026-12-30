import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas

noncomputable section
namespace GeneralLinearForms.Link.ST.QuadraticDirichletCharacters
open NumberField Ideal
open GaussianFoundations.Statement (Hecke)

theorem absNorm_span (n : ℕ) : absNorm (span {(n : 𝓞 ℚ)}) = n := by
  rw [absNorm_span_natCast, RingOfIntegers.rank]; simp

theorem span_absNorm {I : Ideal (𝓞 ℚ)} (h : I ≠ ⊥) : span {(absNorm I : 𝓞 ℚ)} = I := by
  obtain ⟨J, e⟩ := dvd_iff_le.2 ((span_singleton_le_iff_mem I).2 I.absNorm_mem)
  have := congr(absNorm $e)
  rw [absNorm_span, map_mul, left_eq_mul₀ (mt absNorm_eq_zero_iff.1 h), absNorm_eq_one_iff] at this
  rw [e, this, mul_top]

theorem coprime_iff {a b : ℕ} : IsCoprime (span {(a : 𝓞 ℚ)}) (span {(b : 𝓞 ℚ)}) ↔ a.Coprime b := by
  rw [isCoprime_span_singleton_iff]
  exact ⟨fun h => Nat.isCoprime_iff_coprime.1 (by simpa using h.map Rat.ringOfIntegersEquiv.toRingHom), fun h => h.cast⟩

theorem prime_iff {p : ℕ} : Prime (p : 𝓞 ℚ) ↔ p.Prime := by
  rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_natCast, Nat.prime_iff_prime_int]

theorem exists_place {p : ℕ} (h : p.Prime) : ∃ v : NumberFieldPrime ℚ, absNorm v.asIdeal = p :=
  ⟨⟨_, (span_singleton_prime (prime_iff.2 h).ne_zero).2 (prime_iff.2 h), by simpa using h.ne_zero⟩, absNorm_span p⟩

theorem absNorm_injective : Function.Injective fun v : NumberFieldPrime ℚ => absNorm v.asIdeal := fun v w (h : absNorm _ = absNorm _) =>
  IsDedekindDomain.HeightOneSpectrum.ext (by rw [← span_absNorm v.ne_bot, h, span_absNorm w.ne_bot])

variable (ψ : Hecke ℚ)

def c (a : ℕ) : ℂ := ψ.χ (span {(a : 𝓞 ℚ)})

theorem c_mul (a b : ℕ) : c ψ (a * b) = c ψ a * c ψ b := by rw [c, c, c, ← map_mul, span_singleton_mul_span_singleton, Nat.cast_mul]
theorem c_one : c ψ 1 = 1 := by rw [c, Nat.cast_one, span_singleton_one, ← one_eq_top, map_one]
theorem c_place (v : NumberFieldPrime ℚ) : c ψ (absNorm v.asIdeal) = ψ.χ v.asIdeal := by rw [c, span_absNorm v.ne_bot]
theorem c_zero {a : ℕ} (h : ¬a.Coprime (absNorm ψ.𝔪)) : c ψ a = 0 := ψ.eq_zero _ (by rwa [← span_absNorm ψ.ne_bot, coprime_iff])

theorem c_principal {a : ℕ} (p : 0 < a) (h : (a : ZMod (absNorm ψ.𝔪)) = 1) : c ψ a = Complex.exp ((Real.log a * ψ.t default : ℝ) * .I) := by
  have n : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  have d : absNorm ψ.𝔪 ∣ a - 1 := (Nat.modEq_iff_dvd' p).1 ((ZMod.natCast_eq_natCast_iff ..).1 (by simpa using h.symm))
  rw [c, ψ.principal a (Nat.cast_ne_zero.2 p.ne') (by
    rw [← span_absNorm ψ.ne_bot, mem_span_singleton, ← Nat.cast_pred p]; exact Nat.cast_dvd_cast d), Fintype.prod_unique]
  simp [n, Complex.cpow_def_of_ne_zero, mul_assoc]

theorem t_eq_zero (h : ∀ᶠ v : NumberFieldPrime ℚ in Filter.cofinite, ψ.χ v.asIdeal ^ 2 = 1) : ψ.t default = 0 := by
  classical
  obtain ⟨M, pos, dvd, all⟩ : ∃ M : ℕ, 0 < M ∧ absNorm ψ.𝔪 ∣ M ∧ ∀ v : NumberFieldPrime ℚ, ¬absNorm v.asIdeal ∣ M → ψ.χ v.asIdeal ^ 2 = 1 :=
    ⟨absNorm ψ.𝔪 * ∏ v ∈ (Filter.eventually_cofinite.1 h).toFinset, absNorm v.asIdeal,
      Nat.pos_of_ne_zero (mul_ne_zero (mt absNorm_eq_zero_iff.1 ψ.ne_bot) (Finset.prod_ne_zero_iff.2 fun v _ => mt absNorm_eq_zero_iff.1 v.ne_bot)),
      dvd_mul_right .., fun v n => by_contra fun e => n ((Finset.dvd_prod_of_mem _ ((Set.Finite.mem_toFinset _).2 e)).mul_left _)⟩
  have sq (a : ℕ) : a ≠ 0 → a.Coprime M → c ψ a ^ 2 = 1 := by
    induction a using induction_on_primes with
    | zero => simp
    | one => simp [c_one]
    | prime_mul p a P ih =>
      intro n k
      obtain ⟨v, rfl⟩ := exists_place P
      rw [c_mul, mul_pow, ih (right_ne_zero_of_mul n) k.coprime_mul_left, c_place, all v (P.coprime_iff_not_dvd.1 k.coprime_mul_right), one_mul]
  have int (k : ℕ) : ∃ n : ℤ, Real.log (1 + k * M) * ψ.t default = n * Real.pi := by
    have := sq (1 + k * M) (by omega) (by simp)
    rw [c_principal ψ (by omega) (by simp [(ZMod.natCast_eq_zero_iff ..).2 dvd]), ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at this
    obtain ⟨n, e⟩ := this
    have := congrArg Complex.im e
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at this
    simp at this
    exact ⟨n, by linarith⟩
  generalize ψ.t default = t at int
  obtain ⟨k, big⟩ := exists_nat_gt |t|
  obtain ⟨n, e⟩ := int k
  obtain ⟨n', e'⟩ := int (k + 1)
  have m : (0 : ℝ) < M := mod_cast pos
  have p : (0 : ℝ) < 1 + k * M := by positivity
  push_cast at e'
  have lt : 0 < Real.log (1 + (k + 1) * M) - Real.log (1 + k * M) := sub_pos.2 (Real.log_lt_log p (by linarith))
  have le : Real.log (1 + (k + 1) * M) - Real.log (1 + k * M) ≤ M / (1 + k * M) := by
    rw [← Real.log_div (by positivity) p.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
  have d : (Real.log (1 + (k + 1) * M) - Real.log (1 + k * M)) * t = (n' - n : ℤ) * Real.pi := by push_cast; linarith
  generalize Real.log (1 + (k + 1) * M) - Real.log (1 + k * M) = x at lt le d
  generalize n' - n = j at d
  rw [le_div_iff₀ p] at le
  have small : x * k < 1 := lt_of_mul_lt_mul_right (by nlinarith) m.le
  have a := congr(|$d|)
  rw [abs_mul, abs_mul, abs_of_pos lt, abs_of_pos Real.pi_pos] at a
  have : |(j : ℝ)| < 1 := by nlinarith [Real.pi_gt_three, abs_nonneg (j : ℝ)]
  obtain rfl : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  simpa [lt.ne'] using d

end QuadraticDirichletCharacters

open QuadraticDirichletCharacters in
theorem st_dir : St_dir := by
  intro ψ h
  have m : ψ.𝔪.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 ψ.ne_bot
  have := NeZero.mk m
  have one {a : ℕ} (p : 0 < a) (e : (a : ZMod ψ.𝔪.absNorm) = 1) : c ψ a = 1 := by simp [c_principal ψ p e, t_eq_zero ψ h]
  have pos (x : ZMod ψ.𝔪.absNorm) : 0 < x.val + ψ.𝔪.absNorm := by omega
  have key {a b : ℕ} (p : 0 < a) (q : 0 < b) (e : (a : ZMod ψ.𝔪.absNorm) = b) : c ψ a = c ψ b := by
    by_cases u : IsUnit (a : ZMod ψ.𝔪.absNorm)
    · obtain ⟨x, k⟩ := u.exists_right_inv
      have A := one (mul_pos p (pos x)) (by simpa using k)
      have B := one (mul_pos q (pos x)) (by simpa [e] using k)
      rw [c_mul] at A B
      exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one A) (A.trans B.symm)
    · rw [c_zero ψ (mt (ZMod.isUnit_iff_coprime ..).2 u), c_zero ψ (mt (ZMod.isUnit_iff_coprime ..).2 (e ▸ u))]
  refine ⟨⟨⟨⟨fun x => c ψ (x.val + ψ.𝔪.absNorm), one (pos _) (by simp)⟩, fun x y => ?_⟩, fun x u => ?_⟩, fun v => ?_⟩
  · exact (key (pos _) (mul_pos (pos x) (pos y)) (by simp)).trans (c_mul ..)
  · exact c_zero ψ (mt (ZMod.isUnit_iff_coprime ..).2 (by simpa using u))
  · exact (key (pos _) (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)) (by simp)).trans (c_place ψ v)

end GeneralLinearForms.Link.ST
