import Gln.GaussianModel.AllRanks.SmallDirections.WeilDivisors
import Gln.GaussianModel.AllRanks.SmallDirections.BumpFunctions

namespace Grand.Scalar

open NumberField IsDedekindDomain Real Finset Weil Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K))

theorem abv_le_one {y : K} (h : IsIntegral ℤ y) : abv (.inr 𝔭) y ≤ 1 := 𝔭.adicAbv_coe_le_one _ (⟨y, h⟩ : 𝓞 K)

theorem abv_nat_eq_one {N : ℕ} (h : ¬char (.inr 𝔭) ∣ N) : abv (.inr 𝔭) (N : K) = 1 := (abv_nat_le 𝔭 N).eq_of_not_lt (abv_nat_lt_one.not.2 h)

def IntegralAt (y : F) (p : ℕ) : Prop := ∀ {K : Type} [Field K] [NumberField K] (ι : F →+* K) (𝔭), char (.inr 𝔭) = p → abv (.inr 𝔭) (ι y) ≤ 1

theorem eventually_integralAt (y : F) : ∀ᶠ p in atTop, IntegralAt y p := by
  obtain ⟨N, z, h⟩ := exists_denominator fun _ : Unit => y
  filter_upwards [eventually_gt_atTop N] with p l K _ _ ι 𝔭 e
  simpa [abv_nat_eq_one 𝔭 (e ▸ Nat.not_dvd_of_pos_of_lt z.bot_lt l)] using abv_le_one 𝔭 (map_isIntegral_int ι (h ()))

theorem exists_ne_logs_eq_of_sum_eq_zero {I : Type} [Fintype I] {y : I → K} (e : ∑ i, y i = 0) {l} (z : y l ≠ 0) :
    ∃ i j, i ≠ j ∧ y i ≠ 0 ∧ y j ≠ 0 ∧ logs (y i) (.inr 𝔭) = logs (y j) (.inr 𝔭) := by
  classical
  obtain ⟨i, top⟩ := have : Nonempty _ := ⟨l⟩; Finite.exists_max fun i => abv (.inr 𝔭) (y i)
  have big := ((abv (.inr 𝔭)).pos z).trans_le (top l)
  rw [← add_sum_erase _ _ (mem_univ i)] at e
  by_contra! h
  refine lt_irrefl _ ((mem_openBall (ultra 𝔭) big).1 ?_)
  exact Set.mem_of_eq_of_mem (eq_neg_of_add_eq_zero_left e) <| neg_mem <| sum_mem fun j m => (mem_openBall (ultra 𝔭) big).2 <| (top j).lt_of_ne fun k =>
    h j i (ne_of_mem_erase m) ((abv _).pos_iff.1 (big.trans_eq k.symm)) ((abv _).pos_iff.1 big) (congrArg log k)

theorem exists_logs_int {t : ℤ} (z : (t : K) ≠ 0) : ∃ b : ℕ, logs (t : K) (.inr 𝔭) = b * logs (char (.inr 𝔭) : K) (.inr 𝔭) := by
  obtain ⟨u, k, unit⟩ := (Int.finiteMultiplicity_iff (a := char (.inr 𝔭)).2 ⟨(char_prime 𝔭).ne_one, Int.cast_ne_zero.1 z⟩).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity _ t = b at k
  exact ⟨b, by simp [k, logs_apply, (abv_int_le 𝔭 u).antisymm (not_lt.1 (abv_int_lt_one.not.2 unit))]⟩

theorem exists_logs_subfield (ι : F →+* K) {y} (z : ι y ≠ 0) :
    ∃ b : ℤ, (Module.finrank ℚ F).factorial * logs (ι y) (.inr 𝔭) = b * logs (char (.inr 𝔭) : K) (.inr 𝔭) := by
  obtain ⟨t, e, l, ne⟩ := Fintype.not_linearIndependent_iff.1 fun h : LinearIndependent ℤ fun i : Fin (Module.finrank ℚ F + 1) => y ^ i.1 => by
    simpa using ((LinearIndependent.iff_fractionRing ℤ ℚ).1 h).fintype_card_le_finrank
  obtain ⟨i, j, ne, a, b, e⟩ := exists_ne_logs_eq_of_sum_eq_zero 𝔭 (y := fun i => t i * ι y ^ i.1) (by simpa using congrArg ι e) (mul_ne_zero (Int.cast_ne_zero.2 ne) (pow_ne_zero _ z))
  obtain ⟨u, hu⟩ := exists_logs_int 𝔭 (left_ne_zero_of_mul a)
  obtain ⟨w, hw⟩ := exists_logs_int 𝔭 (left_ne_zero_of_mul b)
  rw [logs_mul (left_ne_zero_of_mul a) (pow_ne_zero _ z), logs_mul (left_ne_zero_of_mul b) (pow_ne_zero _ z)] at e
  simp only [logs_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hu, hw] at e
  obtain ⟨c, d⟩ : (i - j : ℤ) ∣ (Module.finrank ℚ F).factorial := Int.dvd_natCast.2 (Nat.dvd_factorial (by omega) (by omega))
  refine ⟨c * (w - u), ?_⟩
  rw [← Int.cast_natCast, d]; push_cast; linear_combination c * e

theorem eq_zero_of_abv {k : ℕ} {ϱ : K} (root : ϱ ^ (k * (Module.finrank ℚ F).factorial) = char (.inr 𝔭)) {y : Fin k → K}
    (h : ∀ i, ∃ a, abv (.inr 𝔭) (y i) = abv (.inr 𝔭) ϱ ^ (k * a + i)) (ι : F →+* K) (t : Fin k → F) (e : ∑ i, ι (t i) * y i = 0) (l) : t l = 0 := by
  have pos : 0 < abv (.inr 𝔭) ϱ := (abv _).pos (ne_zero_pow (mul_ne_zero l.pos.ne' (Module.finrank ℚ F).factorial_ne_zero) (root ▸ NeZero.ne _))
  have ne := log_ne_zero_of_pos_of_ne_one pos fun e => (abv_nat_lt_one (𝔭 := 𝔭).2 dvd_rfl).ne (by simp [← root, e])
  have val {i} (z : ι (t i) * y i ≠ 0) : ∃ a : ℤ, logs (ι (t i) * y i) (.inr 𝔭) = (k * a + i : ℤ) * log (abv (.inr 𝔭) ϱ) := by
    obtain ⟨a, e⟩ := h i
    obtain ⟨b, f⟩ := exists_logs_subfield 𝔭 ι (left_ne_zero_of_mul z)
    refine ⟨b + a, mul_left_cancel₀ (Nat.cast_ne_zero.2 (Module.finrank ℚ F).factorial_ne_zero) ?_⟩
    rw [logs_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z), Finsupp.add_apply, mul_add, f, ← root]
    simp [logs_apply, e]; ring
  by_contra z
  obtain ⟨i, j, ij, a, b, e⟩ := exists_ne_logs_eq_of_sum_eq_zero 𝔭 e (mul_ne_zero ((map_ne_zero ι).2 z) ((h l).elim fun a e => (abv _).pos_iff.1 (e ▸ pow_pos pos _)))
  obtain ⟨a, u⟩ := val a
  obtain ⟨b, w⟩ := val b
  rw [u, w, mul_left_inj' ne, Int.cast_inj] at e
  have := Int.eq_zero_of_abs_lt_dvd (m := k) (x := i - j) ⟨b - a, by linarith⟩ (abs_lt.2 (by omega))
  omega

end Grand.Scalar
