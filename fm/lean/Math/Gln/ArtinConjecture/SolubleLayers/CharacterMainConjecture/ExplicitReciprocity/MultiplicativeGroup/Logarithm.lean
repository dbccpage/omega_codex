import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.UniformisersDigits
open Filter Topology Finset
open scoped Nat
namespace ArtinSoluble.C.Rec.MultiplicativeGroup
variable {p : ℕ} [hp : Fact p.Prime] {ι X : Type} [Fintype ι] {D : Disc p ι X} {R : Subring ℂ_[p]} {t u v : ℂ_[p]} {a : ℕ → ℂ_[p]}

theorem summable_bound {r : ℝ} (h0 : 0 ≤ r) (h : r < 1) (M : ℝ) : Summable fun n : ℕ => (n + M) * r ^ n := by
  simpa [add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_of_nonneg h0])).add
    ((summable_geometric_of_lt_one h0 h).mul_left M)

theorem series_mem {M : ℝ} (ha : ∀ n, ‖a n‖ ≤ n + M) (hR : ∀ n, a n ∈ R) {f : X → ℂ_[p]} (hf : f ∈ D.holIn R) (h : ∀ x, ‖f x‖ < 1) :
    (fun x => ∑' n, a n * f x ^ n) ∈ D.holIn R := Disc.Approx.mem fun ρ hρ ε hε => by
  obtain ⟨B, hB, b⟩ := Disc.exists_bound_lt (Disc.mem_int.2 ⟨Disc.mem_hol hf, fun x => (h x).le⟩) (h D.nonempty.some) hρ
  have := tendstoUniformlyOn_tsum_nat (summable_bound (le_max_right B 0) (max_lt hB one_pos) M) (f := fun n x => a n * f x ^ n)
    (s := {x | D.rad x ≤ ρ}) fun n x hx => norm_mul_le_of_le (ha n) (by rw [norm_pow]; gcongr; exact le_max_of_le_left (b x hx))
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 this ε hε).exists
  exact ⟨∑ n ∈ range N, (fun _ => a n) * f ^ n, sum_mem fun n _ => mul_mem (Disc.const_mem (hR n)) (pow_mem hf n),
    fun x hx => by simpa [dist_eq_norm] using (hN x hx).le⟩

theorem binom (u : ℂ_[p]) (m : ℕ) : u ^ m - 1 = (∑' n, (m.choose (n + 1) : ℂ_[p]) * (u - 1) ^ n) * (u - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by ring⟩
  rw [tsum_eq_sum (s := range m) fun n hn => by simp [Nat.choose_eq_zero_of_lt (show m < n + 1 by simp at hn; omega)],
    add_pow, sum_range_succ', sum_mul]
  simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  exact sum_congr rfl fun _ _ => by ring

theorem norm_inv_le (n : ℕ) : ‖(n + 1 : ℂ_[p])‖⁻¹ ≤ n + 1 := by
  rw [← Nat.cast_add_one, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.succ_ne_zero),
    Padic.valuation_natCast, zpow_neg, inv_inv]
  exact_mod_cast Nat.le_of_dvd n.succ_pos pow_padicValNat_dvd

def lc (n : ℕ) : ℚ := (-1) ^ n / (n + 1)

theorem norm_lc (M n : ℕ) : ‖(lc (n + M) : ℂ_[p])‖ ≤ n + (M + 1) := by simpa [lc, add_assoc] using norm_inv_le (p := p) (n + M)

noncomputable def tail (M : ℕ) (t : ℂ_[p]) : ℂ_[p] := ∑' n, (lc (n + M) : ℂ_[p]) * t ^ n

theorem tail_succ (h : ‖t‖ < 1) (M : ℕ) : tail M t = lc M + tail (M + 1) t * t := by
  have : Summable fun n => (lc (n + M) : ℂ_[p]) * t ^ n :=
    (summable_bound (norm_nonneg t) h (M + 1)).of_norm_bounded fun n => norm_mul_le_of_le (norm_lc M n) (norm_pow _ _).le
  rw [tail, this.tsum_eq_zero_add, tail, ← tsum_mul_right]
  simp [pow_succ, mul_assoc, add_assoc, add_comm 1]

theorem tendsto_factorial : Tendsto (fun n : ℕ => (n ! : ℂ_[p])) atTop (𝓝 0) := Metric.tendsto_atTop.2 fun ε hε => by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (LF.norm_p_lt p ℂ_[p])
  refine ⟨p ^ k, fun n hn => lt_of_le_of_lt ?_ hk⟩
  obtain ⟨m, e⟩ := Nat.dvd_factorial (pow_pos hp.out.pos k) hn
  rw [dist_zero_right, e, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ m)

theorem tendsto_tail (h : ‖u - 1‖ < 1) : Tendsto (fun n : ℕ => (u ^ (n !) - 1) / (n ! : ℂ_[p])) atTop (𝓝 (tail 0 (u - 1) * (u - 1))) := by
  choose m hm using fun N : ℕ => Nat.exists_eq_add_one.2 N.factorial_pos
  have e (N n : ℕ) : ((N !).choose (n + 1) : ℂ_[p]) = N ! * ((m N).choose n / (n + 1)) := by
    rw [← mul_div_assoc, eq_div_iff (Nat.cast_add_one_ne_zero n), hm]; exact_mod_cast (Nat.add_one_mul_choose_eq _ _).symm
  have lim (n : ℕ) : Tendsto (fun N => ((m N).choose n : ℂ_[p])) atTop (𝓝 ((-1) ^ n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      convert (tendsto_factorial.mul (ih.div_const (n + 1))).sub ih using 2
      · rw [← e, hm, Nat.choose_succ_succ']; simp
      · ring
  refine ((tendsto_tsum_of_dominated_convergence (f := fun N n => ((m N).choose n : ℂ_[p]) / (n + 1) * (u - 1) ^ n)
    (summable_bound (norm_nonneg _) h 1) (fun n => ?_) (.of_forall fun N n => norm_mul_le_of_le ?_ (norm_pow _ _).le)).mul_const _).congr fun N => ?_
  · simpa [lc] using ((lim n).div_const (n + 1)).mul_const ((u - 1) ^ n)
  · grw [norm_div, IsUltrametricDist.norm_natCast_le_one, one_div, norm_inv_le]
  · simp only [binom u N !, e, mul_assoc, tsum_mul_left]
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 N.factorial_ne_zero)]

theorem padicLog_eq_tail_mul (h : ‖u - 1‖ < 1) : P.padicLogarithm u = tail 0 (u - 1) * (u - 1) := (tendsto_tail h).limUnder_eq

theorem padicLog_mul_of_norm_sub_one_lt (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) : P.padicLogarithm (u * v) = P.padicLogarithm u + P.padicLogarithm v := by
  have := ((tendsto_tail hu).add (tendsto_tail hv)).add (tendsto_factorial.mul ((tendsto_tail hu).mul (tendsto_tail hv)))
  rw [zero_mul, add_zero, ← padicLog_eq_tail_mul hu, ← padicLog_eq_tail_mul hv] at this
  refine (this.congr fun n => ?_).limUnder_eq
  have := (Nat.cast_ne_zero (R := ℂ_[p])).2 n.factorial_ne_zero
  field_simp; ring

theorem norm_one_add (h : ‖t‖ < 1) : ‖1 + t‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using h.ne'), norm_one, max_eq_left h.le]

theorem norm_padicLog_eq (h : ‖u - 1‖ ≤ 1 / 3) : ‖P.padicLogarithm u‖ = ‖u - 1‖ := by
  have h1 : ‖u - 1‖ < 1 := by linarith
  have : ‖tail 1 (u - 1)‖ ≤ 2 := IsUltrametricDist.norm_tsum_le_of_forall_le fun n => by
    grw [norm_mul, norm_lc, norm_pow, h]
    have := one_add_mul_le_pow (a := (2 : ℝ)) (by norm_num) n
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]; norm_num at this ⊢; linarith [n.cast_nonneg (α := ℝ)]
  rw [padicLog_eq_tail_mul h1, tail_succ h1, norm_mul, show (lc 0 : ℂ_[p]) = 1 by simp [lc], norm_one_add ((norm_mul_le_of_le this h).trans_lt (by norm_num)), one_mul]

open Polynomial in
theorem exp_log {A : Type} [CommRing A] [Algebra ℚ A] {t : A} (ht : IsNilpotent t) (s : ℕ → A)
    (hs : ∀ M, s M = algebraMap ℚ A (lc M) + s (M + 1) * t) : IsNilpotent.exp (s 0 * t) = 1 + t := by
  obtain ⟨M, hM⟩ := ht
  obtain ⟨L, l1, l2⟩ : ∃ L : ℚ[X], s 0 = aeval t L + s M * t ^ M ∧ (1 + .X) * derivative (L * .X) = 1 - (-.X) ^ M := by
    clear hM
    induction M with
    | zero => exact ⟨0, by simp⟩
    | succ M ih =>
      obtain ⟨L, a, b⟩ := ih
      refine ⟨L + .C (lc M) * .X ^ M, by rw [a, hs M]; simp; ring, ?_⟩
      rw [add_mul L, derivative_add, mul_add, b, mul_assoc, ← pow_succ, derivative_C_mul_X_pow, lc, Nat.cast_add_one,
        div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero M)]
      simp; ring
  let E (n : ℕ) : ℚ[X] := ∑ i ∈ range n, .C (i ! : ℚ)⁻¹ * (L * .X) ^ i
  have dE : derivative (E (M + 1)) = E M * derivative (L * .X) := by
    simp only [E, sum_range_succ', map_add, map_sum, derivative_C_mul, pow_zero, derivative_one, mul_zero, add_zero, sum_mul, derivative_pow_succ]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← C_add, ← C_mul, Nat.factorial_succ]; congr 3; push_cast; field_simp
  obtain ⟨F, hF⟩ : ∃ F, F = E (M + 1) - (1 + .X) := ⟨_, rfl⟩
  have ode : (.X : ℚ[X]) ^ M ∣ derivative F + .X * derivative F - F := ⟨-(-1) ^ M * E M - .C (M ! : ℚ)⁻¹ * L ^ M, by
    rw [hF, derivative_sub, dE, show E (M + 1) = E M + .C (M ! : ℚ)⁻¹ * (L * .X) ^ M by simp only [E, sum_range_succ], derivative_add, derivative_one, derivative_X]
    linear_combination E M * l2⟩
  obtain ⟨Q, hQ⟩ : (.X : ℚ[X]) ^ M ∣ F := X_pow_dvd_iff.2 fun n hn => by
    induction n with
    | zero => simp [hF, E, coeff_zero_eq_eval_zero, sum_range_succ', eval_finset_sum]
    | succ n ih =>
      have z := ih (by omega)
      have z' : (.X * derivative F).coeff n = 0 := by cases n <;> simp [coeff_derivative, z]
      simpa [z, z', coeff_derivative, Nat.cast_add_one_ne_zero] using X_pow_dvd_iff.1 ode n (by omega)
  rw [IsNilpotent.exp_eq_sum (k := M + 1) (by simp [mul_pow, pow_succ, hM])]
  simpa [hF, E, hM, l1, sub_eq_zero, Algebra.smul_def] using congrArg (aeval t) hQ

theorem dvd_iff (x : padicComplexIntegers₄ p) (n : ℕ) : (p : padicComplexIntegers₄ p) ^ n ∣ x ↔ ‖(x : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  constructor
  · rintro ⟨y, rfl⟩
    push_cast; rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) y.2
  · refine fun h => ⟨⟨x / p ^ n, by rw [mem_integers_iff_norm_le_one₅, norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity)⟩, Subtype.ext ?_⟩
    push_cast; rw [mul_div_cancel₀ _ (pow_ne_zero _ (LF.p_ne p _))]

theorem pow_near (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : ‖u - v‖ ≤ ‖(p : ℂ_[p])‖) (N : ℕ) : ‖u ^ p ^ N - v ^ p ^ N‖ ≤ ‖(p : ℂ_[p])‖ ^ N :=
  (dvd_iff _ N).1 ((pow_dvd_pow _ N.le_succ).trans (dvd_sub_pow_of_dvd_sub (a := (⟨u, hu⟩ : padicComplexIntegers₄ p)) (b := ⟨v, hv⟩)
    (by rw [← pow_one (p : padicComplexIntegers₄ p), dvd_iff, pow_one]; exact h) N))

theorem frob_near (hu : ‖u‖ ≤ 1) (N : ℕ) : ‖(u + 1) ^ p ^ N - (u ^ p ^ N + 1)‖ ≤ ‖(p : ℂ_[p])‖ := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (⟨u, hu⟩ : padicComplexIntegers₄ p) 1 N
  exact ((dvd_iff (((⟨u, hu⟩ : padicComplexIntegers₄ p) + 1) ^ p ^ N - (⟨u, hu⟩ ^ p ^ N + 1)) 1).1 ⟨⟨u, hu⟩ * r, by rw [e]; ring⟩).trans (pow_one _).le

theorem ppow_add (T : AddChar (PInvertedNaturals p) ℂ_[p]) (n N : ℕ) : T (ppow p (-(n + N : ℕ))) ^ p ^ N = T (ppow p (-n)) := by
  rw [← AddChar.map_nsmul_eq_pow]; congr 1; ext; rw [AddSubmonoidClass.coe_nsmul]
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp [ppow, zpow_add₀ this, this]

theorem ppow_nil : ppow p (-(0 : ℕ)) = 1 := by ext; simp [ppow]

structure Tilts (T : AddChar (PInvertedNaturals p) ℂ_[p]) (a : ℕ → ℂ_[p]) : Prop where
  le : ∀ n, ‖a n‖ ≤ 1
  near : ∀ n : ℕ, ‖T (ppow p (-n)) - a n‖ ≤ ‖(p : ℂ_[p])‖

variable {T T' : AddChar (PInvertedNaturals p) ℂ_[p]}

theorem tendsto_p : Tendsto (fun N : ℕ => ‖(p : ℂ_[p])‖ ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (LF.norm_p_lt p _)

theorem norm_le_of_near {r : ℝ} (h : ‖u - v‖ ≤ r) : ‖u‖ ≤ max r ‖v‖ := by
  simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max (u - v) v).trans (max_le_max_right _ h)

theorem Tilts.pow (h : Tilts T a) (n N : ℕ) : ‖T (ppow p (-n)) - a (n + N) ^ p ^ N‖ ≤ ‖(p : ℂ_[p])‖ ^ N :=
  ppow_add T n N ▸ pow_near ((norm_le_of_near (h.near _)).trans (max_le (LF.norm_p_lt p _).le (h.le _))) (h.le _) (h.near _) N

theorem Tilts.tendsto (h : Tilts T a) (n : ℕ) : Tendsto (fun N => a (n + N) ^ p ^ N) atTop (𝓝 (T (ppow p (-n)))) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => (norm_sub_rev _ _).trans_le (h.pow n N)) tendsto_p)

theorem exists_nsmul (e : PInvertedNaturals p) : ∃ n m : ℕ, e = m • ppow p (-n) := by
  obtain ⟨n, m, h⟩ := e.2
  exact ⟨n, m, by ext; rw [AddSubmonoidClass.coe_nsmul]; simp [ppow, ← h, hp.out.ne_zero]⟩

theorem Tilts.unique (h : Tilts T a) (h' : Tilts T' a) : T = T' := by
  ext e
  obtain ⟨n, m, rfl⟩ := exists_nsmul e
  simp only [AddChar.map_nsmul_eq_pow, tendsto_nhds_unique (h.tendsto n) (h'.tendsto n)]

theorem tilts_of_tendsto (le : ∀ n, ‖a n‖ ≤ 1) (h : ∀ n N, ‖a (n + N) ^ p ^ N - a n‖ ≤ ‖(p : ℂ_[p])‖)
    (l : ∀ n : ℕ, Tendsto (fun N => a (n + N) ^ p ^ N) atTop (𝓝 (T (ppow p (-n))))) : Tilts T a :=
  ⟨le, fun n => le_of_tendsto' ((l n).sub_const _).norm (h n)⟩

theorem exists_tilts (le : ∀ n, ‖a n‖ ≤ 1) (h : ∀ n N, ‖a (n + N) ^ p ^ N - a n‖ ≤ ‖(p : ℂ_[p])‖) : ∃ T, Tilts T a := by
  choose r hr using fun n => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun N => a (n + N) ^ p ^ N) _ 1 (LF.norm_p_lt p ℂ_[p]) fun N => by
    simpa only [dist_eq_norm', one_mul, ← pow_mul, ← pow_add, add_comm 1, add_assoc] using pow_near ((padicComplexIntegers₄ p).pow_mem (le _) _) (le _) (h (n + N) 1) N)
  obtain ⟨T, hT, -⟩ := existsUnique_addChar r fun n => tendsto_nhds_unique ((hr (n + 1)).pow p)
    (((hr n).comp (tendsto_add_atTop_nat 1)).congr fun N => by simp only [Function.comp, pow_succ, pow_mul, add_assoc, add_comm 1])
  exact ⟨T, tilts_of_tendsto le h fun n => hT n ▸ hr n⟩

end ArtinSoluble.C.Rec.MultiplicativeGroup
