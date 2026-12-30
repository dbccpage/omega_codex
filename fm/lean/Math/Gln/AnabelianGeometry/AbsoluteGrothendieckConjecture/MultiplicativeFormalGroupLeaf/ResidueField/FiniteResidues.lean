import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ResidueField.HenselLifting

noncomputable section

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

section General

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem frobenius_norm_sub_one_lt_one_of_pow_prime {q : ℕ} (hq : q.Prime) (hq1 : ‖(q : F)‖ < 1) {x : F} (hx : ‖x‖ ≤ 1)
    (h : ‖x ^ q - 1‖ < 1) : ‖x - 1‖ < 1 := by
  obtain ⟨S, hS, e⟩ : ∃ S : F, ‖S‖ ≤ 1 ∧ (x + -1) ^ q = x ^ q + (-1) ^ q + q * S := by
    refine ⟨_, ?_, add_pow_prime_eq' hq x (-1)⟩
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one F _)
  have hc : ‖(1 : F) + (-1) ^ q‖ < 1 := by
    rcases hq.eq_two_or_odd' with rfl | hodd
    · have h2 : (1 : F) + (-1) ^ 2 = ((2 : ℕ) : F) := by norm_num
      rw [h2]; exact hq1
    · rw [hodd.neg_one_pow]; simp
  have e2 : (x - 1) ^ q = (x ^ q - 1) + (1 + (-1) ^ q) + q * S := by
    rw [sub_eq_add_neg x 1, e]; ring
  have hn : ‖(x - 1) ^ q‖ < 1 := by
    rw [e2]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt
      (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h hc)) ?_)
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hS) hq1
  rw [norm_pow] at hn
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hq.ne_zero).1 hn

theorem frobenius_norm_sub_one_lt_one_of_pow_prime_pow₄ {q : ℕ} (hq : q.Prime) (hq1 : ‖(q : F)‖ < 1) (n : ℕ) {x : F}
    (hx : ‖x‖ ≤ 1) (h : ‖x ^ (q ^ n) - 1‖ < 1) : ‖x - 1‖ < 1 := by
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih =>
    have hx' : ‖x ^ (q ^ n)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    rw [pow_succ, pow_mul] at h
    exact ih hx (frobenius_norm_sub_one_lt_one_of_pow_prime hq hq1 hx' h)

end General

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem residuesInFiniteFields_holds : residuesInFiniteFields p := by
  intro z hz
  have hnq : ∀ a : ℚ_[p], ‖algebraMap ℚ_[p] (PadicAlgCl p) a‖ = ‖a‖ :=
    fun a => PadicAlgCl.norm_extends p a
  have halg : IsIntegral ℚ_[p] z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have hfm : (minpoly ℚ_[p] z).Monic := minpoly.monic halg
  have hcoef : ∀ n, ‖(minpoly ℚ_[p] z).coeff n‖ ≤ 1 := by
    refine (spectralValue_le_one_iff hfm).1 ?_
    have h1 : spectralNorm ℚ_[p] (PadicAlgCl p) z = ‖z‖ := PadicAlgCl.spectralNorm_eq p z
    rw [spectralNorm] at h1
    rw [h1, hz]
  have hd : 0 < (minpoly ℚ_[p] z).natDegree := minpoly.natDegree_pos halg
  obtain ⟨e, he⟩ : ∃ e, (minpoly ℚ_[p] z).natDegree = e + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
  have hroot : z ^ (e + 1) = -∑ i ∈ Finset.range (e + 1),
      algebraMap ℚ_[p] (PadicAlgCl p) ((minpoly ℚ_[p] z).coeff i) * z ^ i := by
    have h0 := minpoly.aeval ℚ_[p] z
    rw [hfm.as_sum, he] at h0
    simp only [map_add, map_sum, map_mul, aeval_X_pow, aeval_C] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hrep : ∀ k : ℕ, ∃ c : ℕ → ℚ_[p], (∀ i, ‖c i‖ ≤ 1) ∧
      z ^ k = ∑ i ∈ Finset.range (e + 1), algebraMap ℚ_[p] (PadicAlgCl p) (c i) * z ^ i := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i => if i = 0 then 1 else 0, fun i => by dsimp only; split_ifs <;> simp, ?_⟩
      rw [Finset.sum_range_succ']
      simp
    | succ k ih =>
      obtain ⟨c, hc, hk⟩ := ih
      refine ⟨fun i => (if i = 0 then 0 else c (i - 1)) - c e * (minpoly ℚ_[p] z).coeff i,
        fun i => ?_, ?_⟩
      · have h1 := IsUltrametricDist.norm_add_le_max (if i = 0 then (0 : ℚ_[p]) else c (i - 1))
          (-(c e * (minpoly ℚ_[p] z).coeff i))
        rw [← sub_eq_add_neg, norm_neg] at h1
        refine h1.trans (max_le ?_ ?_)
        · split_ifs
          · simp
          · exact hc _
        · rw [norm_mul]; exact mul_le_one₀ (hc e) (norm_nonneg _) (hcoef i)
      · have hs : ∑ i ∈ Finset.range (e + 1), algebraMap ℚ_[p] (PadicAlgCl p)
            (if i = 0 then 0 else c (i - 1)) * z ^ i =
            ∑ i ∈ Finset.range e, algebraMap ℚ_[p] (PadicAlgCl p) (c i) * z ^ (i + 1) := by
          rw [Finset.sum_range_succ']
          simp
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, hs]
        rw [pow_succ, hk, Finset.sum_mul, Finset.sum_range_succ]
        have h3 : algebraMap ℚ_[p] (PadicAlgCl p) (c e) * z ^ e * z =
            -(algebraMap ℚ_[p] (PadicAlgCl p) (c e) * ∑ i ∈ Finset.range (e + 1),
              algebraMap ℚ_[p] (PadicAlgCl p) ((minpoly ℚ_[p] z).coeff i) * z ^ i) := by
          rw [mul_assoc, ← pow_succ, hroot, mul_neg]
        rw [h3, Finset.mul_sum]
        simp only [mul_assoc]
        rw [sub_eq_add_neg]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
  choose c hc hcz using hrep
  have hdig : ∀ k i, ∃ r : Fin p, ‖c k i - ((r : ℕ) : ℚ_[p])‖ < 1 := by
    intro k i
    obtain ⟨x, hx⟩ : ∃ x : ℤ_[p], (x : ℚ_[p]) = c k i := ⟨⟨c k i, hc k i⟩, rfl⟩
    obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range x
    refine ⟨⟨n, hn⟩, ?_⟩
    have h1 : ‖x - (n : ℤ_[p])‖ < 1 := PadicInt.mem_nonunits.1 hmem
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, hx] at h1
    exact h1
  choose r hr using hdig
  obtain ⟨i, j, hij, hF⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => fun l : Fin (e + 1) => r k l)
  have hclose : ∀ a b : ℕ, (fun l : Fin (e + 1) => r a l) = (fun l : Fin (e + 1) => r b l) →
      ‖z ^ a - z ^ b‖ < 1 := by
    intro a b hab
    rw [hcz a, hcz b, ← Finset.sum_sub_distrib]
    obtain ⟨l, hl, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero e)) (fun l => algebraMap ℚ_[p] (PadicAlgCl p) (c a l) * z ^ l -
        algebraMap ℚ_[p] (PadicAlgCl p) (c b l) * z ^ l)
    refine lt_of_le_of_lt hle ?_
    rw [← sub_mul, ← map_sub, norm_mul, norm_pow, hz, one_pow, mul_one, hnq]
    have hrl : r a l = r b l := congrFun hab ⟨l, Finset.mem_range.1 hl⟩
    have h1 := IsUltrametricDist.norm_add_le_max (c a l - ((r a l : ℕ) : ℚ_[p]))
      (-(c b l - ((r b l : ℕ) : ℚ_[p])))
    rw [norm_neg, hrl] at h1
    have e1 : c a l - c b l = (c a l - ((r b l : ℕ) : ℚ_[p])) + -(c b l - ((r b l : ℕ) : ℚ_[p])) := by
      ring
    rw [e1]
    refine lt_of_le_of_lt h1 (max_lt ?_ (hr b l))
    rw [← hrl]; exact hr a l
  have hpow : ∀ a b : ℕ, a < b → ‖z ^ a - z ^ b‖ < 1 → ‖z ^ (b - a) - 1‖ < 1 := by
    intro a b hab h
    have e1 : z ^ a - z ^ b = z ^ a * (1 - z ^ (b - a)) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab.le]
    rw [e1, norm_mul, norm_pow, hz, one_pow, one_mul, norm_sub_rev] at h
    exact h
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℕ, 0 < t ∧ ‖z ^ t - 1‖ < 1 := by
    rcases hij.lt_or_gt with h | h
    · exact ⟨j - i, Nat.sub_pos_of_lt h, hpow i j h (hclose i j hF)⟩
    · refine ⟨i - j, Nat.sub_pos_of_lt h, hpow j i h ?_⟩
      exact hclose j i hF.symm
  obtain ⟨n, m, hpm, htm⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0.ne' p hp.out.ne_one
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at htm; omega
    · exact h0
  refine ⟨m, hm, hpm, ?_⟩
  have hp1 : ‖((p : ℕ) : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), hnq, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hzm : ‖z ^ m‖ ≤ 1 := by rw [norm_pow, hz, one_pow]
  refine frobenius_norm_sub_one_lt_one_of_pow_prime_pow₄ hp.out hp1 n hzm ?_
  rw [← pow_mul, mul_comm, ← htm]
  exact ht

theorem completedMaxUnramified_exists_norm_aeval_lt_one (P : Polynomial (completedMaxUnramified p)) (hP : P.Monic)
    (hn : 0 < P.natDegree) (hc : ∀ i, ‖(P.coeff i : ℂ_[p])‖ ≤ 1) :
    ∃ x ∈ completedMaxUnramified p, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1 :=
  exists_norm_aeval_lt_one_of_residuesInFiniteFields residuesInFiniteFields_holds P hP hn hc

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
