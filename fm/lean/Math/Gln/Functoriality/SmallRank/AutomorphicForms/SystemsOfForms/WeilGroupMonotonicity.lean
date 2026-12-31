import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneGlobalArgument
open NumberField Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace SolubleTowers.WeilGroupMonotonicity
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {P Q : Ideal Zb} {g : G} {q : ℕ}

lemma pow_fix (g : G) (z : Zb) : ∃ r : ℕ, 0 < r ∧ (g ^ r) • z = z := by
  have hz : IsIntegral ℚ (z : Qb) := (z.2.tower_top : IsIntegral ℚ (z : Qb))
  let N : Fld := IntermediateField.adjoin ℚ {(z : Qb)}
  haveI : FiniteDimensional ℚ N := IntermediateField.adjoin.finiteDimensional hz
  haveI : NumberField N := { to_finiteDimensional := inferInstance }
  obtain ⟨r, r0, -, hr⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (ClassFieldsTheory.D.fiG N).index_ne_zero g
  refine ⟨r, r0, ?_⟩
  apply Subtype.ext
  exact ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hr) _ (IntermediateField.mem_adjoin_simple_self ℚ _)

lemma root (n : ℕ) (hn : 2 ≤ n) (c : Zb) : ∃ x : Zb, x ^ n - x = c := by
  have h1 : (X : Qb[X]).degree < ((X ^ n : Qb[X])).degree := by
    rw [degree_X, degree_X_pow]; exact_mod_cast (by omega : 1 < n)
  have h2 : (C (c : Qb)).degree < ((X ^ n - X : Qb[X])).degree := by
    rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < n))
  have h0 : ((X ^ n - X - C (c : Qb) : Qb[X])).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt h2, degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
    exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root _ h0
  have e : ξ ^ n - ξ = (c : Qb) := by
    simpa [IsRoot, sub_eq_zero] using hξ
  let p : ℤ[X] := X ^ n - X
  have pm : p.Monic := monic_X_pow_sub (by simpa using (by exact_mod_cast (by omega : 1 < n)))
  have pd : p.natDegree ≠ 0 := by
    have : p.degree = n := by
      show (X ^ n - X : ℤ[X]).degree = n
      rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
      rw [degree_X, degree_X_pow]; exact_mod_cast (by omega : 1 < n)
    rw [natDegree_eq_of_degree_eq_some this]; omega
  have hi : IsIntegral ℤ ξ := by
    refine IsIntegral.of_aeval_monic pm pd ?_
    have : aeval ξ p = (c : Qb) := by simp [p, e]
    rw [this]; exact c.2
  exact ⟨⟨ξ, hi⟩, Subtype.ext e⟩

section
variable (h : ∀ x : Zb, g • x - x ^ q ∈ P) (hq : 2 ≤ q)
include h hq
lemma smul_mem' {t : Zb} (ht : t ∈ P) : g • t ∈ P := by
  have := P.add_mem (h t) (P.pow_mem_of_mem ht q (by omega))
  simpa using this
lemma pow_smul_mem {t : Zb} (ht : t ∈ P) (n : ℕ) : (g ^ n) • t ∈ P := by
  induction n with
  | zero => simpa using ht
  | succ n ih => rw [pow_succ', mul_smul]; exact smul_mem' h hq ih
lemma of_pow_q {x : Zb} (hx : x ^ q ∈ P) : x ∈ P := by
  have h1 : g • x ∈ P := by simpa using P.add_mem (h x) hx
  obtain ⟨r, r0, hr⟩ := pow_fix g x
  have := pow_smul_mem h hq h1 (r - 1)
  rwa [← mul_smul, ← pow_succ, Nat.sub_add_cancel r0, hr] at this
lemma of_pow {x : Zb} {m : ℕ} (hx : x ^ m ∈ P) : x ∈ P := by
  have h1 : ∀ n, x ^ q ^ n ∈ P → x ∈ P := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun e => ih (of_pow_q h hq (by rwa [← pow_mul, ← pow_succ]))
  refine h1 m (?_)
  have : m ≤ q ^ m := (Nat.lt_pow_self (by omega)).le
  rw [← Nat.sub_add_cancel this, pow_add]
  exact P.mul_mem_left _ hx
lemma conj_cong (z : Zb) (i : ℕ) : (g ^ i) • z - z ^ q ^ i ∈ P := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h2 : ((g ^ i) • z) ^ q - (z ^ q ^ i) ^ q ∈ P := P.mem_of_dvd (sub_dvd_pow_sub_pow _ _ _) ih
    have := P.add_mem (h ((g ^ i) • z)) h2
    rw [pow_succ', mul_smul, pow_succ, pow_mul]
    simpa using this
lemma fixed {z : Zb} (hzQ : z ∈ Q) (hzP : z ∉ P) : ∃ c : Zb, g • c = c ∧ c ∈ Q ∧ c ∉ P := by
  obtain ⟨r, r0, hr⟩ := pow_fix g z
  refine ⟨∏ i ∈ Finset.range r, (g ^ i) • z, ?_, ?_, fun hc => hzP ?_⟩
  · rw [Finset.smul_prod']
    have e1 : ∀ i, g • (g ^ i) • z = (g ^ (i + 1)) • z := fun i => by rw [← mul_smul, ← pow_succ']
    simp only [e1]
    have e2 := (Finset.prod_range_succ' (fun i => (g ^ i) • z) r).symm.trans (Finset.prod_range_succ (fun i => (g ^ i) • z) r)
    simp only [pow_zero, one_smul, hr] at e2
    exact mul_right_cancel₀ (fun e : z = 0 => hzP (by rw [e]; exact P.zero_mem)) e2
  · exact Q.mem_of_dvd (Finset.dvd_prod_of_mem (fun i => (g ^ i) • z) (Finset.mem_range.2 r0) |> (by simpa using ·)) hzQ
  · have e : Ideal.Quotient.mk P (∏ i ∈ Finset.range r, (g ^ i) • z) = Ideal.Quotient.mk P (z ^ ∑ i ∈ Finset.range r, q ^ i) := by
      rw [map_prod, map_pow, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun i _ => by
        rw [← map_pow, Ideal.Quotient.eq]; exact conj_cong h hq z i
    have : z ^ (∑ i ∈ Finset.range r, q ^ i) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← e, Ideal.Quotient.eq_zero_iff_mem]; exact hc
    exact of_pow h hq this
lemma add_q (x y : Zb) : (x + y) ^ q - x ^ q - y ^ q ∈ P := by
  have := P.sub_mem (P.sub_mem (h (x + y)) (h x)) (h y)
  have e : g • (x + y) - (x + y) ^ q - (g • x - x ^ q) - (g • y - y ^ q) = -((x + y) ^ q - x ^ q - y ^ q) := by
    rw [smul_add]; ring
  have h3 := P.neg_mem this
  rw [e, neg_neg] at h3
  exact h3
lemma q_mem (hQ : Q.IsMaximal) (hle : P ≤ Q) : (q : Zb) ∈ Q := by
  letI : Field (Zb ⧸ Q) := Ideal.Quotient.field Q
  haveI : Infinite (Zb ⧸ Q) := by
    by_contra hf
    haveI : Finite (Zb ⧸ Q) := not_infinite_iff_finite.1 hf
    haveI : Fintype (Zb ⧸ Q) := Fintype.ofFinite _
    obtain ⟨x, hx⟩ := root (Fintype.card (Zb ⧸ Q)) (Fintype.one_lt_card) 1
    have := congrArg (Ideal.Quotient.mk Q) hx
    rw [map_sub, map_pow, FiniteField.pow_card, sub_self, map_one] at this
    exact zero_ne_one this
  have hadd : ∀ a b : Zb ⧸ Q, (a + b) ^ q = a ^ q + b ^ q := fun a b => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have := Ideal.Quotient.eq_zero_iff_mem.2 (hle (add_q h hq x y))
    simp only [map_sub, map_pow, map_add] at this
    linear_combination this
  have e : ((X + 1) ^ q : (Zb ⧸ Q)[X]) = X ^ q + 1 := Polynomial.funext fun r => by
    simp [hadd]
  have := congrArg (fun p => coeff p 1) e
  simp only [coeff_X_add_one_pow, coeff_add, coeff_X_pow, coeff_one] at this
  have h1 : (1 : ℕ) ≠ q := by omega
  simp [h1] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using this)
theorem max_of_frob (hP : P ≠ ⊤) : P.IsMaximal := by
  by_contra hnm
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal P hP
  have hne : P ≠ Q := fun e => hnm (e ▸ hQ)
  obtain ⟨z, hzQ, hzP⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  obtain ⟨c, gc, cQ, cP⟩ := fixed h hq hzQ hzP
  obtain ⟨x, hx⟩ := root q hq c
  have qQ := q_mem h hq hQ hle
  set y := g • x - x with hy
  have e1 : (g • x) ^ q - g • x = c := by
    rw [← smul_pow', ← smul_sub, hx, gc]
  have yc : y - c ∈ P := by
    have := h x
    have e : g • x - x ^ q = y - c := by rw [hy, ← hx]; ring
    rwa [e] at this
  have yQ : y ∈ Q := by simpa using Q.add_mem (hle yc) cQ
  obtain ⟨k, hk⟩ := (X ^ q : Zb[X]).binomExpansion x y
  simp only [eval_pow, eval_X, derivative_X_pow, eval_mul, eval_C] at hk
  have gx : x + y = g • x := by rw [hy]; ring
  rw [gx] at hk
  have key : y * (1 - (q : Zb) * x ^ (q - 1) - k * y) = 0 := by
    have e2 : (g • x) ^ q - x ^ q = y := by
      have : (g • x) ^ q - g • x - (x ^ q - x) = 0 := by rw [e1, hx, sub_self]
      rw [hy]; linear_combination this
    rw [hk] at e2
    linear_combination -e2
  rcases mul_eq_zero.1 key with y0 | y1
  · apply cP
    rw [y0] at yc
    simpa using yc
  · apply hQ.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : Zb) = (q : Zb) * x ^ (q - 1) + k * y := by linear_combination y1
    rw [this]
    exact Q.add_mem (Q.mul_mem_right _ qQ) (Q.mul_mem_left _ yQ)
end

theorem frob_cases {k : Fld} (h : IsFrob k P g) : P = ⊤ ∨ P.IsMaximal := by
  by_cases hP : P = ⊤
  · exact .inl hP
  refine .inr (max_of_frob (g := g) (q := Nat.card (𝓞 k ⧸ P.under (𝓞 k))) h.2 ?_ hP)
  by_contra hq
  have h01 : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = 0 ∨ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = 1 := by omega
  rcases h01 with h0 | h1
  · have := h.2 0
    rw [h0] at this
    exact hP ((Ideal.eq_top_iff_one _).2 (by simpa using this))
  · haveI := (Nat.card_eq_one_iff_unique.1 h1).1
    have e : P.under (𝓞 k) = ⊤ := Ideal.Quotient.subsingleton_iff.1 inferInstance
    have : (1 : 𝓞 k) ∈ P.under (𝓞 k) := e ▸ Submodule.mem_top
    exact hP ((Ideal.eq_top_iff_one _).2 (by simpa [Ideal.under, Ideal.mem_comap] using this))

theorem weilGroup_anti {k k' : Fld} [NumberField k] [NumberField k'] (hk : k ≤ k') (P : Ideal Zb) : WW k' P ≤ WW k P := by
  by_cases hM : P.IsMaximal
  · haveI := hM
    exact (WeilDeligneTheory.weilGroup_eq_inf_gal hk).le.trans inf_le_left
  refine (Subgroup.closure_le _).2 fun φ hφ => ?_
  rcases frob_cases hφ with e | e
  · subst e
    refine Subgroup.subset_closure ⟨Gal_anti hk hφ.1, fun x => ?_⟩
    simp
  · exact (hM e).elim
end SolubleTowers.WeilGroupMonotonicity
