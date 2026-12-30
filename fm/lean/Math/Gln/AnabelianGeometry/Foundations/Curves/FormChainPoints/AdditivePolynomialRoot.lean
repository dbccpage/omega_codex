import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.FrobeniusSpanSeparableRoot

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem frob_span {p : ℕ} (hp : p.Prime) [CharP Ω p] (L' : IntermediateField K Ω) {n : ℕ}
    (η : Fin n → Ω) (A : Fin n → Fin n → Ω) (b : Fin n → Ω) (hA : ∀ i j, A i j ∈ L')
    (hb : ∀ i, b i ∈ L') (hη : ∀ i, η i ^ p = ∑ j, A i j * η j + b i) (i : Fin n) (m : ℕ) :
    ∃ (a : Ω) (B : Fin n → Ω), a ∈ L' ∧ (∀ j, B j ∈ L') ∧ η i ^ p ^ m = a + ∑ j, B j * η j := by
  have : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero =>
    refine ⟨0, fun j => if j = i then 1 else 0, L'.zero_mem, fun j => ?_, ?_⟩
    · show (if j = i then (1 : Ω) else 0) ∈ L'
      split_ifs
      · exact L'.one_mem
      · exact L'.zero_mem
    · simp [ite_mul, Finset.sum_ite_eq']
  | succ m ih =>
    obtain ⟨a, B, ha, hB, h⟩ := ih
    refine ⟨a ^ p + ∑ j, B j ^ p * b j, fun k => ∑ j, B j ^ p * A j k,
      add_mem (pow_mem ha p) (sum_mem fun j _ => mul_mem (pow_mem (hB j) p) (hb j)),
      fun k => sum_mem fun j _ => mul_mem (pow_mem (hB j) p) (hA j k), ?_⟩
    calc η i ^ p ^ (m + 1) = (η i ^ p ^ m) ^ p := by rw [pow_succ, pow_mul]
      _ = (a + ∑ j, B j * η j) ^ p := by rw [h]
      _ = a ^ p + ∑ j, B j ^ p * η j ^ p := by
        rw [add_pow_char, sum_pow_char]
        simp only [mul_pow]
      _ = a ^ p + ∑ j, B j ^ p * (∑ k, A j k * η k + b j) := by simp only [hη]
      _ = (a ^ p + ∑ j, B j ^ p * b j) + ∑ k, (∑ j, B j ^ p * A j k) * η k := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm (f := fun j k => B j ^ p * (A j k * η k))]
        simp only [mul_assoc]
        ring

theorem sep_root {p : ℕ} (hp : p.Prime) [CharP Ω p] (L' : IntermediateField K Ω) [IsSepClosed L']
    {N : ℕ} (x : Ω) (c : Fin (N + 1) → L') (hc : c ≠ 0)
    (hx : ∑ m, (c m : Ω) * x ^ p ^ (m : ℕ) ∈ L') : ∃ m : ℕ, m ≤ N ∧ x ^ p ^ m ∈ L' := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L' p := (RingHom.charP_iff_charP (algebraMap L' Ω) p).2 inferInstance
  have hne : (Finset.univ.filter fun m => c m ≠ 0).Nonempty := by
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hc
    exact ⟨m, by simpa using hm⟩
  set m0 := (Finset.univ.filter fun m => c m ≠ 0).min' hne with hm0
  have hm0c : c m0 ≠ 0 := by
    have := Finset.min'_mem _ hne
    simpa using this
  have hlow : ∀ m, m < m0 → c m = 0 := by
    intro m hm
    by_contra h
    have : m0 ≤ m := Finset.min'_le _ m (by simpa using h)
    exact absurd hm (not_lt.2 this)
  obtain ⟨d, hd⟩ : ∃ d : L', (d : Ω) = ∑ m, (c m : Ω) * x ^ p ^ (m : ℕ) := ⟨⟨_, hx⟩, rfl⟩
  set y := x ^ p ^ (m0 : ℕ) with hy
  let Q : L'[X] := ∑ m, C (c m) * X ^ p ^ ((m : ℕ) - m0) - C d
  have hQy : aeval y Q = 0 := by
    simp only [Q, map_sub, map_sum, map_mul, aeval_C, aeval_X_pow]
    rw [sub_eq_zero, show (algebraMap L' Ω) d = (d : Ω) from rfl, hd]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m < m0
    · simp [hlow m hm]
    · have hle : (m0 : ℕ) ≤ m := not_lt.1 hm
      congr 1
      rw [hy, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
  have hder : derivative Q = C (c m0) := by
    simp only [Q, derivative_sub, derivative_C, sub_zero, derivative_sum, derivative_C_mul_X_pow]
    rw [Finset.sum_eq_single m0]
    · simp
    · intro m _ hm
      rcases lt_or_gt_of_ne hm with h | h
      · simp [hlow m h]
      · have hk : 0 < (m : ℕ) - m0 := Nat.sub_pos_of_lt h
        have : ((p ^ ((m : ℕ) - m0) : ℕ) : L') = 0 := by
          rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hk.ne']
        simp [this]
    · simp
  have hsep : Q.Separable := by
    rw [separable_def, hder]
    exact ⟨0, C (c m0)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hm0c, C_1]⟩
  have hQ0 : Q ≠ 0 := by
    intro h
    have := hder
    rw [h, derivative_zero] at this
    exact hm0c (C_eq_zero.1 this.symm)
  have hint : IsIntegral L' y := (show IsAlgebraic L' y from ⟨Q, hQ0, hQy⟩).isIntegral
  have hdvd := minpoly.dvd L' y hQy
  have hdeg := IsSepClosed.degree_eq_one_of_irreducible L' (minpoly.irreducible hint) (hsep.of_dvd hdvd)
  obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one L' y hdeg
  refine ⟨m0, Nat.lt_succ_iff.1 m0.2, ?_⟩
  rw [← hy, ← hz]
  exact z.2

end PadicSections.G.FrobeniusSpanSeparableRoot
