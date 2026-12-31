import Mathlib

noncomputable section
namespace AlgebraicNumberTheory
open scoped Classical

variable {F : Type*} [Field F] [Finite F]

theorem two_le_and_pos_of_card_eq_pow (q f : ℕ) (hF : Nat.card F = q ^ f) : 2 ≤ q ∧ 0 < f := by
  have h1 : 1 < q ^ f := hF ▸ Finite.one_lt_card
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp at h1
  · refine ⟨?_, hf⟩
    by_contra hq
    have := Nat.pow_le_one_iff hf.ne' |>.2 (by omega : q ≤ 1)
    omega

theorem exists_prod_pow_pow_eq (q f : ℕ) (hF : Nat.card F = q ^ f) (c : F) (hc : c ≠ 0) (hq : c ^ q = c) :
    ∃ r : F, r ≠ 0 ∧ ∏ i ∈ Finset.range f, r ^ q ^ i = c := by
  obtain ⟨hq2, -⟩ := two_le_and_pos_of_card_eq_pow q f hF
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  obtain ⟨k, hk⟩ : Units.mk0 c hc ∈ Submonoid.powers g := by
    rw [(isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers,
      Subgroup.eq_top_of_card_eq (Subgroup.zpowers g) (by rw [Nat.card_zpowers, hg])]
    exact Subgroup.mem_top _
  have h1 : (Units.mk0 c hc) ^ (q - 1) = 1 := by
    ext
    have : c ^ (q - 1) * c = 1 * c := by rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, hq]
    simpa using mul_right_cancel₀ hc this
  simp only at hk
  rw [← hk, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hg, Nat.card_units, hF] at h1
  have hgeom : q ^ f - 1 = (∑ i ∈ Finset.range f, q ^ i) * (q - 1) := by
    have := geom_sum_mul_add (q - 1) f
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at this
    omega
  rw [hgeom] at h1
  obtain ⟨i, hi⟩ := Nat.dvd_of_mul_dvd_mul_right (by omega) h1
  refine ⟨(g : F) ^ i, pow_ne_zero _ g.ne_zero, ?_⟩
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm, ← hi, ← Units.val_pow_eq_pow_val, hk]
  rfl

theorem exists_sum_pow_pow_ne_zero (q f : ℕ) (hF : Nat.card F = q ^ f) :
    ∃ r : F, ∑ i ∈ Finset.range f, r ^ q ^ i ≠ 0 := by
  obtain ⟨hq2, hf⟩ := two_le_and_pos_of_card_eq_pow q f hF
  by_contra! h
  let p : Polynomial F := ∑ i ∈ Finset.range f, Polynomial.X ^ q ^ i
  have h0 : p.coeff 1 = 1 := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [if_neg]
      exact (Nat.one_lt_pow hi (by omega)).ne
    · intro h; exact absurd (Finset.mem_range.2 hf) h
  have hd : p.natDegree ≤ q ^ (f - 1) := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by omega) (by simp at hi; omega)
  cases nonempty_fintype F
  have := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := id) Function.injective_id
    (fun r => by simpa [p, Polynomial.eval_finsetSum] using h r) (by
      rw [← Nat.card_eq_fintype_card, hF]
      exact lt_of_le_of_lt hd (Nat.pow_lt_pow_right (by omega) (by omega)))
  simp [this] at h0

end AlgebraicNumberTheory
