import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.Monodromy
open Filter Topology Matrix Polynomial

section ring
variable {R : Type*} [Ring R] {u : R}

private theorem eq_one_of_descent (hu : IsNilpotent (u - 1))
    (h : ∀ j : ℕ, u * (u - 1) ^ (j + 1) = (u - 1) ^ (j + 1) → (u - 1) ^ (j + 1) = 0) : u = 1 := by
  obtain ⟨j, hj⟩ := hu
  replace hj : (u - 1) ^ (j + 1) = 0 := by rw [pow_succ, hj, zero_mul]
  induction j with
  | zero => simpa [sub_eq_zero] using hj
  | succ j ih => exact ih (h j (by rwa [pow_succ', sub_mul, one_mul, sub_eq_zero] at hj))

private theorem pow_mul_eq_smul {x : R} {m : ℕ} (h : u * x = m • x) (i : ℕ) :
    u ^ i * x = m ^ i • x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, h, smul_smul, pow_succ]

private theorem geom_sum_mul_eq_smul {x : R} (h : u * x = x) (m : ℕ) :
    (∑ i ∈ Finset.range m, u ^ i) * x = m • x := by
  simp [Finset.sum_mul, pow_mul_eq_smul (h.trans (one_smul ℕ x).symm)]

end ring

variable {n k : Type*} [Fintype n] [DecidableEq n]

theorem isNilpotent_sub_one [Field k] {U : Matrix n n k}
    (h : U.charpoly = (1 : Matrix n n k).charpoly) : IsNilpotent (U - 1) :=
  ⟨Fintype.card n, by simpa [h, charpoly_one] using U.aeval_self_charpoly⟩

theorem eq_one_of_tendsto_pow [NormedField k] {U : Matrix n n k} (hU : IsNilpotent (U - 1))
    {m : ℕ → ℕ} (hm : ∀ i, ‖(m i : k)‖ = 1) (h : Tendsto (fun i => U ^ m i) atTop (𝓝 1)) :
    U = 1 := by
  refine eq_one_of_descent hU fun j hj => ?_
  have key (i : ℕ) : (U ^ i - 1) * (U - 1) ^ j = i • (U - 1) ^ (j + 1) := by
    rw [← geom_sum_mul, mul_assoc, ← pow_succ', geom_sum_mul_eq_smul hj]
  have h₁ := (h.sub_const 1).mul_const ((U - 1) ^ j)
  simp only [key, sub_self, zero_mul] at h₁
  ext a b
  have h₂ := (((continuous_id.matrix_elem a b).tendsto _).comp h₁).norm
  simp only [Function.comp, id, Matrix.smul_apply] at h₂
  simpa [hm] using h₂

theorem exists_mem_spectrum [Field k] [IsAlgClosed k] {A B M : Matrix n n k} (hM : M ≠ 0)
    (h : SemiconjBy M B A) : ∃ α ∈ spectrum k B, α ∈ spectrum k A := by
  have : Nontrivial (Matrix n n k) := ⟨M, 0, hM⟩
  have h₁ : M * aeval B A.charpoly = aeval A A.charpoly * M := by
    simp only [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      (h.pow_right _).eq]
  rw [aeval_self_charpoly, zero_mul] at h₁
  have h₂ : 0 ∈ spectrum k (aeval B A.charpoly) :=
    (spectrum.zero_mem_iff k).2 fun hu => hM (hu.mul_left_eq_zero.1 h₁)
  rw [spectrum.map_polynomial_aeval_of_nonempty _ _
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k B)] at h₂
  obtain ⟨α, hα, h₃⟩ := h₂
  exact ⟨α, hα, mem_spectrum_iff_isRoot_charpoly.2 h₃⟩

theorem eq_one_of_pure [Field k] [IsAlgClosed k] {U Φ : Matrix n n k}
    (hU : IsNilpotent (U - 1)) {q : ℕ} (hq : 1 < q) (h : SemiconjBy Φ U (U ^ q)) (ι : k →+* ℂ)
    {r : ℝ} (hr : r ≠ 0) (hΦ : ∀ α ∈ Φ.charpoly.roots, ‖ι α‖ = r) : U = 1 := by
  replace hΦ (α : k) (hα : α ∈ spectrum k Φ) : ‖ι α‖ = r :=
    hΦ α ((mem_roots Φ.charpoly_monic.ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 hα))
  refine eq_one_of_descent hU fun j hj => by_contra fun hM => ?_
  have hc : Commute (∑ i ∈ Finset.range q, U ^ i) (U - 1) :=
    (geom_sum_mul U q).trans (mul_geom_sum U q).symm
  have h₁ := ((h.sub_right (.one_right Φ)).pow_right (j + 1)).eq
  rw [← geom_sum_mul, hc.mul_pow, pow_mul_eq_smul (geom_sum_mul_eq_smul hj q), smul_mul_assoc,
    ← mul_smul_comm, ← Nat.cast_smul_eq_nsmul k] at h₁
  obtain ⟨_, hα, hβ⟩ := exists_mem_spectrum hM h₁.symm
  have : Nontrivial (Matrix n n k) := ⟨_, 0, hM⟩
  rw [spectrum.smul_eq_smul _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional k Φ)] at hα
  obtain ⟨α, hα, rfl⟩ := hα
  have h₂ : (q : ℝ) ^ (j + 1) * r = r := by simpa [hΦ α hα] using hΦ _ hβ
  exact (one_lt_pow₀ (Nat.one_lt_cast.2 hq) j.succ_ne_zero).ne' ((mul_eq_right₀ hr).1 h₂)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.Monodromy
