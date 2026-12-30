import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

noncomputable section
namespace FiniteCoverTheory.LemniscatePointCount
open GaussianFoundations.Motives NumberField

theorem exists_fixer : ∃ H : OpenSubgroup GalQ, H.toSubgroup.index = 2 ∧ ∀ {p σ}, Odd p → IsFrobMod p σ → (σ ∈ H ↔ p % 4 = 1) := by
  obtain ⟨i, e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos
  have ne : -i ≠ i := by grind
  have pm (σ : GalQ) : σ i = i ∨ σ i = -i := sq_eq_sq_iff_eq_or_eq_neg.1 (by simp [← map_pow, e])
  let H : OpenSubgroup GalQ := ⟨MulAction.stabilizer _ i, stabilizer_isOpen_of_isIntegral i⟩
  have mem (σ) : σ ∈ H ↔ σ i = i := .rfl
  have key {p n : ℕ} {σ : GalQ} (o : Odd p) (m : Odd n) (h : ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 ∧ ∀ x, σ • x - x ^ n ∈ 𝔭) : σ i = i ^ n := by
    obtain ⟨𝔭, prime, a, b⟩ := h
    have sq : (i ^ n) ^ 2 = -1 := by rw [pow_right_comm, e, m.neg_one_pow]
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 (by simp [← map_pow, e, sq])).resolve_right fun f => prime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    obtain ⟨k, rfl⟩ := o
    let x : 𝓞 Qbar := ⟨i, IsIntegral.of_pow two_pos (e ▸ isIntegral_one.neg)⟩
    convert sub_mem a (𝔭.mul_mem_left (k * x ^ n) (b x))
    ext; push_cast
    change 1 = (2 * k + 1 : Qbar) - k * i ^ n * (σ i - i ^ n)
    rw [f]; linear_combination -2 * (k : Qbar) * sq
  have frob {p σ} (o : Odd p) (h : IsFrobenius p σ) : σ ∈ H ↔ p % 4 = 1 := by
    rw [mem, key o o h, pow_eq_pow_mod p (show i ^ 4 = 1 by grind)]
    obtain f | f : p % 4 = 1 ∨ p % 4 = 3 := by grind
    · simp [f]
    · simp [f, pow_succ i 2, e, ne]
  refine ⟨H, ?_, fun {p σ} o ⟨τ, h, m⟩ => ?_⟩
  · obtain ⟨τ, h⟩ := exists_isFrobenius Nat.prime_three
    have t := (pm τ).resolve_left ((frob (by decide) h).not.2 (by simp))
    refine Subgroup.index_eq_two_iff.2 ⟨τ, fun σ => ?_⟩
    change Xor (σ (τ i) = i) (σ i = i)
    obtain f | f := pm σ <;> simp [t, f, ne]
  have : τ⁻¹ * σ ∈ H.toSubgroup := (inertia_le H.isClosed).2 (fun σ h => (key o odd_one (by simpa only [pow_one] using! h)).trans (pow_one i)) m
  rw [← frob o h]
  simpa using H.toSubgroup.mul_mem_cancel_right (y := τ) this

end FiniteCoverTheory.LemniscatePointCount
