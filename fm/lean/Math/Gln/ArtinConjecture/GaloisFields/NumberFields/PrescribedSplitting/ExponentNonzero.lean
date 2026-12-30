import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField Polynomial
namespace ArtinGaloisProofs.SplitPrimesGaloisFields

theorem mul_mem_one {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (b : 𝓞 K) :
    ∃ d : ℤ, d ≠ 0 ∧ (d : 𝓞 K) * b ∈ Algebra.adjoin ℤ {θ} := by
  have hb : (b : K) ∈ Algebra.adjoin ℚ {(θ : K)} := hθ ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨P, hP⟩ := hb
  obtain ⟨d, hd, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  have h1 : aeval θ Q = (d : 𝓞 K) * b := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap ℚ, hQ, map_mul, map_intCast]
    rw [map_zsmul, zsmul_eq_mul]
    exact congrArg _ hP
  rw [← h1]
  exact aeval_mem_adjoin_singleton ℤ θ

theorem mul_mem_all {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ b : 𝓞 K, (d : 𝓞 K) * b ∈ Algebra.adjoin ℤ {θ} := by
  classical
  set B := RingOfIntegers.basis K
  choose e he hmem using fun i => mul_mem_one θ hθ (B i)
  refine ⟨∏ i, e i, Finset.prod_ne_zero_iff.2 fun i _ => he i, fun b => ?_⟩
  rw [← B.sum_repr b, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Int.cast_mul, mul_assoc]
  exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (hmem i)) _

theorem exponent_ne_zero {K : Type} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) : RingOfIntegers.exponent θ ≠ 0 := by
  obtain ⟨d, hd, h⟩ := mul_mem_all θ hθ
  have hmem : d.natAbs ∈ {d : ℕ | 0 < d ∧ (d : 𝓞 K) ∈ conductor ℤ θ} := by
    refine ⟨Int.natAbs_pos.2 hd, mem_conductor_iff.2 fun b => ?_⟩
    rcases Int.natAbs_eq d with e | e
    · have := h b; rw [e] at this; simpa using this
    · have := Subalgebra.neg_mem _ (h b); rw [e] at this; simpa using this
  rw [RingOfIntegers.exponent_eq_sInf]
  exact (Nat.sInf_mem ⟨_, hmem⟩).1.ne'

end ArtinGaloisProofs.SplitPrimesGaloisFields
