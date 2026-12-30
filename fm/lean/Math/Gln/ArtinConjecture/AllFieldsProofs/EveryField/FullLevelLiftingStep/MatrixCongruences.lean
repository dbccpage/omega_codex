import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DefectSmooth
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.KernelActionContinuous
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

section MatrixCongruence
variable {R : Type} [CommRing R] {n : ℕ}

theorem matrix_mul_mem_mul_smul_top {I J : Ideal R} {a b : Mat n R} (ha : a ∈ I • (⊤ : Submodule R (Mat n R)))
    (hb : b ∈ J • (⊤ : Submodule R (Mat n R))) : a * b ∈ (I * J) • (⊤ : Submodule R (Mat n R)) := by
  refine moving_mem_smul_top fun i k => ?_
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (moving_entry_mem ha i j) (moving_entry_mem hb j k)

theorem matrix_pow_sub_one_mem_smul_top {I : Ideal R} {z : Mat n R} (hz : z - 1 ∈ I • (⊤ : Submodule R (Mat n R))) (m : ℕ) :
    z ^ m - 1 ∈ I • (⊤ : Submodule R (Mat n R)) := by
  rw [← geom_sum_mul]
  exact smul_top_mul_right _ hz

theorem matrix_pow_prime_pow_sub_one_mem {p : ℕ} {I : Ideal R} (hp : (p : R) ∈ I) {z : Mat n R}
    (hz : z - 1 ∈ I • (⊤ : Submodule R (Mat n R))) (t : ℕ) :
    z ^ (p ^ t) - 1 ∈ I ^ (t + 1) • (⊤ : Submodule R (Mat n R)) := by
  induction t with
  | zero => simpa using hz
  | succ t ih =>
    have hz' : z ^ (p ^ (t + 1)) = (1 + (z ^ (p ^ t) - 1)) ^ p := by
      rw [add_sub_cancel, pow_succ, pow_mul]
    set d := z ^ (p ^ t) - 1
    have e1 : (1 + d) ^ p - 1 = (∑ i ∈ Finset.range p, (1 + d) ^ i) * d := by
      have := geom_sum_mul (1 + d) p
      rw [add_sub_cancel_left] at this
      exact this.symm
    have e2 : ∑ i ∈ Finset.range p, (1 + d) ^ i = (p : Mat n R) + ∑ i ∈ Finset.range p, ((1 + d) ^ i - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    have hdI : d ∈ I • (⊤ : Submodule R (Mat n R)) :=
      Submodule.smul_mono_left (Ideal.pow_le_self (Nat.succ_ne_zero t)) ih
    have hs : ∑ i ∈ Finset.range p, ((1 + d) ^ i - 1) ∈ I • (⊤ : Submodule R (Mat n R)) :=
      Submodule.sum_mem _ fun i _ => matrix_pow_sub_one_mem_smul_top (by rwa [add_sub_cancel_left]) i
    rw [hz', e1, e2, add_mul, pow_succ' I (t + 1)]
    refine add_mem ?_ (matrix_mul_mem_mul_smul_top hs ih)
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R, Submodule.mul_smul]
    exact Submodule.smul_mem_smul hp ih

theorem artinRees_mem_maximalIdeal_smul [IsNoetherianRing R] [IsLocalRing R] (𝒜 : Subalgebra R (Mat n R)) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ∈ 𝒜, a ∈ IsLocalRing.maximalIdeal R ^ N • (⊤ : Submodule R (Mat n R)) →
      a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (IsLocalRing.maximalIdeal R) 𝒜.toSubmodule
  refine ⟨k + 1, Nat.succ_pos k, fun a ha hN => ?_⟩
  have h3 := (hk (k + 1) (Nat.le_succ k)).le (Submodule.mem_inf.2 ⟨hN, ha⟩)
  rw [Nat.add_sub_cancel_left, pow_one] at h3
  exact Submodule.smul_mono le_rfl inf_le_right h3

theorem residually_one_iff_sub_one_mem [IsLocalRing R] {z : Mat n R} :
    IsResiduallyTrivial z ↔ z - 1 ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (Mat n R)) := by
  constructor
  · intro h
    exact moving_mem_smul_top fun i k => (IsLocalRing.mem_maximalIdeal _).2 (h i k)
  · intro h i k
    exact (IsLocalRing.mem_maximalIdeal _).1 (moving_entry_mem h i k)

theorem matrix_pow_sub_pow_mem_of_modEq {I : Ideal R} {z : Mat n R} {q : ℕ} (hz : z ^ q - 1 ∈ I • (⊤ : Submodule R (Mat n R)))
    {i j : ℕ} (h : i ≡ j [MOD q]) : z ^ i - z ^ j ∈ I • (⊤ : Submodule R (Mat n R)) := by
  have key : ∀ m : ℕ, z ^ m - z ^ (m % q) ∈ I • (⊤ : Submodule R (Mat n R)) := by
    intro m
    have e : z ^ (m % q + q * (m / q)) - z ^ (m % q) = z ^ (m % q) * ((z ^ q) ^ (m / q) - 1) := by
      rw [pow_add, pow_mul, mul_sub, mul_one]
    rw [Nat.mod_add_div] at e
    rw [e]
    exact smul_top_mul_right _ (matrix_pow_sub_one_mem_smul_top hz _)
  have e2 : z ^ i - z ^ j = (z ^ i - z ^ (i % q)) - (z ^ j - z ^ (j % q)) := by
    rw [show i % q = j % q from h]; abel
  rw [e2]
  exact sub_mem (key i) (key j)

end MatrixCongruence

end ArtinAllFieldsProofs.OrderLiftingStep
