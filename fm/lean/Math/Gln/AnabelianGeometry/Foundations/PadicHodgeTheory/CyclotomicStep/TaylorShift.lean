import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem T3a_shift {R : Type*} [CommRing R] (X r : R) (a : ℕ → R) (L : ℕ) :
    ∑ i ∈ Finset.range L, a i * (X + r) ^ i =
      ∑ s ∈ Finset.range L, (∑ i ∈ Finset.range L, a i * r ^ (i - s) * (i.choose s : R)) * X ^ s := by
  calc ∑ i ∈ Finset.range L, a i * (X + r) ^ i
      = ∑ i ∈ Finset.range L, ∑ s ∈ Finset.range L, a i * (X ^ s * r ^ (i - s) * (i.choose s : R)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [add_pow, Finset.mul_sum]
        apply Finset.sum_subset
        · intro m hm
          exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hm) (Finset.mem_range.1 hi))
        · intro m _ hm
          have : i < m := by simpa using hm
          simp [Nat.choose_eq_zero_of_lt this]
    _ = ∑ s ∈ Finset.range L, ∑ i ∈ Finset.range L, a i * (X ^ s * r ^ (i - s) * (i.choose s : R)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

theorem T3a_shift_mem {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] ℂ_[l]) (r : ℂ_[l])
    (hr : r ∈ K) (a : ℕ → ℂ_[l]) (ha : ∀ i, a i ∈ K) (L s : ℕ) :
    (∑ i ∈ Finset.range L, a i * r ^ (i - s) * (i.choose s : ℂ_[l])) ∈ K :=
  sum_mem fun i _ => mul_mem (mul_mem (ha i) (pow_mem hr _)) (natCast_mem K _)

theorem T3a_shift_le {l : ℕ} [Fact l.Prime] (r : ℂ_[l]) (hr : ‖r‖ ≤ 1) (a : ℕ → ℂ_[l]) (L s : ℕ)
    (B : ℝ) (hB0 : 0 ≤ B) (ha : ∀ i < L, ‖a i‖ ≤ B) :
    ‖∑ i ∈ Finset.range L, a i * r ^ (i - s) * (i.choose s : ℂ_[l])‖ ≤ B := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0
  intro i hi
  rw [norm_mul, norm_mul, norm_pow]
  have h1 := ha i (Finset.mem_range.1 hi)
  have h2 : ‖r‖ ^ (i - s) ≤ 1 := pow_le_one₀ (norm_nonneg _) hr
  have h3 : ‖((i.choose s : ℕ) : ℂ_[l])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  calc ‖a i‖ * ‖r‖ ^ (i - s) * ‖((i.choose s : ℕ) : ℂ_[l])‖ ≤ B * 1 * 1 := by
        gcongr
    _ = B := by ring

end PadicSections.G.SectionDatumSenTheory
