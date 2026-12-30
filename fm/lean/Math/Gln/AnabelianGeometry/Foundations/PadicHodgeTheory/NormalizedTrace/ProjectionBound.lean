import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.Coefficients
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem norm_primitiveRoot_pow_eq_one (M : ℕ) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1))) (i : ℕ) : ‖z ^ i‖ = 1 := by
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have := congrArg norm hz.pow_eq_one
  rw [norm_pow, norm_one] at this
  rw [norm_pow, (pow_eq_one_iff_of_nonneg (norm_nonneg z) (pow_ne_zero (M + 1) hl0)).1 this, one_pow]

theorem normalizedTraceStep_bd (hG1 : G1) (M : ℕ) (hM : 1 ≤ M) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    {x : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (M + 1)) : ‖z - 1‖ ^ (l - 1) * ‖normalizedTraceStep M z x‖ ≤ ‖x‖ := by
  have h := T3a_c3 hG1 M hM z hz (rootPowerCoeffs M z x) (rootPowerCoeffs_mem M z x) 0
    (Fact.out : l.Prime).pos
  rw [← rootPowerCoeffs_spec hG1 M hM z hz hx] at h
  exact h

theorem T3_gcf (hG1 : G1) (ν M : ℕ) (hν : 2 ≤ ν) (hνM : ν ≤ M) (γ : Au l) (hγ : Iso γ)
    (hc : ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    {x : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (M + 1)) :
    ∃ b : ℕ → ℂ_[l], (∀ i, b i ∈ PadicCyclotomicLayer l M) ∧ γ x = ∑ i ∈ Finset.range l, b i * z ^ i ∧
      b 0 = γ (rootPowerCoeffs M z x 0) ∧ ∀ i, 0 < i → i < l →
        ‖b i - rootPowerCoeffs M z x i‖ = ‖z - 1‖ ^ l ^ ν * ‖rootPowerCoeffs M z x i‖ := by
  have hM : 1 ≤ M := by omega
  set a := rootPowerCoeffs M z x with ha
  have h4 := T3a_c4 hG1 ν M hν hνM γ hγ hc z hz
  have hzi0 : ∀ i, z ^ i ≠ 0 := fun i h => by
    have := norm_primitiveRoot_pow_eq_one M z hz i; rw [h, norm_zero] at this; exact zero_ne_one this
  refine ⟨fun i => if 0 < i ∧ i < l then γ (a i * z ^ i) / z ^ i else γ (a i), ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs with h
    · exact (h4 i h.1 h.2 (a i) (rootPowerCoeffs_mem _ _ _ _)).1.1
    · exact T3a_stab γ hγ M _ (rootPowerCoeffs_mem _ _ _ _)
  · conv_lhs => rw [rootPowerCoeffs_spec hG1 M hM z hz hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only; split_ifs with h
    · rw [div_mul_cancel₀ _ (hzi0 i)]
    · have : i = 0 := by have := Finset.mem_range.1 hi; omega
      subst this; simp [ha]
  · simp
  · intro i h0 hl
    dsimp only; rw [if_pos ⟨h0, hl⟩]
    have e : γ (a i * z ^ i) / z ^ i - a i = (γ (a i * z ^ i) - a i * z ^ i) / z ^ i := by
      field_simp [hzi0 i]
    rw [e, norm_div, norm_primitiveRoot_pow_eq_one M z hz i, div_one]
    exact (h4 i h0 hl (a i) (rootPowerCoeffs_mem _ _ _ _)).1.2

theorem normalizedTraceStep_gam (hG1 : G1) (ν M : ℕ) (hν : 2 ≤ ν) (hνM : ν ≤ M) (γ : Au l) (hγ : Iso γ)
    (hc : ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    {x : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (M + 1)) : normalizedTraceStep M z (γ x) = γ (normalizedTraceStep M z x) := by
  obtain ⟨b, hb, hgx, hb0, -⟩ := T3_gcf hG1 ν M hν hνM γ hγ hc z hz hx
  have := rootPowerCoeffs_eq hG1 M (by omega) z hz b hb hgx 0 (Fact.out : l.Prime).pos
  rw [normalizedTraceStep, this, hb0]; rfl

theorem norm_sub_normalizedTraceStep_le (hG1 : G1) (ν M : ℕ) (hν : 2 ≤ ν) (hνM : ν ≤ M) (γ : Au l) (hγ : Iso γ)
    (hc : ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    {x : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (M + 1)) :
    ‖z - 1‖ ^ (l - 1 + l ^ ν) * ‖x - normalizedTraceStep M z x‖ ≤ ‖γ x - x‖ := by
  have hM : 1 ≤ M := by omega
  obtain ⟨b, hb, hgx, -, hbn⟩ := T3_gcf hG1 ν M hν hνM γ hγ hc z hz hx
  set a := rootPowerCoeffs M z x with ha
  have hxa := rootPowerCoeffs_spec hG1 M hM z hz hx
  obtain ⟨hP0, -⟩ := T3a_Pbd hG1 M z hz
  set Q := ‖z - 1‖ ^ (l - 1 + l ^ ν) with hQ
  have hQ0 : 0 < Q := pow_pos hP0 _
  have hdiff : γ x - x = ∑ i ∈ Finset.range l, (b i - a i) * z ^ i := by
    conv_lhs => rw [hgx]; rw [hxa]
    rw [← ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hcoef : ∀ i, 0 < i → i < l → Q * ‖a i‖ ≤ ‖γ x - x‖ := by
    intro i h0 hl
    have h3 := T3a_c3 hG1 M hM z hz (fun i => b i - a i)
      (fun i => sub_mem (hb i) (rootPowerCoeffs_mem _ _ _ _)) i hl
    rw [← hdiff, hbn i h0 hl] at h3
    rw [hQ, pow_add, mul_assoc]; exact h3
  have hl0 : 0 ∈ Finset.range l := Finset.mem_range.2 (Fact.out : l.Prime).pos
  have hsplit : x - normalizedTraceStep M z x = ∑ i ∈ (Finset.range l).erase 0, a i * z ^ i := by
    have hP : normalizedTraceStep M z x = a 0 := rfl
    have hxa' : x = ∑ i ∈ Finset.range l, a i * z ^ i := hxa
    rw [hP]; conv_lhs => rw [hxa']
    rw [← Finset.add_sum_erase _ _ hl0]; simp
  rw [hsplit]
  have hb : ‖∑ i ∈ (Finset.range l).erase 0, a i * z ^ i‖ ≤ ‖γ x - x‖ / Q := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    obtain ⟨hi0, hil⟩ := Finset.mem_erase.1 hi
    rw [norm_mul, norm_primitiveRoot_pow_eq_one M z hz, mul_one, le_div_iff₀ hQ0, mul_comm]
    exact hcoef i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.1 hil)
  rw [le_div_iff₀ hQ0] at hb
  linarith

end PadicSections.G.SectionDatumSenTheory
