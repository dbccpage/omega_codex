import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.ProjectionBound
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

def subOneInverseCoeff (M : ℕ) (z : ℂ_[l]) (γ : Au l) (x : ℂ_[l]) (i : ℕ) : ℂ_[l] :=
  if h : ∃ b ∈ PadicCyclotomicLayer l M, γ (b * z ^ i) - b * z ^ i = rootPowerCoeffs M z x i * z ^ i then Classical.choose h else 0

def subOneInverseStep (M : ℕ) (z : ℂ_[l]) (γ : Au l) (x : ℂ_[l]) : ℂ_[l] :=
  ∑ i ∈ (Finset.range l).erase 0, subOneInverseCoeff M z γ x i * z ^ i

theorem cyclotomicLayer_le_succ (M : ℕ) : PadicCyclotomicLayer l M ≤ PadicCyclotomicLayer l (M + 1) := by
  unfold PadicCyclotomicLayer
  apply IntermediateField.adjoin.mono
  intro y hy
  simp only [Set.mem_setOf_eq] at hy ⊢
  rw [pow_succ, pow_mul, hy, one_pow]

section
variable (hG1 : G1) (ν M : ℕ) (hν : 2 ≤ ν) (hνM : ν ≤ M) (γ : Au l) (hγ : Iso γ)
    (hc : ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
include hG1 hν hνM hγ hc hz

theorem subOneInverseCoeff_spec (x : ℂ_[l]) (i : ℕ) (h0 : 0 < i) (hl : i < l) :
    subOneInverseCoeff M z γ x i ∈ PadicCyclotomicLayer l M ∧
      γ (subOneInverseCoeff M z γ x i * z ^ i) - subOneInverseCoeff M z γ x i * z ^ i = rootPowerCoeffs M z x i * z ^ i ∧
      ‖z - 1‖ ^ l ^ ν * ‖subOneInverseCoeff M z γ x i‖ = ‖rootPowerCoeffs M z x i‖ := by
  have h4 := T3a_c4 hG1 ν M hν hνM γ hγ hc z hz i h0 hl
  have h : ∃ b ∈ PadicCyclotomicLayer l M, γ (b * z ^ i) - b * z ^ i = rootPowerCoeffs M z x i * z ^ i :=
    (h4 _ (rootPowerCoeffs_mem _ _ _ _)).2
  have hs := Classical.choose_spec h
  have e : subOneInverseCoeff M z γ x i = Classical.choose h := by unfold subOneInverseCoeff; rw [dif_pos h]
  rw [e]
  refine ⟨hs.1, hs.2, ?_⟩
  have := (h4 _ hs.1).1.2
  rw [hs.2, norm_mul, norm_primitiveRoot_pow_eq_one M z hz, mul_one] at this
  exact this.symm

theorem subOneInverseCoeff_uniq (i : ℕ) (h0 : 0 < i) (hl : i < l) (b b' : ℂ_[l]) (hb : b ∈ PadicCyclotomicLayer l M) (hb' : b' ∈ PadicCyclotomicLayer l M)
    (h : γ (b * z ^ i) - b * z ^ i = γ (b' * z ^ i) - b' * z ^ i) : b = b' := by
  have h4 := T3a_c4 hG1 ν M hν hνM γ hγ hc z hz i h0 hl
  have := (h4 (b - b') (sub_mem hb hb')).1.2
  have e : γ ((b - b') * z ^ i) - (b - b') * z ^ i = 0 := by
    rw [sub_mul, map_sub]; linear_combination h
  rw [e, norm_zero] at this
  obtain ⟨hP0, -⟩ := T3a_Pbd hG1 M z hz
  have : ‖b - b'‖ = 0 := by
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h (pow_pos hP0 _).ne'
    · exact h
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem subOneInverseStep_mem (x : ℂ_[l]) : subOneInverseStep M z γ x ∈ PadicCyclotomicLayer l (M + 1) := by
  have hzm : z ∈ PadicCyclotomicLayer l (M + 1) := T3a_root _ _ hz.pow_eq_one
  refine sum_mem fun i hi => mul_mem (cyclotomicLayer_le_succ M ?_) (pow_mem hzm _)
  obtain ⟨hi0, hil⟩ := Finset.mem_erase.1 hi
  exact (subOneInverseCoeff_spec hG1 ν M hν hνM γ hγ hc z hz x i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.1 hil)).1

theorem subOneInverseStep_P (x : ℂ_[l]) : normalizedTraceStep M z (subOneInverseStep M z γ x) = 0 := by
  have hl0 : 0 ∈ Finset.range l := Finset.mem_range.2 (Fact.out : l.Prime).pos
  have := rootPowerCoeffs_eq hG1 M (by omega) z hz (x := subOneInverseStep M z γ x)
    (fun i => if i = 0 then 0 else subOneInverseCoeff M z γ x i)
    (fun i => by
      split_ifs with h
      · exact zero_mem _
      · rcases Nat.lt_or_ge i l with hl | hl
        · exact (subOneInverseCoeff_spec hG1 ν M hν hνM γ hγ hc z hz x i (Nat.pos_of_ne_zero h) hl).1
        · unfold subOneInverseCoeff; split_ifs with h'
          · exact (Classical.choose_spec h').1
          · exact zero_mem _)
    (by
      rw [subOneInverseStep, ← Finset.add_sum_erase _ _ hl0]
      rw [if_pos rfl, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_neg (Finset.mem_erase.1 hi).1]) 0 (Fact.out : l.Prime).pos
  simpa [normalizedTraceStep] using this

theorem apply_subOneInverseStep_sub_self {x : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (M + 1)) :
    γ (subOneInverseStep M z γ x) - subOneInverseStep M z γ x = x - normalizedTraceStep M z x := by
  have hl0 : 0 ∈ Finset.range l := Finset.mem_range.2 (Fact.out : l.Prime).pos
  have hxa := rootPowerCoeffs_spec hG1 M (by omega) z hz hx
  have hsplit : x - normalizedTraceStep M z x = ∑ i ∈ (Finset.range l).erase 0, rootPowerCoeffs M z x i * z ^ i := by
    generalize ha : rootPowerCoeffs M z x = a at hxa ⊢
    have hP : normalizedTraceStep M z x = a 0 := by rw [← ha]; rfl
    rw [hP]; conv_lhs => rw [hxa]
    rw [← Finset.add_sum_erase _ _ hl0]; simp
  rw [hsplit, subOneInverseStep, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi0, hil⟩ := Finset.mem_erase.1 hi
  exact (subOneInverseCoeff_spec hG1 ν M hν hνM γ hγ hc z hz x i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.1 hil)).2.1

theorem subOneInverseStep_bd {x : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (M + 1)) :
    ‖z - 1‖ ^ (l - 1 + l ^ ν) * ‖subOneInverseStep M z γ x‖ ≤ ‖x‖ := by
  obtain ⟨hP0, -⟩ := T3a_Pbd hG1 M z hz
  set Q := ‖z - 1‖ ^ (l - 1 + l ^ ν) with hQ
  have hQ0 : 0 < Q := pow_pos hP0 _
  have hb : ‖subOneInverseStep M z γ x‖ ≤ ‖x‖ / Q := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    obtain ⟨hi0, hil⟩ := Finset.mem_erase.1 hi
    have hs := subOneInverseCoeff_spec hG1 ν M hν hνM γ hγ hc z hz x i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.1 hil)
    have h3 := T3a_c3 hG1 M (by omega) z hz (rootPowerCoeffs M z x) (rootPowerCoeffs_mem M z x) i
      (Finset.mem_range.1 hil)
    rw [← rootPowerCoeffs_spec hG1 M (by omega) z hz hx, ← hs.2.2] at h3
    rw [norm_mul, norm_primitiveRoot_pow_eq_one M z hz, mul_one, le_div_iff₀ hQ0, hQ, pow_add]
    linarith
  rw [le_div_iff₀ hQ0] at hb
  linarith

theorem rootPowerCoeffs_add {x y : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (M + 1)) (hy : y ∈ PadicCyclotomicLayer l (M + 1)) :
    ∀ j < l, rootPowerCoeffs M z (x + y) j = rootPowerCoeffs M z x j + rootPowerCoeffs M z y j := by
  have e1 := rootPowerCoeffs_spec hG1 M (by omega) z hz hx
  have e2 := rootPowerCoeffs_spec hG1 M (by omega) z hz hy
  exact rootPowerCoeffs_eq hG1 M (by omega) z hz (x := x + y)
    (fun i => rootPowerCoeffs M z x i + rootPowerCoeffs M z y i)
    (fun i => add_mem (rootPowerCoeffs_mem _ _ _ _) (rootPowerCoeffs_mem _ _ _ _))
    (by
      calc x + y = (∑ i ∈ Finset.range l, rootPowerCoeffs M z x i * z ^ i) +
          ∑ i ∈ Finset.range l, rootPowerCoeffs M z y i * z ^ i := by rw [← e1, ← e2]
        _ = _ := by rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring)

theorem subOneInverseStep_add {x y : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (M + 1)) (hy : y ∈ PadicCyclotomicLayer l (M + 1)) :
    subOneInverseStep M z γ (x + y) = subOneInverseStep M z γ x + subOneInverseStep M z γ y := by
  rw [subOneInverseStep, subOneInverseStep, subOneInverseStep, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi0, hil⟩ := Finset.mem_erase.1 hi
  have h0 := Nat.pos_of_ne_zero hi0
  have hl := Finset.mem_range.1 hil
  have s1 := subOneInverseCoeff_spec hG1 ν M hν hνM γ hγ hc z hz (x + y) i h0 hl
  have s2 := subOneInverseCoeff_spec hG1 ν M hν hνM γ hγ hc z hz x i h0 hl
  have s3 := subOneInverseCoeff_spec hG1 ν M hν hνM γ hγ hc z hz y i h0 hl
  rw [← add_mul]
  congr 1
  apply subOneInverseCoeff_uniq hG1 ν M hν hνM γ hγ hc z hz i h0 hl _ _ s1.1 (add_mem s2.1 s3.1)
  rw [s1.2.1, rootPowerCoeffs_add hG1 ν M hν hνM γ hγ hc z hz hx hy i hl, add_mul, add_mul, map_add]
  rw [← s2.2.1, ← s3.2.1]; ring

end

end PadicSections.G.SectionDatumSenTheory
