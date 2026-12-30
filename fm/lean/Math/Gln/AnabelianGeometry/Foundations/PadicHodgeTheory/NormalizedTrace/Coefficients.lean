import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.Main
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

def rootPowerCoeffs (M : ℕ) (z x : ℂ_[l]) : ℕ → ℂ_[l] :=
  if h : ∃ a : ℕ → ℂ_[l], (∀ i, a i ∈ PadicCyclotomicLayer l M) ∧ x = ∑ i ∈ Finset.range l, a i * z ^ i then
    Classical.choose h else 0

def normalizedTraceStep (M : ℕ) (z x : ℂ_[l]) : ℂ_[l] := rootPowerCoeffs M z x 0

theorem rootPowerCoeffs_mem (M : ℕ) (z x : ℂ_[l]) (i : ℕ) : rootPowerCoeffs M z x i ∈ PadicCyclotomicLayer l M := by
  unfold rootPowerCoeffs; split_ifs with h
  · exact (Classical.choose_spec h).1 i
  · exact zero_mem _

theorem normalizedTraceStep_mem (M : ℕ) (z x : ℂ_[l]) : normalizedTraceStep M z x ∈ PadicCyclotomicLayer l M := rootPowerCoeffs_mem M z x 0

theorem T3_uniq (hG1 : G1) (M : ℕ) (hM : 1 ≤ M) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    (a b : ℕ → ℂ_[l]) (ha : ∀ i, a i ∈ PadicCyclotomicLayer l M) (hb : ∀ i, b i ∈ PadicCyclotomicLayer l M)
    (h : ∑ i ∈ Finset.range l, a i * z ^ i = ∑ i ∈ Finset.range l, b i * z ^ i) : ∀ j < l, a j = b j := by
  intro j hj
  have h1 := T3a_c3 hG1 M hM z hz (fun i => a i - b i) (fun i => sub_mem (ha i) (hb i)) j hj
  simp only [sub_mul, Finset.sum_sub_distrib, h, sub_self, norm_zero] at h1
  have hP := (T3a_Pbd hG1 M z hz).1
  have h2 : ‖a j - b j‖ ≤ 0 := by
    rw [← mul_zero (‖z - 1‖ ^ (l - 1))] at h1
    exact le_of_mul_le_mul_left h1 (pow_pos hP _)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

theorem rootPowerCoeffs_eq (hG1 : G1) (M : ℕ) (hM : 1 ≤ M) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    {x : ℂ_[l]} (a : ℕ → ℂ_[l]) (ha : ∀ i, a i ∈ PadicCyclotomicLayer l M) (hx : x = ∑ i ∈ Finset.range l, a i * z ^ i) :
    ∀ j < l, rootPowerCoeffs M z x j = a j := by
  have h : ∃ a : ℕ → ℂ_[l], (∀ i, a i ∈ PadicCyclotomicLayer l M) ∧ x = ∑ i ∈ Finset.range l, a i * z ^ i := ⟨a, ha, hx⟩
  have hs := Classical.choose_spec h
  have e : rootPowerCoeffs M z x = Classical.choose h := by unfold rootPowerCoeffs; rw [dif_pos h]
  intro j hj
  rw [e]
  exact T3_uniq hG1 M hM z hz _ a hs.1 ha (hs.2.symm.trans hx) j hj

theorem rootPowerCoeffs_spec (hG1 : G1) (M : ℕ) (hM : 1 ≤ M) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    {x : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (M + 1)) : x = ∑ i ∈ Finset.range l, rootPowerCoeffs M z x i * z ^ i := by
  obtain ⟨a, ha, hxa⟩ := T3a_c2 hG1 M hM z hz x hx
  have h : ∃ a : ℕ → ℂ_[l], (∀ i, a i ∈ PadicCyclotomicLayer l M) ∧ x = ∑ i ∈ Finset.range l, a i * z ^ i := ⟨a, ha, hxa⟩
  unfold rootPowerCoeffs; rw [dif_pos h]; exact (Classical.choose_spec h).2

theorem normalizedTraceStep_self (hG1 : G1) (M : ℕ) (hM : 1 ≤ M) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    {a : ℂ_[l]} (ha : a ∈ PadicCyclotomicLayer l M) : normalizedTraceStep M z a = a := by
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  have := rootPowerCoeffs_eq hG1 M hM z hz (x := a) (fun i => if i = 0 then a else 0)
    (fun i => by split_ifs; exacts [ha, zero_mem _])
    (by simp [ite_mul, Finset.sum_ite_eq', Finset.mem_range, hl0]) 0 hl0
  simpa [normalizedTraceStep] using this

theorem normalizedTraceStep_lin (hG1 : G1) (M : ℕ) (hM : 1 ≤ M) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1)))
    {x y c : ℂ_[l]} (hx : x ∈ PadicCyclotomicLayer l (M + 1)) (hy : y ∈ PadicCyclotomicLayer l (M + 1)) (hc : c ∈ PadicCyclotomicLayer l M) :
    normalizedTraceStep M z (c * x + y) = c * normalizedTraceStep M z x + normalizedTraceStep M z y := by
  have hl0 : 0 < l := (Fact.out : l.Prime).pos
  have e1 := rootPowerCoeffs_spec hG1 M hM z hz hx
  have e2 := rootPowerCoeffs_spec hG1 M hM z hz hy
  have := rootPowerCoeffs_eq hG1 M hM z hz (x := c * x + y)
    (fun i => c * rootPowerCoeffs M z x i + rootPowerCoeffs M z y i)
    (fun i => add_mem (mul_mem hc (rootPowerCoeffs_mem _ _ _ _)) (rootPowerCoeffs_mem _ _ _ _))
    (by
      calc c * x + y = c * (∑ i ∈ Finset.range l, rootPowerCoeffs M z x i * z ^ i) +
          ∑ i ∈ Finset.range l, rootPowerCoeffs M z y i * z ^ i := by rw [← e1, ← e2]
        _ = _ := by rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring) 0 hl0
  simpa [normalizedTraceStep] using this

end PadicSections.G.SectionDatumSenTheory
