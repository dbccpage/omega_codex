import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedBaseChange.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RootOfUnityAdjunction
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem norm_eq_mem (F : PadicCoeffField p) {ζ : Qp p} {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) (hζ : ζ ^ N = 1)
    {y : Qp p} (hy : y ∈ adj F ζ) : ∃ a ∈ F, ‖y‖ = ‖a‖ := by
  obtain ⟨a, hya, hle⟩ := ortho F hN hp hζ (mem_adj.1 hy)
  set d := (minpoly F ζ).natDegree
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · refine ⟨0, zero_mem _, ?_⟩
    rw [hya, h0]; simp
  · obtain ⟨j, hj, hmax⟩ := (Finset.range d).exists_max_image (fun i => ‖(a i : Qp p)‖)
      (Finset.nonempty_range_iff.2 h0.ne')
    refine ⟨a j, (a j).2, le_antisymm ?_ (hle j)⟩
    rw [hya]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i hi => ?_
    rw [norm_mul, norm_pow, norm_eq_one_of_pow_eq_one₇ hN hζ, one_pow, mul_one]
    exact hmax i hi

theorem isUnifL_adj {K : PadicCoeffField p} {π : Qp p} (h : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsUnifL K π) {ζ : Qp p} {N : ℕ} (hN : 0 < N)
    (hp : ¬ p ∣ N) (hζ : ζ ^ N = 1) : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsUnifL (adj K ζ) π := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨le_adj K ζ h1, h2, h3, fun y hy hy1 => ?_⟩
  obtain ⟨a, ha, hn⟩ := norm_eq_mem K hN hp hζ hy
  rw [hn] at hy1 ⊢
  exact h4 a ha hy1

theorem isUnif_adj {E : PadicCoeffField p} {ϖ : Qp p} (h : IsUnif E ϖ) {ζ : Qp p} {N : ℕ} (hN : 0 < N)
    (hp : ¬ p ∣ N) (hζ : ζ ^ N = 1) : IsUnif (adj E ζ) ϖ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨le_adj E ζ h1, h2, h3, fun y hy hy1 => ?_⟩
  obtain ⟨a, ha, hn⟩ := norm_eq_mem E hN hp hζ hy
  rw [hn] at hy1 ⊢
  exact h4 a ha hy1

theorem res_adj (K E : PadicCoeffField p) (hres : ∀ a : OE E, ∃ b ∈ K, ‖b‖ ≤ 1 ∧ ‖(a : Qp p) - b‖ < 1)
    {ζ : Qp p} {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) (hζ : ζ ^ N = 1) :
    ∀ a : OE (adj E ζ), ∃ b ∈ adj K ζ, ‖b‖ ≤ 1 ∧ ‖(a : Qp p) - b‖ < 1 := by
  intro a
  obtain ⟨c, hac, hle⟩ := ortho E hN hp hζ (mem_adj.1 a.2.1)
  have hc1 : ∀ i, ‖(c i : Qp p)‖ ≤ 1 := fun i => (hle i).trans a.2.2
  have hres' : ∀ i, ∃ b ∈ K, ‖b‖ ≤ 1 ∧ ‖(c i : Qp p) - b‖ < 1 := fun i =>
    hres ⟨(c i : Qp p), (c i).2, hc1 i⟩
  choose b hbK hb1 hbc using hres'
  set d := (minpoly E ζ).natDegree
  have hζ1 := norm_eq_one_of_pow_eq_one₇ hN hζ
  refine ⟨∑ i ∈ Finset.range d, b i * ζ ^ i, ?_, ?_, ?_⟩
  · exact sum_mem fun i _ => mul_mem (le_adj K ζ (hbK i)) (pow_mem (self_mem_adj K ζ) _)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_pow, hζ1, one_pow, mul_one]; exact hb1 i
  · rw [hac, ← Finset.sum_sub_distrib]
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0]; simp
    · obtain ⟨j, hj, hmax⟩ := (Finset.range d).exists_max_image (fun i => ‖(c i : Qp p) - b i‖)
        (Finset.nonempty_range_iff.2 h0.ne')
      refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
        fun i hi => ?_) (hbc j)
      rw [← sub_mul, norm_mul, norm_pow, hζ1, one_pow, mul_one]
      exact hmax i hi

end ArtinAllFieldsProofs.RootOfUnityAdjunction
