import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.CyclotomicAction

noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

theorem T7_D_hf0 : IsFixedByCyclotomicKernel₂ (0 : ℂ_[l]) := fun σ _ _ => map_zero σ

theorem isFixedByCyclotomicKernel_sum_mul {ι : Type} (s : Finset ι) (c : ι → ℚ_[l]) (t : ι → ℂ_[l])
    (ht : ∀ i, IsFixedByCyclotomicKernel₂ (t i)) : IsFixedByCyclotomicKernel₂ (∑ j ∈ s, algebraMap ℚ_[l] ℂ_[l] (c j) * t j) := by
  intro σ hσ hc
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, G0_A_fixQ σ hσ, ht j σ hσ hc]

theorem T7_D_R0 {γ : Au l} {N : ℕ} {L : ℝ} {R : ℂ_[l] → ℂ_[l]} (hR : Prj γ N L R) :
    R 0 = 0 := by
  have h := (hR.2 0 T7_D_hf0).2.1 0 T7_D_hf0 1 (one_mem _)
  simp only [one_mul, add_zero] at h
  have : R 0 + R 0 = R 0 + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

theorem T7_D_lin {γ : Au l} {N : ℕ} {L : ℝ} {R : ℂ_[l] → ℂ_[l]} (hR : Prj γ N L R)
    {ι : Type} (s : Finset ι) (c : ι → ℚ_[l]) (t : ι → ℂ_[l]) (ht : ∀ i, IsFixedByCyclotomicKernel₂ (t i)) :
    R (∑ j ∈ s, algebraMap ℚ_[l] ℂ_[l] (c j) * t j) =
      ∑ j ∈ s, algebraMap ℚ_[l] ℂ_[l] (c j) * R (t j) := by
  induction s using Finset.induction_on with
  | empty => simpa using T7_D_R0 hR
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      (hR.2 (t j) (ht j)).2.1 _ (isFixedByCyclotomicKernel_sum_mul s c t ht) _ (IntermediateField.algebraMap_mem _ _), ih]

theorem T7_D_kill {ι : Type} [Fintype ι] {γ : Au l} {N : ℕ} {L ε : ℝ}
    {R : ℂ_[l] → ℂ_[l]} (hR : Prj γ N L R) (hfix : ∀ a ∈ PadicCyclotomicLayer l N, γ a = a)
    (t : ι → ℂ_[l]) (ht : ∀ i, IsFixedByCyclotomicKernel₂ (t i)) (C : Matrix ι ι ℚ_[l])
    (hγ : ∀ i, γ (t i) = ∑ j, algebraMap ℚ_[l] ℂ_[l] (C i j) * t j)
    (hC : ∀ i j, ‖algebraMap ℚ_[l] ℂ_[l] (C i j) - (if i = j then 1 else 0)‖ ≤ ε)
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hLε : L * (Fintype.card ι * ε) < 1) : ∀ i, t i ∈ PadicCyclotomicLayer l N := by
  set y : ι → ℂ_[l] := fun i => t i - R (t i) with hy
  have hRt : ∀ i, R (t i) ∈ PadicCyclotomicLayer l N := fun i => (hR.2 _ (ht i)).1
  have key : ∀ i, γ (t i) - t i =
      ∑ j, (algebraMap ℚ_[l] ℂ_[l] (C i j) - if i = j then 1 else 0) * y j := by
    intro i
    have h1 : R (γ (t i)) = R (t i) := by rw [(hR.2 _ (ht i)).2.2.1, hfix _ (hRt i)]
    rw [hγ i, T7_D_lin hR _ _ _ ht] at h1
    have e1 : ∀ j, (algebraMap ℚ_[l] ℂ_[l] (C i j) - if i = j then 1 else 0) * y j =
        (algebraMap ℚ_[l] ℂ_[l] (C i j) * t j - algebraMap ℚ_[l] ℂ_[l] (C i j) * R (t j)) -
          (if i = j then y j else 0) := by
      intro j; split_ifs <;> simp [hy] <;> ring
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _), h1, hγ i]
    simp only [hy]; ring
  intro i
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact (IsEmpty.false i).elim
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖y i‖)
  have bound : ∀ i, ‖y i‖ ≤ L * (Fintype.card ι * ε) * ‖y i0‖ := by
    intro i
    have h2 := (hR.2 _ (ht i)).2.2.2.2.1
    rw [key i] at h2
    refine h2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ (Finset.univ : Finset ι),
        ‖(algebraMap ℚ_[l] ℂ_[l] (C i j) - if i = j then 1 else 0) * y j‖ ≤ ε * ‖y i0‖ := by
      intro j _
      rw [norm_mul]
      exact mul_le_mul (hC i j) (hi0 j) (norm_nonneg _) hε
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have h0 : ‖y i0‖ = 0 := by
    have := bound i0
    have hn := norm_nonneg (y i0)
    nlinarith
  have hyi : y i = 0 := by
    have := bound i
    rw [h0, mul_zero] at this
    exact norm_le_zero_iff.mp this
  have : t i = R (t i) := sub_eq_zero.mp hyi
  rw [this]; exact hRt i

end PadicSections.G.SectionDatumSenTheory
