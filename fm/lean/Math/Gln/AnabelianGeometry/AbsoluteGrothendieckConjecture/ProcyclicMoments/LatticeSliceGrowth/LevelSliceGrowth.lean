import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Cells
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.SliceFourierTransform

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.D AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def projectOffForms {ι : Type} [Fintype ι] (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (e₁ e₂ : Lat p ι) :
    C(Lat p ι, Lat p ι) :=
  ⟨fun y => y - s y • e₁ - s'' y • e₂, by
    have h1 := continuous_lattice_form s
    have h2 := continuous_lattice_form s''
    fun_prop⟩

theorem projectOffForms_apply {ι : Type} [Fintype ι] (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (e₁ e₂ y : Lat p ι) :
    projectOffForms s s'' e₁ e₂ y = y - s y • e₁ - s'' y • e₂ := rfl

theorem projectOffForms_add {ι : Type} [Fintype ι] (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (e₁ e₂ y z : Lat p ι) :
    projectOffForms s s'' e₁ e₂ (y + z) = projectOffForms s s'' e₁ e₂ y + projectOffForms s s'' e₁ e₂ z := by
  simp only [projectOffForms_apply, map_add, add_smul]
  abel

theorem projectOffForms_zero {ι : Type} [Fintype ι] (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (e₁ e₂ : Lat p ι) :
    projectOffForms s s'' e₁ e₂ 0 = 0 := by
  simp [projectOffForms_apply]

theorem projectOffForms_sub {ι : Type} [Fintype ι] (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (e₁ e₂ y z : Lat p ι) :
    projectOffForms s s'' e₁ e₂ y - projectOffForms s s'' e₁ e₂ z = projectOffForms s s'' e₁ e₂ (y - z) := by
  simp only [projectOffForms_apply, map_sub, sub_smul]
  abel

theorem projectOffForms_cell {ι : Type} [Fintype ι] (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (e₁ e₂ y z : Lat p ι)
    (N : ℕ) (h : z ∈ cell p N y) : projectOffForms s s'' e₁ e₂ z ∈ cell p N (projectOffForms s s'' e₁ e₂ y) := by
  intro i
  rw [← Pi.sub_apply, projectOffForms_sub, projectOffForms_apply]
  have hr : (0 : ℝ) ≤ (p : ℝ) ^ (-(N : ℤ)) := (prime_zpow_pos _).le
  have hs : ‖s (z - y)‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := norm_form_le_of_forall_norm_le s _ _ hr (fun j => h j)
  have hs' : ‖s'' (z - y)‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := norm_form_le_of_forall_norm_le s'' _ _ hr (fun j => h j)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine padicInt_norm_sub_le_of_le (padicInt_norm_sub_le_of_le (h i) ?_) ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans hs
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans hs'

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
