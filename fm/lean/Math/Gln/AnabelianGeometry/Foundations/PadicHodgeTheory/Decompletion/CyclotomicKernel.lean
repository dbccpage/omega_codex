import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime]

theorem T2a_dense (x : ℂ_[l]) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ : ℂ_[l], IsAlgebraic ℚ_[l] x₀ ∧ ‖x - x₀‖ < δ := by
  have hd := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl l))
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x hδ
  refine ⟨(y : ℂ_[l]), ?_, ?_⟩
  · have h : IsAlgebraic ℚ_[l] y := Algebra.IsAlgebraic.isAlgebraic y
    rw [PadicComplex.coe_eq]
    exact h.algHom (IsScalarTower.toAlgHom ℚ_[l] (PadicAlgCl l) ℂ_[l])
  · rwa [dist_eq_norm] at hy

theorem T2a_mul_apply (σ τ : Au l) (z : ℂ_[l]) : (σ * τ) z = σ (τ z) := rfl

theorem T2a_chi_mul (σ τ : Au l) : chi (σ * τ) = chi σ * chi τ := by
  unfold chi; simp [map_mul]

theorem T2a_chi_one : chi (1 : Au l) = 1 := by
  unfold chi; simp

theorem Gk_mul_of_Gk₂ {k : FinitePadicSubfield l} {σ τ : Au l} (hσ : IsIsometryFixingField k σ) (hτ : IsIsometryFixingField k τ) : IsIsometryFixingField k (σ * τ) :=
  ⟨fun z => by rw [T2a_mul_apply, hσ.1, hτ.1], fun a ha => by
    rw [T2a_mul_apply, hτ.2 a ha, hσ.2 a ha]⟩

theorem Gk_one_aut (k : FinitePadicSubfield l) : IsIsometryFixingField k (1 : Au l) := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Gk_inv_of_Gk {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsIsometryFixingField k σ) : IsIsometryFixingField k σ⁻¹ := by
  refine ⟨fun z => ?_, fun a ha => ?_⟩
  · have h := hσ.1 (σ⁻¹ z)
    rw [← T2a_mul_apply, mul_inv_cancel] at h
    exact h.symm
  · have h := hσ.2 a ha
    have h2 : σ⁻¹ (σ a) = a := by rw [← T2a_mul_apply, inv_mul_cancel]; rfl
    rw [h] at h2; exact h2

theorem Hk_mul_of_Hk {k : FinitePadicSubfield l} {σ τ : Au l} (hσ : IsCyclotomicKernelElement k σ) (hτ : IsCyclotomicKernelElement k τ) : IsCyclotomicKernelElement k (σ * τ) :=
  ⟨Gk_mul_of_Gk₂ hσ.1 hτ.1, by rw [T2a_chi_mul, hσ.2, hτ.2, one_mul]⟩

theorem Hk_inv_of_Hk {k : FinitePadicSubfield l} {σ : Au l} (hσ : IsCyclotomicKernelElement k σ) : IsCyclotomicKernelElement k σ⁻¹ := by
  refine ⟨Gk_inv_of_Gk hσ.1, ?_⟩
  have h := T2a_chi_mul σ⁻¹ σ
  rw [inv_mul_cancel, T2a_chi_one, hσ.2, mul_one] at h
  exact h.symm

theorem Hk_one_aut (k : FinitePadicSubfield l) : IsCyclotomicKernelElement k (1 : Au l) := ⟨Gk_one_aut k, T2a_chi_one⟩

def CyclotomicKernelSubgroup (k : FinitePadicSubfield l) : Subgroup (Au l) where
  carrier := {σ | IsCyclotomicKernelElement k σ}
  mul_mem' := Hk_mul_of_Hk
  one_mem' := Hk_one_aut k
  inv_mem' := Hk_inv_of_Hk

theorem Hk_of_le_of_Hk {k k' : FinitePadicSubfield l} (h : k.1 ≤ k'.1) {σ : Au l} (hσ : IsCyclotomicKernelElement k' σ) : IsCyclotomicKernelElement k σ :=
  ⟨⟨hσ.1.1, fun a ha => hσ.1.2 a (h ha)⟩, hσ.2⟩

end PadicSections.G.SectionDatumSenTheory
