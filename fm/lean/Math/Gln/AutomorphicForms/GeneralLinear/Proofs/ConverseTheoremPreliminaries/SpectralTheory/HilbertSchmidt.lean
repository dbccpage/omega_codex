import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.CompactSymmetricOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.CompactOperator
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open MeasureTheory BoundedContinuousFunction Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness
open GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : St_hs := by
  intro X _ _ _ _ μ _ V A C hcl hb hs
  have : CompleteSpace V := hcl.completeSpace_coe
  obtain ⟨J0, hJ0⟩ : ∃ J0 : V →L[ℂ] Lp ℂ 2 μ, ∀ φ : V, J0 φ = toLp 2 μ ℂ φ.1 :=
    ⟨(toLp 2 μ ℂ).comp V.subtypeL, fun _ => rfl⟩
  obtain ⟨Hs, hHs⟩ : ∃ Hs : Submodule ℂ (Lp ℂ 2 μ), Hs = (LinearMap.range (J0 : V →ₗ[ℂ] Lp ℂ 2 μ)).topologicalClosure :=
    ⟨_, rfl⟩
  have hHc : IsClosed (Hs : Set (Lp ℂ 2 μ)) := by rw [hHs]; exact Submodule.isClosed_topologicalClosure _
  have : CompleteSpace Hs := hHc.completeSpace_coe
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℂ 2 μ) := inferInstance
  have : TopologicalSpace.SeparableSpace Hs := inferInstance
  have hmem : ∀ φ, J0 φ ∈ Hs := fun φ => by
    rw [hHs]; exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ φ)
  obtain ⟨J, hJ⟩ : ∃ J : V →L[ℂ] Hs, ∀ φ, (J φ : Lp ℂ 2 μ) = J0 φ := ⟨J0.codRestrict Hs hmem, fun _ => rfl⟩
  have hd : DenseRange J := by
    refine Subtype.dense_iff.2 ?_
    rw [← Set.range_comp]
    show (Hs : Set (Lp ℂ 2 μ)) ⊆ closure (Set.range fun φ => (J φ : Lp ℂ 2 μ))
    simp only [hJ]
    rw [hHs, Submodule.topologicalClosure_coe]
    rfl
  have hin : ∀ φ ψ : V, inner ℂ (J φ) (J ψ) = ∫ x, ψ.1 x * conj (φ.1 x) ∂μ := fun φ ψ => by
    rw [Submodule.coe_inner, hJ, hJ, hJ0, hJ0]
    exact BoundedContinuousFunction.inner_toLp μ _ _
  have hb' : ∀ φ, ‖A φ‖ ≤ (|C| * ‖toLp 2 μ ℝ (const X (1 : ℝ))‖) * ‖J φ‖ := fun φ => by
    have h1 : (0 : ℝ) ≤ ∫ x, ‖φ.1 x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have h2 := l1 μ φ.1
    have h3 : ‖J φ‖ = ‖toLp 2 μ ℂ φ.1‖ := by rw [← hJ0, ← hJ]; rfl
    calc ‖A φ‖ = ‖(A φ).1‖ := rfl
      _ ≤ C * ∫ x, ‖φ.1 x‖ ∂μ := hb φ
      _ ≤ |C| * ∫ x, ‖φ.1 x‖ ∂μ := mul_le_mul_of_nonneg_right (le_abs_self C) h1
      _ ≤ |C| * (‖toLp 2 μ ℝ (const X (1 : ℝ))‖ * ‖toLp 2 μ ℂ φ.1‖) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
      _ = _ := by rw [h3]; ring
  have hK : ∀ B : Hs →L[ℂ] V, IsCompactOperator (J ∘L B) := fun B => by
    have h1 := cpt μ (V.subtypeL ∘L B)
    have h2 := h1.codRestrict (V := Hs) (fun x => by
      have := hmem (B x)
      rw [hJ0] at this
      exact this) hHc
    have e : (⇑(J ∘L B) : Hs → Hs) = Set.codRestrict (⇑(toLp 2 μ ℂ ∘L (V.subtypeL ∘L B))) Hs (fun x => by
      have := hmem (B x)
      rw [hJ0] at this
      exact this) := funext fun x => Subtype.ext (by
        show (J (B x) : Lp ℂ 2 μ) = _
        rw [hJ, hJ0]; rfl)
    rw [e]
    exact h2
  obtain ⟨r1, r2⟩ := apply_apply_eq_zero_of_orthogonal_eigenspaces J A _ hd hb' (fun φ ψ => by rw [hin, hin]; exact (hs ψ φ).symm) hK
  refine ⟨r1, fun φ hφ => r2 φ fun c hc e he => ?_⟩
  rw [hin]
  exact hφ c hc e he

end GeneralLinearForms.Proofs₂.HilbertSchmidtCompactness
