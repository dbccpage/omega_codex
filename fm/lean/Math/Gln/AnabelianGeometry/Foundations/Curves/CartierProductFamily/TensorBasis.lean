import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.RationalDivisorFixed

noncomputable section

open Classical

namespace PadicSections.G.BiformBasisCoordinates

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem exists_basis_forms_functionsOver (hDe2 : DerivationStatementTwo) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    {L : IntermediateField K Ω} {D : C.Dv} (hD : D ∈ RationallySpannedDivisors C L) :
    ∃ (ι : Type) (_ : Fintype ι) (h : ι → C.F), (∀ i, h i ∈ C.FunctionSubfieldOver L ∧ h i ∈ Δ.FormsWithBoundedPoles D) ∧
      LinearIndependent Ω h ∧ Submodule.span Ω (Set.range h) = Δ.FormsWithBoundedPoles D := by
  obtain ⟨G, hG, -⟩ := JacobianConstruction.ra p K k Ω hp hU C hC L
  have hK0 : Δ.K₀ ∈ G := (hG _).2 ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 L).1
  have hDG : D ∈ G := (hG _).2 hD
  have hOv := (hG _).1 (G.add_mem hK0 hDG) 0
  have e0 : Δ.K₀ + D + C.nInf 0 = Δ.K₀ + D := by simp [Cv.nInf]
  rw [e0] at hOv
  set t : Set C.F := (Δ.FormsWithBoundedPoles D : Set C.F) ∩ C.FunctionSubfieldOver L with ht
  obtain ⟨b, hbt, hbsp, hbli⟩ := exists_linearIndependent Ω t
  have hfin : FiniteDimensional Ω (Δ.FormsWithBoundedPoles D) := (hC.2.1.1 (Δ.K₀ + D)).1
  have hbsub : Submodule.span Ω b = Δ.FormsWithBoundedPoles D := by
    rw [hbsp]
    exact hOv.symm
  have hbfin : b.Finite := by
    have hli' : LinearIndependent Ω (fun x : b => (⟨x.1, (hbt x.2).1⟩ : Δ.FormsWithBoundedPoles D)) :=
      LinearIndependent.of_comp (Δ.FormsWithBoundedPoles D).subtype hbli
    exact Set.finite_coe_iff.mp hli'.finite
  have : Fintype b := hbfin.fintype
  refine ⟨b, inferInstance, (↑), fun i => ⟨(hbt i.2).2, (hbt i.2).1⟩, hbli, ?_⟩
  rw [Subtype.range_coe]
  exact hbsub

theorem tmul_basis_span_eq_biforms {C₁ C₂ : Cv K Ω} (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (D : C₁.Dv × C₂.Dv)
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (h : ι₁ → C₁.F) (h' : ι₂ → C₂.F)
    (hli : LinearIndependent Ω h) (hli' : LinearIndependent Ω h')
    (hsp : Submodule.span Ω (Set.range h) = Δ₁.FormsWithBoundedPoles D.1)
    (hsp' : Submodule.span Ω (Set.range h') = Δ₂.FormsWithBoundedPoles D.2) :
    LinearIndependent Ω (fun ij : ι₁ × ι₂ => h ij.1 ⊗ₜ[Ω] h' ij.2) ∧
      Submodule.span Ω (Set.range (fun ij : ι₁ × ι₂ => h ij.1 ⊗ₜ[Ω] h' ij.2)) = TensorDifferentials Δ₁ Δ₂ D := by
  refine ⟨hli.tmul_of_isDomain hli', le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨ij, rfl⟩
    refine Submodule.subset_span ⟨h ij.1, ?_, h' ij.2, ?_, rfl⟩
    · rw [← hsp]; exact Submodule.subset_span ⟨ij.1, rfl⟩
    · rw [← hsp']; exact Submodule.subset_span ⟨ij.2, rfl⟩
  · unfold TensorDifferentials
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, x', hx', rfl⟩
    rw [← hsp, Submodule.mem_span_range_iff_exists_fun] at hx
    rw [← hsp', Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hx'
    rw [TensorProduct.sum_tmul]
    refine sum_mem fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    refine sum_mem fun j _ => ?_
    rw [TensorProduct.smul_tmul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

end PadicSections.G.BiformBasisCoordinates
