import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Correspondences.OpenPreimage

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

def GraphOverCover (C : Subgroup (HE.GK K × HE.GK K)) (H : Subgroup (HE.GK K)) (Y' : Cv K) (hA : ∀ g a, g ∈ H → (g, a) ∈ C → a ∈ Y'.G) :
    Subgroup (HE.GK K × HE.GK K) where
  carrier := {q | q.1 ∈ H ∧ ∃ a, (q.1, a) ∈ C ∧ a⁻¹ * q.2 ∈ GeometricProLKernelSet p l Y'}
  mul_mem' := by
    rintro ⟨g1, b1⟩ ⟨g2, b2⟩ ⟨h1, a1, ha1, hn1⟩ ⟨h2, a2, ha2, hn2⟩
    refine ⟨H.mul_mem h1 h2, a1 * a2, ?_, ?_⟩
    · have := C.mul_mem ha1 ha2
      rwa [Prod.mk_mul_mk] at this
    · have e : (a1 * a2)⁻¹ * (b1 * b2) = a2⁻¹ * (a1⁻¹ * b1) * a2⁻¹⁻¹ * (a2⁻¹ * b2) := by group
      change (a1 * a2)⁻¹ * (b1 * b2) ∈ GeometricProLKernelSet p l Y'
      rw [e]
      exact mul_mem_geometricProLKernelSet p l (conj_mem_geometricProLKernelSet p l (Y'.G.inv_mem (hA g2 a2 h2 ha2)) hn1) hn2
  one_mem' := by
    refine ⟨H.one_mem, 1, C.one_mem, ?_⟩
    change (1 : HE.GK K)⁻¹ * 1 ∈ GeometricProLKernelSet p l Y'
    rw [inv_one, one_mul]; exact one_mem_geometricProLKernelSet p l Y'
  inv_mem' := by
    rintro ⟨g, b⟩ ⟨h1, a, ha, hn⟩
    refine ⟨H.inv_mem h1, a⁻¹, ?_, ?_⟩
    · have := C.inv_mem ha
      rwa [Prod.inv_mk] at this
    · have e : a⁻¹⁻¹ * b⁻¹ = a * (a⁻¹ * b)⁻¹ * a⁻¹ := by group
      change a⁻¹⁻¹ * b⁻¹ ∈ GeometricProLKernelSet p l Y'
      rw [e]
      exact conj_mem_geometricProLKernelSet p l (hA g a h1 ha) (inv_mem_geometricProLKernelSet p l hn)

theorem mem_graphOverCover_iff {C : Subgroup (HE.GK K × HE.GK K)} {H : Subgroup (HE.GK K)} {Y' : Cv K} {hA : ∀ g a, g ∈ H → (g, a) ∈ C → a ∈ Y'.G}
    {q : HE.GK K × HE.GK K} :
    q ∈ GraphOverCover p l C H Y' hA ↔ q.1 ∈ H ∧ ∃ a, (q.1, a) ∈ C ∧ a⁻¹ * q.2 ∈ GeometricProLKernelSet p l Y' := Iff.rfl

end AffineCurveCorrespondences
end G
end PadicSections
