import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.CuspNormaliser

noncomputable section
open Pointwise

namespace PadicSections.G.Kal

variable {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}

theorem exists_inv_mul_mem_cuspGroupNormalizer (π : E →* G) (c : Fin n → π.ker) (i : Fin n)
    (hK : GenusZeroNumberField.Keeps π c) (e : E) : ∃ f : π.ker, (f : E)⁻¹ * e ∈ cuspGroupNormalizer π c i := by
  obtain ⟨f, hf⟩ := hK e i
  refine ⟨f, (mem_cuspGroupNormalizer_iff π c i _).2 fun z hz => ⟨?_, ?_⟩⟩
  · have hm : e * (z : E) * e⁻¹ ∈ (fun x : π.ker => (f : E) * (x : E) * (f : E)⁻¹) '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) := by
      rw [← hf]; exact ⟨z, hz, rfl⟩
    obtain ⟨z', hz', he⟩ := hm
    have : MulAut.conjNormal ((f : E)⁻¹ * e) z = z' := by
      apply Subtype.ext
      rw [coe_conjNormal_ker]
      have : (z' : E) = (f : E)⁻¹ * (e * (z : E) * e⁻¹) * f := by rw [← he]; group
      rw [this]; group
    rw [this]; exact hz'
  · have hm : (f : E) * (z : E) * (f : E)⁻¹ ∈ (fun x : π.ker => e * (x : E) * e⁻¹) '' (GenusZeroNumberField.KernelMarkedClosure π.ker c i : Set π.ker) := by
      rw [hf]; exact ⟨z, hz, rfl⟩
    obtain ⟨z', hz', he⟩ := hm
    have : MulAut.conjNormal ((f : E)⁻¹ * e)⁻¹ z = z' := by
      apply Subtype.ext
      rw [coe_conjNormal_ker]
      have : (z' : E) = e⁻¹ * ((f : E) * (z : E) * (f : E)⁻¹) * e := by rw [← he]; group
      rw [this]; group
    rw [this]; exact hz'

end PadicSections.G.Kal
