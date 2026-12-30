import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.TraceAdditivity
import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Statements

noncomputable section
namespace PadicSections
namespace G

open PadicSections.G.SplitTraceAdditivity

theorem augmentationSequenceTrace_holds : PadicSections.G.SemidirectIntRepresentation.AugmentationSequenceTrace := by
  intro l _ P W _ _ _ _ _ _ _ _ ε au hau hr f g hfg hag hf
  have hgk : ∀ w ∈ LinearMap.ker au, g w ∈ LinearMap.ker au := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    rw [← LinearMap.comp_apply au g, hag, hw]
  have e2 := tr_split' au hau g LinearMap.id (by rw [hag, LinearMap.id_comp])
    (LinearMap.ker au) (fun x => LinearMap.mem_ker) hgk
  have hmem : ∀ p, ε p ∈ LinearMap.ker au := fun p => hr ▸ LinearMap.mem_range_self ε p
  let π : P →ₗ[ℤ_[l]] LinearMap.ker au := LinearMap.codRestrict (LinearMap.ker au) ε hmem
  have hπ : Function.Surjective π := by
    rintro ⟨w, hw⟩
    rw [← hr] at hw
    obtain ⟨p, rfl⟩ := hw
    exact ⟨p, rfl⟩
  have hc : π ∘ₗ f = (g.restrict hgk) ∘ₗ π := by
    ext p
    simp only [π]
    exact LinearMap.congr_fun hfg p
  have e1 := tr_split' π hπ f (g.restrict hgk) hc (LinearMap.ker ε)
    (fun x => by simp [π, Subtype.ext_iff]) hf
  have h1 : LinearMap.trace ℤ_[l] ℤ_[l] LinearMap.id = 1 := by
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  rw [e1, e2, h1]
  ring

end G
end PadicSections
