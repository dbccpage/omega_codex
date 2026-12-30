import Gln.ArtinConjecture.GaloisFields.Parts.Part10
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

theorem iso_cast {x : LocalCorrespondence.LF} {m n : ℕ} (h : m = n) (σ τ : LocalCorrespondence.Irr x m) (hs : σ.Iso τ) :
    (h ▸ σ : LocalCorrespondence.Irr x n).Iso (h ▸ τ) := by
  subst h; exact hs

theorem cover : ArtinGaloisProofs.TraceWeightEstimate.Cover := by
  intro hSubgroupTreeOfCharts k _ _ Tw e t ht
  obtain ⟨f, hm⟩ := ht
  have hf : f.n = Tw.N := hm.1.1
  have hsph : ArtinGalois.Aut.Sph f.φ := hm.1.2.2.1
  obtain ⟨a, ε, r, hL⟩ := hSubgroupTreeOfCharts.llc.2.2.1
  have hC := hSubgroupTreeOfCharts.compF a ε r hL k f hsph
  refine ⟨f, f, hf, hf, hm, hm, ⟨fun z => (f.cusp.cen z).choose, ?_⟩, ?_⟩
  · have h := fun z => (f.cusp.cen z).choose_spec
    exact ⟨fun z g => h z g, fun z g => h z g⟩
  · intro w _
    obtain ⟨⟨σ, hσ, -⟩, huniq⟩ := hC.1 w
    exact ⟨σ, σ, hσ, hσ, iso_cast hf σ σ (huniq σ σ hσ hσ)⟩
end ArtinGaloisProofs.TraceWeightEstimate
