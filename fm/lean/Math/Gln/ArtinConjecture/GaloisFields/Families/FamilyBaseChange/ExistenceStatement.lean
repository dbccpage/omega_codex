import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam ArtinGalois.Fam.F9_one

def PExist : Prop := ∀ [CanP], Up → AutomorphicInputs → WeightRingProperties → FamilyThroughAnchorTheorems → ApiRec → BaseChangeTowerProperties → ToralBaseChangeIsForm → HeckeBaseChangeHom → FamilyLevelIndependence → HeckePolynomialRootPowers →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (D' : Datum B) (L : DatumLiesOver D D'), ContainsBadPlacesAbove D D' → D'.SatisfiesStandingConditions → D'.IsGal →
    ∀ φ0' : RamanujanSelberg.G D'.K D'.N → ℂ, IsCuspidalBaseChange₃ φ0 φ0' → ∀ 𝔊' : Loci D' c, Canon 𝔊' → ∀ 𝓕' : FamilyThroughAnchor 𝔊' φ0',
      (∀ g : WeightGroup D', 𝓕'.χ0.μ g = 𝓕.χ0.μ (L.ν (g, 1)).1) → ∃ f, IsFamilyBaseChangeMap 𝓕' 𝓕 L f

theorem join (hE : PExist) : N_join := by
  intro hA hB hC hD _ hUp hIns hS hFk hRec hTow hForm hT hLev B D c 𝔊 φ0 𝓕 D' L hS0 hyp227 hGal' φ0' hBC hU hUnr hNA
  obtain ⟨χ, hχμ, hχA⟩ := hA hUp hIns hS hTow hForm B D D' L 𝓕.χ0 φ0 hS0 𝓕.ok.1 𝓕.ok.2 hyp227 hGal' 𝓕.anc φ0'
    hBC hU hUnr hNA
  refine ⟨⟨χ, hχμ, hχA⟩, fun 𝔊' h𝔊' => ⟨?_, fun 𝓕' h𝓕' => ?_⟩⟩
  · obtain ⟨𝓕', h⟩ := hB hUp hIns hS hFk hTow hT B D c 𝔊 φ0 𝓕 D' L hS0 hyp227 hGal' φ0' χ hBC hU hUnr hχA hχμ 𝔊' h𝔊'
    exact ⟨𝓕', fun g => by rw [h]; exact hχμ g⟩
  · obtain ⟨f, hf⟩ := hE hUp hIns hS hFk hRec hTow hForm hT hLev hD B D c 𝔊 φ0 𝓕 D' L hS0 hyp227 hGal' φ0' hBC 𝔊' h𝔊'
      𝓕' h𝓕'
    exact ⟨f, hf, fun g hg => hC hUp hIns hS hFk hTow B D c 𝔊 φ0 𝓕 D' L 𝔊' φ0' 𝓕' g f hS0 hg hf⟩

end ArtinGaloisProofs.F9_one
