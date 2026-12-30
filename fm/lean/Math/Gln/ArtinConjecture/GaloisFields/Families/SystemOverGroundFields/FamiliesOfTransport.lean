import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.TransportStatement
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
set_option autoImplicit false
open ArtinGalois.Fam (Base Datum F0 Lies DatumLiesOver)
noncomputable section
namespace ArtinGaloisProofs.rk_sk

theorem gal_anti {k l : DworkFamily.St.Fld} (h : k ≤ l) {g : DworkFamily.St.AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal l) : g ∈ DworkFamily.St.Gal k := by
  intro x
  exact hg ⟨x.1, h x.2⟩

theorem nn_map {F₀ F F' : DworkFamily.St.Fld} [NumberField F₀] [NumberField F] [NumberField F'] (h : F₀ ≤ F) (h' : F₀ ≤ F')
    (hF : F ≤ F') (n : Ideal (NumberField.RingOfIntegers F₀)) :
    n.map (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h').toRingHom) =
      (n.map (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom)).map
        (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion hF).toRingHom) := by
  rw [Ideal.map_map]
  congr 1

theorem of_transport [ArtinGalois.Fam.CanP] (hT : Transport) : ArtinGalois.ReciprocityTheoremAssembly.K_sk := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.K_sk
  intro hF B Δ D₀ A₀ hA₀ hD₀
  obtain ⟨I, D, hDo, hall, hov, hcoh, hnn, hq⟩ := hT B Δ D₀ A₀ hA₀ hD₀
  have f0 := (hF.f0 B Δ.d1 Δ.d2 Δ.d3 Δ.d4 Δ.d5 Δ.d6 Δ.d7 Δ.d8 Δ.d9 Δ.d10 Δ.d11 Δ.base).2
  choose A hA using fun i => f0 (D i) (hDo i)
  have gr : ∀ i, ArtinGalois.ReciprocityTheoremAssembly.BelongsToGroundField Δ (A i) := fun i => ⟨hDo i, (hA i).1, (hA i).2⟩
  have axisCharacterTheorem₂ : ∀ i, ∃ φ, (A i).IsPi 1 φ ∧ ArtinGalois.Fam.IsInv φ := fun i =>
    hF.axisCharacterTheorem₂ B (D i) (A i) 1 (hDo i).2.2.2.2.2.2.1 (hDo i).2.2.2.2.2.2.2.1 (hDo i).2.2.2.2.2.1 IsOfFinOrder.one
  choose φ hφ using axisCharacterTheorem₂
  refine ⟨I, ⟨⟨D, A, gr, hall, hov, hcoh, ?_, ?_, φ, ?_⟩⟩⟩
  · intro i i' L
    obtain ⟨h, hh⟩ := hnn i
    obtain ⟨h', hh'⟩ := hnn i'
    rw [hh', hh]
    exact nn_map h h' L.hF _
  · intro i a n P hP hle
    obtain ⟨g, hg, hω⟩ := hq i a n P hP
    have hgK := hle hg
    have hgM : g ∈ DworkFamily.St.Gal (A i).Mt := gal_anti le_sup_right hgK
    have h1 := (((A i).hMt g).1 hgM).2.2
    rw [(hA i).1.2.1] at h1
    rw [h1] at hω
    exact absurd hω (by decide)
  · intro i c hc
    exact ⟨⟨(hDo i).2.2.2.2.2.2.1, (hDo i).2.2.2.2.2.2.2.1⟩, (hDo i).2.2.2.2.2.1, hc (D i) (A i) (gr i), (hφ i).1⟩

end ArtinGaloisProofs.rk_sk
