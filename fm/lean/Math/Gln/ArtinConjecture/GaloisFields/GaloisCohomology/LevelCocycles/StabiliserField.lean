import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.LevelCocycles.Stabiliser

set_option autoImplicit false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ArtinGaloisProofs.StabilizerFiniteIndex

lemma stab_field {p : ℕ} (hp : p.Prime) {F : Fld} (hF : FiniteDimensional ℚ F) {X : Type} [AddCommGroup X]
    [Finite X] {a : G → X → X} {z : G → X} (hz : ArtinGalois.Newton.Z1 (Gal F) a z)
    (hc : ArtinGalois.Newton.C1S F (fun P => (p : Zb) ∈ P) z) :
    ∃ Ω : Fld, FiniteDimensional ℚ Ω ∧ F ≤ Ω ∧ F.relfinrank Ω ≤ Nat.card X ∧
      (∀ P : Ideal Zb, P.IsMaximal → Off {p} P → Ine P ⊓ Gal F ≤ Gal Ω) ∧ Gal Ω = Stab F z := by
  obtain ⟨N, ⟨fN, -, hN⟩, hfac⟩ := hc
  have fd : FiniteDimensional ℚ ((N ⊔ F : Fld)) := inferInstance
  have hsub : Gal N ⊓ Gal F ≤ Stab F z := fun u hu =>
    ⟨hu.2, fun h hh => hfac h hh u ⟨hu.2, hu.1⟩⟩
  have hO : IsOpen ((Stab F z : Subgroup G) : Set G) := Subgroup.isOpen_mono
    (H₁ := Gal (N ⊔ F)) (by rw [Gal_sup]; exact hsub) (isOpen_Gal (N ⊔ F))
  let Ω : Fld := IntermediateField.fixedField (Stab F z)
  have e : Gal Ω = Stab F z :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Stab F z, (Stab F z).isClosed_of_isOpen hO⟩
  have hle : F ≤ Ω := fun x hx => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g hg; exact mem_Gal.1 hg.1 x hx
  have fd' : FiniteDimensional ℚ Ω :=
    (InfiniteGalois.isOpen_iff_finite Ω).1 (by change IsOpen (Gal Ω : Set G); rwa [e])
  refine ⟨Ω, fd', hle, ?_, fun P hP hB => ?_, e⟩
  · rw [(relfinrank_eq hle).1, e]; exact stab_index hz
  · have hpP : (p : Zb) ∉ P := hB p (Finset.mem_singleton_self p) hp
    rw [e]
    exact fun g hg => hsub ⟨hN P hP hpP hg, hg.2⟩

end ArtinGaloisProofs.StabilizerFiniteIndex
