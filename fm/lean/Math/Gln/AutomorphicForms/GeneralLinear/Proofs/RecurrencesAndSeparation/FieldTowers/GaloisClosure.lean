import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldTowerGaloisClosure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation

theorem top (d : ℕ) (F K M : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra F K] [Algebra F M] [IsGalois F M] (hs : Group.IsSolvable Gal(M/F)) (g : K →ₐ[F] M) :
    @IsSolubleOrLowDegreeStep d K M _ _ _ _ g.toRingHom.toAlgebra := by
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  refine Or.inl ⟨inferInstance, ?_⟩
  let φ : Gal(M/K) →* Gal(M/F) :=
    { toFun := fun σ => σ.restrictScalars F
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact solvable_of_solvable_injective (f := φ) (AlgEquiv.restrictScalars_injective F)

theorem main : St_M → GaloisStepEmbedding := by
  intro hM d hd F K _ _ _ _ _ h
  rcases h with ⟨hg, hs⟩ | h
  · exact ⟨K, inferInstance, inferInstance, inferInstance, hg, Or.inl ⟨hg, hs⟩, ⟨AlgHom.id F K⟩, fun g => top d F K K hs g⟩
  · obtain ⟨M, i1, i2, i3, hg, hn, hs⟩ := hM F K
    have hs' := hs (h.trans hd)
    exact ⟨M, i1, i2, i3, hg, Or.inl ⟨hg, hs'⟩, hn, fun g => top d F K M hs' g⟩

end GeneralLinearForms.Proofs₂.FieldTowerGaloisClosure
