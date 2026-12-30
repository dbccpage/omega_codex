import Gln.AutomorphicForms.GeneralLinear.PlacesAndEmbeddings.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.PlacesTower
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.PlacesAndEmbeddings

theorem main : RecurrencesAndSeparation.St_pt → PlacesAlongEmbeddingTower := by
  intro h k E E' _ _ _ _ _ _ _ _ g
  refine ⟨?_, ?_, ?_⟩
  · intro w
    letI := g.toRingHom.toAlgebra
    haveI : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
    obtain ⟨h1, h2⟩ := (h k E).2.2.2 E' w
    refine ⟨h1, h2, ((h E E').2.1 w).2, ?_⟩
    intro N
    change (N : 𝓞 E) ∈ w.asIdeal.under (𝓞 E) ↔ _
    rw [Ideal.mem_under, map_natCast]
  · intro u
    letI := g.toRingHom.toAlgebra
    exact (h E E').1 u
  · intro L _ _ _ g' P
    letI a1 : Algebra E E' := g.toRingHom.toAlgebra
    letI a2 : Algebra E' L := g'.toRingHom.toAlgebra
    letI a3 : Algebra E L := (g'.comp g).toRingHom.toAlgebra
    haveI : IsScalarTower E E' L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
    exact ((h E E').2.2.2 L P).1.symm

end GeneralLinearForms.Proofs₂.PlacesTower
