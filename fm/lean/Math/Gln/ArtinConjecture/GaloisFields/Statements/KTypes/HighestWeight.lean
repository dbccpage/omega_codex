import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def WtC : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (t : T0 D)
  (v : (⋀[ℂ]^D.β (ComplexLieAlgebraCoordinates D)) × (⋀[ℂ]^(D.β + 1) (ComplexLieAlgebraCoordinates D))),
  v ∈ Submodule.span ℂ {w | ∃ k, InUnitaryCompactSubgroup D k ∧
    w = (exteriorPower.map D.β (adL D k) (exteriorPower.ιMulti ℂ D.β (positiveRootVector D j)),
      exteriorPower.map (D.β + 1) (adL D k)
        (exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (positiveRootVector D j) (fun _ : Fin 1 => dg D t))))} →
  (∀ k, InCompactTorus D k → (exteriorPower.map D.β (adL D k) v.1, exteriorPower.map (D.β + 1) (adL D k) v.2) =
    CompactTorusCharacter D j (SumPositiveRoots D) k • v) →
  ∃ c : ℂ, v = c • (exteriorPower.ιMulti ℂ D.β (positiveRootVector D j),
    exteriorPower.ιMulti ℂ (D.β + 1) (Fin.append (positiveRootVector D j) (fun _ : Fin 1 => dg D t)))
def WedgeRaisingOfWeight : Prop := WtC → WedgeRaisingMap
end ArtinGalois.HarmonicFormComparison
