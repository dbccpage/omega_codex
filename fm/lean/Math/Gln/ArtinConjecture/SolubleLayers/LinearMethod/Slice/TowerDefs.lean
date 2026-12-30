import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ThetaFunctionsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.CentralTwist
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TowerIdentities
noncomputable section
namespace ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR}

theorem SliceTheory.Fld.z (L : SliceTheory.Fld D) : Z.Reached D.toR L.U := by
  obtain ⟨U, h⟩ := L
  induction h with
  | K => exact Z.reached_K _
  | Kω => exact Z.reached_Kω _
  | step _ a b c ih => exact ih.step a b c

def SliceTheory.Meas.of (𝒯 : Fam.Tower D X.Λ) (V : Fam.Values D.B D.basic) : SliceTheory.Meas X where
  Θ t b L T := Fam.CentralTwist.centre D X.Λ L.le_K T.S (𝒯.Θ L.z V b T.S t)
  H L := (𝒯.fam L.U L.z).H

end ArtinSoluble.L
