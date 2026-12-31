import Gln.ArtinConjecture.AllFields.EveryField.OrdinaryHypotheses
import Gln.ArtinConjecture.AllFields.Assembly.PatchedChains
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.SelmerDeterminant
namespace ArtinAllFields.EF
open ArtinSoluble

theorem ordinary : Ordinary := by
  intro p _ E odd
  let _ : Algebra ℤ_[p] (Z.K.Witt p) := Zeta.ZetaKatzMeasure.wittAlg
  have _ : IsCoef p (Z.K.Witt p) := Zeta.ZetaKatzMeasure.witt_coef
  obtain ⟨κ, ⟨s⟩⟩ := Zeta.ZetaKatzMeasure.exists_kroneckerClassFamily E odd
  exact ⟨{ κ := κ, std := s, Th := (Pat.real κ).toEnds.theory, real := Top.isReal s, partIII := Top.partIII s }⟩

end ArtinAllFields.EF
