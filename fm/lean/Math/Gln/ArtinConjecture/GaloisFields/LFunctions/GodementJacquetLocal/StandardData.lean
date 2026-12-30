import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.LocalSeries
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.LocalZetaFourier

theorem llc : LocalCorrespondence.LLC := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal

theorem stdD : ArtinGalois.HeckeEigenStandardLevel.StandardCharacterSelfDualMeasure := by
  unfold ArtinGalois.HeckeEigenStandardLevel.StandardCharacterSelfDualMeasure
  intro K _ _ w
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.F.exists_std (K := K) w
  have hc : Continuous ψ := WeilDeligneTheory.F.cont_of_triv (n := 0) fun y hy => hψ.1 y (by simpa using hy)
  obtain ⟨D, hD⟩ := (llc.2.1.1 (LocalCorrespondence.lf w)).2.1 ψ hc hψ.ne
  refine ⟨D, ?_⟩
  rw [hD]
  refine ⟨hc, fun a ha => ?_⟩
  rw [hψ.2 a ha]
  show Circle.exp _ = _
  congr 1; ring

end ArtinGaloisProofs.LocalZetaFourier
