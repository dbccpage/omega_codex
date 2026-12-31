import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.SmallerField
import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.RealCyclotomicField
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep

set_option autoImplicit false
open NumberField IsDedekindDomain
open ArtinGalois.Data DworkFamily.St
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.SolvableLayerTower
open ArtinGaloisProofs.DataTransportSubfield

theorem split_of (F : Fld) [NumberField F] (l : ℕ) (h : SplitIn F l) :
    ArtinGalois.FieldTowers.SplitsCompletely l F := by
  intro P hlP
  haveI := P.isPrime
  obtain ⟨Q, hQ, hQP⟩ := CharactersWithLocalConditions.exists_over P
  have hu : Q.under (𝓞 F) = P.asIdeal := congrArg HeightOneSpectrum.asIdeal hQP
  have hlQ : (l : Zb) ∈ Q := by
    have : (l : 𝓞 F) ∈ Q.under (𝓞 F) := hu ▸ hlP
    exact (CharactersWithLocalConditions.nat_mem_under F Q l).1 this
  have hD : CharactersWithLocalConditions.Dec Q ⊓ CharactersWithLocalConditions.GaloisFixingSubgroupOfAlgebra ℚ ≤ CharactersWithLocalConditions.GaloisFixingSubgroupOfAlgebra F := by
    rintro g ⟨hg, -⟩ x
    have := h Q hQ hlQ g hg 1 (x : Qb) x.2
    simpa using this
  obtain ⟨he, hf⟩ := ((CharactersWithLocalConditions.dict ℚ F Q).2).2 hD
  rw [hu] at he hf
  refine ⟨?_, ?_⟩
  · rw [ArtinGaloisProofs.SplitPrimesGaloisFields.ram_z]; exact he
  · rw [ArtinGaloisProofs.SplitPrimesGaloisFields.inr_z _ _ P.ne_bot]; exact hf

end ArtinGaloisProofs.SolvableLayerTower
