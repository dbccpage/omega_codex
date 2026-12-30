import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.UnramifiedRepresentations
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.TwistedRepresentation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnitaryUnramifiedCharExistence

variable {x : LocalCorrespondence.LF}

theorem unr_cont {χ : x.Kˣ →* ℂˣ} (h : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) : Continuous χ := by
  refine continuous_of_continuousAt_one χ ?_
  refine (continuousAt_const (y := (1 : ℂˣ))).congr ?_
  have h1 : {y : x.K | Valued.v y = Valued.v (1 : x.K)} ∈ nhds ((1 : x.Kˣ) : x.K) := by
    rw [Units.val_one]; exact Valued.locally_const (by simp)
  filter_upwards [Units.continuous_val.continuousAt h1] with z hz
  simp only [Set.mem_preimage, Set.mem_setOf_eq, map_one] at hz
  exact (h z hz).symm

theorem one_char {k : Type} [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ χ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) 1, ∃ c, ArtinGalois.AutomorphicHeckeAnalysis.URep2.IsUnramifiedCharWithValue w c u ∧ χ.IsCentralCharacter c := by
  have h0 : u ≠ 0 := by rintro rfl; simp at hu
  have hc := ArtinGaloisProofs.FamilyCount.unrChar_unr (x := LocalCorrespondence.lf w) (Units.mk0 u h0)⁻¹
  obtain ⟨σ, hσ⟩ := LocalCorrespondence.GenericIrreducibleCharacters.one _ (unr_cont hc)
  refine ⟨σ, _, ⟨fun z hz => hc z (ArtinGaloisProofs.f43.norm_one_iff.1 hz), fun ϖ hϖ => ?_⟩, hσ⟩
  rw [ArtinGaloisProofs.FamilyCount.unrChar_unif (x := LocalCorrespondence.lf w) _ hϖ, inv_inv, Units.val_mk0]

end ArtinGaloisProofs.UnitaryUnramifiedCharExistence

theorem ArtinGalois.AutomorphicHeckeAnalysis.URep2.unramifiedCharactersExist_holds : ArtinGalois.AutomorphicHeckeAnalysis.URep2.UnramifiedCharactersExist := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.URep2.UnramifiedCharactersExist
  intro k _ _ w N e he
  choose χ hχ using fun i => ArtinGaloisProofs.UnitaryUnramifiedCharExistence.one_char w (he i)
  exact ⟨χ, hχ⟩
