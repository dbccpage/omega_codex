import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.RieszHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.UnitaryCentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Isomorphism
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.IrreducibleTensor
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.IsomorphismInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.componentsSupercuspidalUnitary_holds : ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.ComponentsSupercuspidalUnitary := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.ComponentsSupercuspidalUnitary ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro hH k _ _ k' L K _ _ hS T gc hB g n O hn Tw hN i τ v hv h φ σ hm hl
  have hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc := hH.2.2.2.2.2.2.1
  have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
  have hvS : v.1 ∈ Tw.S := Finset.mem_subtype.1 hv
  refine ⟨?_, ArtinGaloisProofs.CentralCharacterFromLocal.cc_of_loc hl⟩
  obtain ⟨hφ, hM⟩ := hm
  have hwS : (g.Qs v h).w ∈ Tw.Sd ∪ Tw.Sf := hw ▸ hvS
  rcases Finset.mem_union.1 hwS with hd | hf
  · have hE := hM.2.2.2.1 _ hd
    have hEll := ArtinGaloisProofs.TensorFunctionalEquation.ell_of_elliptic hSL ArtinGalois.BaseChangeLemmaOfInputs.sphericalCuspFormTranslateClaim_holds i.1 _
      (⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ : RamanujanSelberg.Form k) hl.1 hE σ hl
    exact ArtinGalois.EllipticWhittakerLocal.ellipticSupercuspidalClaim_holds _ _ _ σ (by omega) hEll
  · obtain ⟨σ', hl', hsc⟩ := (hM.2.2.2.2 _ hf).2
    have hiso := ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.locIso_holds k Tw n i τ _ φ φ σ' σ ⟨hφ, hM⟩ ⟨hφ, hM⟩ hl' hl
    exact ArtinGaloisProofs.PureDataAtPlaces.iso_sc hiso hsc
