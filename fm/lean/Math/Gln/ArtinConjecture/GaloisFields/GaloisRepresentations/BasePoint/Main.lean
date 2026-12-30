import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.ConjugateSelfDual
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.Unramified
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.Reduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.Breaks

set_option autoImplicit false

noncomputable section

theorem ArtinGalois.BNodes.seed_holds : ArtinGalois.BNodes.Seed := by
  intro hB p _ d1 d2 d3 d4 d5 d6 d7 d8
  exact ⟨ArtinGalois.BNodes.seedConjugateSelfDual_holds p d1 d2 d3 d4 d5 d6 d7 d8,
    ArtinGalois.BNodes.seedUnr_holds p d1 d2 d3 d4 d5 d6 d7 d8,
    ArtinGalois.BNodes.seedStep_holds p d1 d2 d3 d4 d5 d6 d7 d8,
    ArtinGalois.BNodes.seedRed_holds p d1 d2 d3 d4 d5 d6 d7 d8,
    ArtinGalois.BNodes.seedSingleBreak_holds hB p d1 d2 d3 d4 d5 d6 d7 d8⟩
