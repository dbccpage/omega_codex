import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GoodPointsCuspidal
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Fam.muZero_holds : ArtinGalois.Fam.MuZero := by
  unfold ArtinGalois.Fam.MuZero
  intro B D χ h τ
  exact ArtinGaloisProofs.f7_71.m_zero χ h τ
