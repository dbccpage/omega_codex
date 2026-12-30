import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveMonoid.PositiveOperatorsCommute
set_option autoImplicit false
open scoped Classical
noncomputable section
open ArtinGalois.Fam

theorem ArtinGalois.Fam.positiveCommuteOfMultiplicative_holds : ArtinGalois.Fam.PositiveCommuteOfMultiplicative := by
  intro hReps hNW6 hEU hLoc hMul hSym
  unfold PositiveOperatorsCommute
  intro B D c W0 n 𝔞 cc ψ ψ' w hop hw hb hb'
  exact ArtinGaloisProofs.BracketOperatorPositive.main D hReps hNW6 hEU hLoc hMul hSym c W0 n 𝔞 cc ψ ψ' w hop hw hb hb'
