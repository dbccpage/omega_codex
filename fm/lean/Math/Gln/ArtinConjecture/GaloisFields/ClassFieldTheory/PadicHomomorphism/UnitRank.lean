import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.PadicHomomorphism
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.UnitLattice
set_option autoImplicit false

theorem ArtinGalois.AutomorphyLiftingGlobalData.lamUnit_holds : ArtinGalois.AutomorphyLiftingGlobalData.LamUnit := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.LamUnit
  intro K _ _ σ τ h
  exact ArtinGaloisProofs.UnitRankBound.main σ τ h.cx h.s2 h.t2 h.cm h.ns h.nst h.nt
