import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.NonEisenstein
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HarmonicEigenclass
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

set_option maxHeartbeats 800000 in
theorem eig_all {Q : ThetaMeasures.NumberFieldWithRank} [IsTotallyComplex Q.K] {Uw : ∀ w : RamanujanSelberg.Pl Q.K, Subgroup (GL (Fin Q.N) (w.adicCompletion Q.K))}
    {S : Set (RamanujanSelberg.Pl Q.K)} {A : RamanujanSelberg.Pl Q.K → Multiset ℂ} (M : ThetaMeasures.Z.WeightModel Q Uw S A) {i : ℕ}
    {x : AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i} (hx : ∀ p, M.x p • x = 0) (t : M.T) :
    t • x = algebraMap ℂ M.T (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t) • x := by
  induction t using MvPolynomial.induction_on with
  | C a =>
    have e : (MvPolynomial.C a : M.T) = algebraMap ℂ M.T a := rfl
    rw [e, AlgHom.commutes]
    rfl
  | add p q hp hq => rw [add_smul, hp, hq, map_add, map_add, add_smul]
  | mul_X p v hp =>
    have h : (MvPolynomial.X v - MvPolynomial.C (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A (MvPolynomial.X v)) : M.T) • x = 0 := hx v
    rw [sub_smul, sub_eq_zero] at h
    have e : (MvPolynomial.X v : M.T) • x = algebraMap ℂ M.T (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A (MvPolynomial.X v)) • x := h
    rw [mul_smul, e, smul_comm, hp, smul_smul, ← map_mul, map_mul (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A),
      mul_comm (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A p)]
end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HarmonicEigenclass
