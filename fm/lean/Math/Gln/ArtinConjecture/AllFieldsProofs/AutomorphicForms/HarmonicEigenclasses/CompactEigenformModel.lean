import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.Eigenclasses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.EigenRepresentativesAbstract
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterMembership
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.UnitaryWeightModel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
open AutomorphicCohomology (standardParabolic matRep coefficientCohomology latticeCoefficientCohomology)
namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactEigenRepresentative
open ArtinGaloisProofs.CompactEigenRepresentative

theorem eig_of {Q : ThetaMeasures.NumberFieldWithRank} [IsTotallyComplex Q.K] {Uw S A} (M : ThetaMeasures.Z.WeightModel Q Uw S A) {H : Type} [AddCommGroup H] [Module M.T H]
    {x : H} (hx : ∀ p, M.x p • x = 0) (t : M.T) :
    t • x = algebraMap ℂ M.T (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t) • x := by
  induction t using MvPolynomial.induction_on with
  | C c =>
    rw [show (MvPolynomial.C c : M.T) = algebraMap ℂ M.T c from rfl, AlgHom.commutes]
    rfl
  | add p q hp hq =>
    rw [add_smul, hp, hq, map_add, map_add, add_smul]
  | mul_X p q hp =>
    have hq : (MvPolynomial.X q : M.T) • x = algebraMap ℂ M.T (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A (MvPolynomial.X q)) • x := by
      have := hx q
      rw [ThetaMeasures.Z.WeightModel.x, sub_smul, sub_eq_zero] at this
      exact this
    rw [mul_smul, hq, smul_comm p, hp, smul_smul, ← map_mul, map_mul (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A),
      mul_comm (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A p)]

set_option maxHeartbeats 800000 in
theorem main (hNE : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.NonEisML) (hP3 : CuspidalCohomologyHypothesesFlath) (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] (Uw S A) (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ)
    (cl : ThetaMeasures.Z.WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hcl : AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl)
    (x : AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hx : ∀ p, M.x p • x = 0) : ∃ c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c ∧ cl c = x ∧
      ∀ t, ∃ b, AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) b ∧ AutomorphicCohomology.HasCompactSupportModLattice M.u.Γ b ∧
        AutomorphicCohomology.heckeActionForm (M.a'.op t) c - ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t • c = AutomorphicCohomology.dExt M.u.w b := by
  have hI0 := hNE hP3 Q Uw S A M
  obtain ⟨⟨⟨-, -, hParD, -, -, -, -, -, -⟩, -, hCusp, -, -, -⟩, -⟩ := hP3
  have hIn := AutomorphicCohomology.deRhamInputs_holds
  obtain ⟨hEP, hFl, hCalc, -, -, -, -, -, -, -⟩ := id hIn
  have hDeRh := AutomorphicCohomology.deRhamIsomorphism_holds
  have hCoh := AutomorphicCohomology.cohIso_holds
  have hZ := AutomorphicCohomology.zSplit_holds
  have hTw := AutomorphicCohomology.twChar_holds
  obtain ⟨oL, cL, kL, -⟩ := ArtinGalois.ArchimedeanStandardDatum.cohN_holds hCoh hZ hTw Q.K M.n M.l M.u M.L M.S0 M.hLev
  obtain ⟨C, F, hCu⟩ := hCusp AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 Q.K M.n M.u.d M.u.lie
  obtain ⟨W, hWa, hWe⟩ := ArtinGaloisProofs.TotallyComplexHighestWeight.first M.l
  have hWW : M.Wl = W := MonoidHom.ext fun γ => by rw [M.hWl, hWe]
  rw [← hWW] at hWa
  let θ := ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A
  let s : AdelicSymplecticBasics.Pl Q.K → ℕ → M.T := fun v j =>
    if h : v ∉ M.S0 ∧ 1 ≤ j ∧ j ≤ M.n + 1 then MvPolynomial.X (⟨v, h.1⟩, ⟨j - 1, by omega⟩) else 0
  have hs : ∀ v ∉ M.S0, ∀ j ∈ Finset.Icc 1 (M.n + 1), ArtinGalois.RCt.IsSphericalHeckeOperatorGL M.a v j (s v j) := by
    intro v hv j hj
    obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
    have e := M.sph (⟨v, hv⟩, ⟨j - 1, by omega⟩)
    dsimp only at e
    rw [show j - 1 + 1 = j by omega] at e
    simp only [s, dif_pos (show v ∉ M.S0 ∧ 1 ≤ j ∧ j ≤ M.n + 1 from ⟨hv, j1, j2⟩)]
    exact e
  have hsys : (fun v j => θ (s v j)) = AutomorphicCohomology.heckeEigensystemOfHom θ := by
    funext v j
    unfold AutomorphicCohomology.heckeEigensystemOfHom
    by_cases h : v ∉ M.S0 ∧ 1 ≤ j ∧ j ≤ M.n + 1
    · rw [dif_pos h]
      simp only [s, dif_pos h]
    · rw [dif_neg h]
      simp only [s, dif_neg h, map_zero]
  have hI : ¬ ArtinGalois.RCt.IsIsobaricSystem (M.n + 1) 2 M.S0 fun v j => θ (s v j) := by
    rw [hsys]; exact hI0
  have hPd : ∀ σ : Finset (Fin M.n), σ.Nonempty → ∀ j,
      ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology M.u.w (AutomorphicCohomology.parabolicRationalPoints (LocallySymmetricDeRham.latticeImage M.u.d.g) (F.par σ)) M.a' j) := fun σ hσ j => by
    obtain ⟨j₀, hj₀⟩ := hσ
    exact ArtinGaloisProofs.t5_top.dies_cohomology_parabolicSubgroup hFl hCalc hDeRh hCoh hZ hTw ArtinGalois.ArchimedeanStandardDatum.cohN_holds M.u M.Wl hWa M.hWl M.hLev M.a M.a' M.ha' θ s hs hI _
      ((hParD Q.K (M.n + 1) (by omega)).2 _ ⟨j₀.val + 1, Finset.mem_image.2 ⟨j₀, hj₀, rfl⟩, by omega, by omega⟩)
      (ArtinGaloisProofs.t5_top.mem_par M.u hCu σ ⟨j₀, hj₀⟩) j
  obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := core_eig M.u.w hIn hDeRh AutomorphicCohomology.mayerVietorisGermVanishing_holds AutomorphicCohomology.flowHomotopyLimit_holds M.u.groupStructure₃ M.u.lie.star M.u.d.g
    (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (AutomorphicCohomology.KfN Q.K M.n) M.n C F M.T M.a' θ i kL oL cL hPd cl hcl x (eig_of M hx)
  exact ⟨c, ⟨h1, h2, h3, h4⟩, h5, h6⟩

end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactEigenRepresentative
