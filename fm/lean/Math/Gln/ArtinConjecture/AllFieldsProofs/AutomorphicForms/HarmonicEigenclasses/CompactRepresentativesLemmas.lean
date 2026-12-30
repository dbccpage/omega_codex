import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.CompactEigenRepresentatives
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterMembership
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.UnitaryWeightModel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.GeneralisedEigenspaceInverse
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactRepresentatives
open ArtinGaloisProofs.GeneralisedEigenspaceInverse
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

theorem main (hP : CuspidalCohomologyHypothesesFlath) (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K]
    {Uw : ∀ w : RamanujanSelberg.Pl Q.K, Subgroup (GL (Fin Q.N) (w.adicCompletion Q.K))}
    {S : Set (RamanujanSelberg.Pl Q.K)} {A : RamanujanSelberg.Pl Q.K → Multiset ℂ} (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ)
    (cl : ThetaMeasures.Z.WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hcl : AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl)
    (hI : ¬ ArtinGalois.RCt.IsIsobaricSystem (M.n + 1) 2 M.S0 (AutomorphicCohomology.heckeEigensystemOfHom (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A))) :
    ∀ x ∈ ThetaMeasures.Z.X2L M i, ∃ c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c ∧ cl c = x := by
  obtain ⟨⟨⟨-, -, hPD, -, -, hCohN, -, -, -⟩, -, hCusp, -, -, -⟩, -⟩ := hP
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := AutomorphicCohomology.deRhamInputs_holds
  have hDeRh := AutomorphicCohomology.deRhamIsomorphism_holds
  have hKM := AutomorphicCohomology.mayerVietorisGermVanishing_holds
  have hKP := AutomorphicCohomology.flowHomotopyLimit_holds
  have cn := hCohN AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds Q.K M.n M.l M.u
  obtain ⟨oL, cL, kL, -⟩ := cn M.L M.S0 M.hLev
  obtain ⟨C, F, hCu⟩ := hCusp AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 Q.K M.n M.u.d M.u.lie
  obtain ⟨W, hWa, hWe⟩ := ArtinGaloisProofs.TotallyComplexHighestWeight.first M.l
  have hs := ArtinGaloisProofs.ParameterInduction.sOf_sph (E := Q.K) (N := M.n + 1) M.a M.sph
  have hI' : ¬ ArtinGalois.RCt.IsIsobaricSystem (M.n + 1) 2 M.S0
      (fun v j => ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A (ArtinGaloisProofs.ParameterInduction.sOf Q.K (M.n + 1) M.S0 v j)) := by
    rw [ArtinGaloisProofs.ParameterInduction.sOf_sys]; exact hI
  have hPar := (hPD Q.K (M.n + 1) (Nat.succ_pos _)).2
  have hPd : ∀ σ : Finset (Fin M.n), σ.Nonempty → ∀ j, ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A))
      (AutomorphicCohomology.latticeCoefficientCohomology M.u.w (AutomorphicCohomology.parabolicRationalPoints (LocallySymmetricDeRham.latticeImage M.u.d.g) (F.par σ)) M.a' j) := fun σ hσ j => by
    obtain ⟨j₀, hj₀⟩ := hσ
    exact ArtinGaloisProofs.t5_top.dies_cohomology_parabolicSubgroup hFl hCalc hDeRh AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds hCohN M.u W hWa hWe
      M.hLev M.a M.a' M.ha' _ _ hs hI' _
      (hPar _ ⟨j₀.val + 1, Finset.mem_image.2 ⟨j₀, hj₀, rfl⟩, by omega, by omega⟩)
      (ArtinGaloisProofs.t5_top.mem_par M.u hCu σ ⟨j₀, hj₀⟩) j
  obtain ⟨t₀, ht₀, hkA⟩ := AutomorphicCohomology.HeckeKillingCore.exists_hecke_annihilating_parabolics M.u.w hFl hCalc hDeRh M.u.groupStructure₃ M.u.lie.star M.u.d.g (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) F M.a'
    (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A) oL cL hPd
  have hKill := fun (σ : Finset (Fin M.n)) (hσ : σ.Nonempty) =>
    hKP hCalc hFlow hCut _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ Q.K M.n) M.u.w M.u.groupStructure₃ (LocallySymmetricDeRham.latticeImage M.u.d.g) (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L)
      (AutomorphicCohomology.KfN Q.K M.n) M.n C F σ (M.a'.op t₀) (M.a'.mem t₀) kL oL hσ (hkA σ hσ)
  obtain ⟨N, hN⟩ := hKM hCalc hCut _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ Q.K M.n) M.u.w M.u.groupStructure₃ (LocallySymmetricDeRham.latticeImage M.u.d.g) (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L)
    (AutomorphicCohomology.KfN Q.K M.n) M.n C M.T M.a' t₀ kL oL hKill
  have hτ : ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A (t₀ ^ N) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht₀
  generalize t₀ ^ N = τ at hN hτ
  have hop := M.a'.mem τ
  have red : ∀ c, AutomorphicCohomology.Form M.u.w (LocallySymmetricDeRham.latticeImage M.u.d.g) (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) c → AutomorphicCohomology.HasFormDegree i c → AutomorphicCohomology.dExt M.u.w c = 0 →
      ∃ β, AutomorphicCohomology.Form M.u.w (LocallySymmetricDeRham.latticeImage M.u.d.g) (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) β ∧ AutomorphicCohomology.HasFormDegree i β ∧ AutomorphicCohomology.dExt M.u.w β = 0 ∧
        AutomorphicCohomology.HasCompactSupportModLattice (LocallySymmetricDeRham.latticeImage M.u.d.g) β ∧
        AutomorphicCohomology.IsExactForm M.u.w (LocallySymmetricDeRham.latticeImage M.u.d.g) (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (AutomorphicCohomology.heckeActionForm (M.a'.op τ) c - β) := by
    intro c hc hd h0
    obtain ⟨η, hη, hdη, hk0, hcp⟩ := hN c i hc hd (by rw [h0]; exact AutomorphicCohomology.PrimitiveOfKilling.cpt_zero)
    have f := AutomorphicCohomology.PrimitiveOfKilling.form_heck_and_dExt_comm_and_cptS M.u.w hCalc M.u.groupStructure₃ hop hc
    have e := AutomorphicCohomology.PrimitiveOfKilling.f_d M.u.w hCalc M.u.groupStructure₃ hη
    have s := AutomorphicCohomology.PrimitiveOfKilling.f_sub M.u.w hCalc M.u.groupStructure₃ f.1 e.1
    have hdd : AutomorphicCohomology.HasFormDegree i (AutomorphicCohomology.dExt M.u.w η) := by
      rcases Nat.eq_zero_or_pos i with h | hp
      · subst h
        rw [hk0 rfl, (AutomorphicCohomology.PrimitiveOfKilling.f_zero M.u.w hCalc M.u.groupStructure₃ hc).2]
        exact fun x p _ => rfl
      · have := AutomorphicCohomology.PrimitiveOfKilling.degr_succ_dExt M.u.w hCalc M.u.groupStructure₃ hη hdη
        rwa [Nat.sub_add_cancel hp] at this
    refine ⟨_, s.1, fun x p hp => ?_, ?_, hcp, η, hη, ?_⟩
    · have h1 := AutomorphicCohomology.PrimitiveOfKilling.heck_phiModuleDegree (M.a'.op τ) hd x p hp
      have h2 := hdd x p hp
      simp [h1, h2]
    · rw [s.2, f.2.1, h0, AutomorphicCohomology.PrimitiveOfKilling.heckeActionForm_zero₂, e.2, sub_zero]
    · simp
  intro x hx
  have hy : ∀ p : {v // v ∉ M.S0} × Fin (M.n + 1), ∃ k : ℕ, (MvPolynomial.X p - MvPolynomial.C (ThetaMeasures.ZCoh.ev Q p.1.1 (p.2.val + 1) (A p.1.1))) ^ k • x = 0 := by
    intro p
    have h1 := (Submodule.mem_iInf _).1 hx p
    rw [Submodule.mem_iSup_of_directed] at h1
    · obtain ⟨k, hk⟩ := h1
      refine ⟨k, ?_⟩
      have h2 := (Submodule.mem_torsionBy_iff _ _).1 hk
      have ex : M.x p = MvPolynomial.X p - MvPolynomial.C (ThetaMeasures.ZCoh.ev Q p.1.1 (p.2.val + 1) (A p.1.1)) := by
        simp only [ThetaMeasures.Z.WeightModel.x, ThetaMeasures.Z.satakeHeckeCharacter, MvPolynomial.aeval_X]
      rw [← ex]
      exact h2
    · exact Monotone.directed_le fun a b h => Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow _ h)
  have hτ' : MvPolynomial.aeval (fun p : {v // v ∉ M.S0} × Fin (M.n + 1) => ThetaMeasures.ZCoh.ev Q p.1.1 (p.2.val + 1) (A p.1.1)) τ ≠ 0 := hτ
  obtain ⟨r, hr⟩ := inv_on (k := ℂ) (σ := {v // v ∉ M.S0} × Fin (M.n + 1)) (M := AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
    (fun p => ThetaMeasures.ZCoh.ev Q p.1.1 (p.2.val + 1) (A p.1.1)) x hy τ hτ'
  obtain ⟨c₀, hc₀, hd₀, h0₀, hz⟩ := hcl.surj (r • x)
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := red c₀ hc₀ hd₀ h0₀
  have f₀ := AutomorphicCohomology.PrimitiveOfKilling.form_heck_and_dExt_comm_and_cptS M.u.w hCalc M.u.groupStructure₃ hop hc₀
  refine ⟨β, ⟨b1, b2, b3, b4⟩, ?_⟩
  have e := AutomorphicCohomology.DiscreteLatticeParabolic.cl_eq M.u.w hCalc M.u.groupStructure₃ hcl f₀.1 (AutomorphicCohomology.PrimitiveOfKilling.heck_phiModuleDegree _ hd₀)
    (by rw [f₀.2.1, h0₀, AutomorphicCohomology.PrimitiveOfKilling.heckeActionForm_zero₂]) b1 b2 b3 b5
  rw [← e, hcl.hk c₀ τ hc₀ hd₀ h0₀, hz, hr]
end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactRepresentatives
