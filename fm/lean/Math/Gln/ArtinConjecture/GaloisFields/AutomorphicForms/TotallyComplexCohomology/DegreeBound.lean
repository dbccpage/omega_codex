import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterMembership
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev localComponentGL)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology tN principalLevel₂ TS heckeEigensystemOfHom IsSph parabolicRationalPoints Flags)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated dies_of_linearEquiv₂ dies_ker_prod dies_fst_of_prod dies_snd_of_prod)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_single twist_coeff twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist (twist_map twist_dbl map_finsum_inj ideal_mono op_comp pull_ideal)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ ιN δN A0 LatticeDatumChoices₃ loI IsStandardCuspSystem₂)
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGaloisProofs.t5_a2i (nu_loc nu_lev nu_prod groupIso_apply_inverse inverse_apply_groupIso eN_injective₂ eN_surjective₂ map_op tw_iso)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.t5_top
attribute [local instance] loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
set_option maxHeartbeats 800000 in
theorem deg_core (hCusp : ArtinGalois.ArchimedeanStandardDatum.CuspidalityStatementTotallyComplex) (hCohN : ArtinGalois.ArchimedeanStandardDatum.CohomologyStatementTotallyComplex) (hWig : ArtinGalois.ArchimedeanStandardDatum.WignerLemmaHarmonicForms) (hPsi : ArtinGalois.ArchimedeanStandardDatum.NoncuspidalHarmonicEigenformStatement)
    (hWtN : ArtinGalois.ArchimedeanStandardDatum.WtN) (hVec : ArtinGalois.ArchimedeanStandardDatum.VectorStatementTotallyComplex) (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)}
    (hLS : ArtinGalois.RCt.IsLevelOutsideGL L S) {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (a' : (pulledBackGeneralLinearLevel L).Act T)
    (hc : OperatorCoefficientsRelated (-l.ex / 2) a a') (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T)
    (hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 (n + 1), ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j))
    (hI : ¬ ArtinGalois.RCt.IsIsobaricSystem (n + 1) 2 S fun v j => θ (s v j))
    (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ) (hWa : ArtinGalois.RCt.IsAlgebraicRepresentationGL W)
    (hWe : ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ))
    (hPar : ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < n + 1) → ArtinGalois.RCt.ParabolicCohomologyVanishing₂ E (n + 1) 2 σ) (k : ℕ)
    (hnd : ¬ LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w u.Γ a' k)) : (cohomologyBottomDegree E (n + 1) ≤ k ∧ k ≤ cohomologyBottomDegree E (n + 1) + lz E (n + 1) + 1) ∧
      ∃ Pi : Cusp E (Fin (n + 1)), Pi.Wt l.a ∧ ArtinGalois.RCt.LocEig a θ Pi := by
  have hIn := AutomorphicCohomology.deRhamInputs_holds
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id hIn
  have hDeRh := AutomorphicCohomology.deRhamIsomorphism_holds
  have hKM := AutomorphicCohomology.mayerVietorisGermVanishing_holds
  have hKP := AutomorphicCohomology.flowHomotopyLimit_holds
  have hFin := AutomorphicCohomology.interiorCohomologyFinite_holds
  have hCharacterProjectionTrace := AutomorphicCohomology.harmonicProjection_holds
  have hCoh := AutomorphicCohomology.cohIso_holds
  have hZ := AutomorphicCohomology.zSplit_holds
  have hTw := AutomorphicCohomology.twChar_holds
  have hCore := AutomorphicCohomology.coreN_holds
  have hPur := AutomorphicCohomology.purN_proof
  have hLoc := AutomorphicCohomology.temperedPrincipalSeriesCochains_holds
  have hEig := AutomorphicCohomology.eigToDat_holds
  have hDat := AutomorphicCohomology.dataComp_holds
  have cn := hCohN hCoh hZ hTw E n l u
  obtain ⟨oL, cL, kL, -⟩ := cn L S hLS
  obtain ⟨C, F, hCu⟩ := hCusp AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 E n u.d u.lie
  have hPd : ∀ σ : Finset (Fin n), σ.Nonempty → ∀ j, LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w (parabolicRationalPoints (latticeImage u.d.g) (F.par σ)) a' j) :=
    fun σ hσ j => by
    obtain ⟨j₀, hj₀⟩ := hσ
    exact dies_cohomology_parabolicSubgroup hFl hCalc hDeRh hCoh hZ hTw hCohN u W hWa hWe hLS a a' hc θ s hs hI _
      (hPar _ ⟨j₀.val + 1, Finset.mem_image.2 ⟨j₀, hj₀, rfl⟩, by omega, by omega⟩) (mem_par u hCu σ ⟨j₀, hj₀⟩) j
  obtain ⟨c, cF, cD, cd, cC, cN, cE⟩ := hCore hIn hDeRh hKM hKP hFin _ _ _ _ _ _ (SymmetricSpaceGL₂ E n) u.w u.groupStructure₃ u.lie.star u.d.g
    (pulledBackGeneralLinearLevel L) (KfN E n) n C F T a' θ k kL oL cL hPd hnd
  obtain ⟨h, hH, -, -, -, -, hIso, hHk, -⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ _ (SymmetricSpaceGL₂ E n) u.w u.groupStructure₃ u.d.g u.M u.i u.symmetricSpaceStructure u.harm
  obtain ⟨y, ψ, yI, yD, pF, pD, pd, pc, pS, pP, pE, pΦ, pI⟩ := hCharacterProjectionTrace hIn _ _ _ _ _ _ (SymmetricSpaceGL₂ E n) u.w u.groupStructure₃ u.d.g u.M u.i u.symmetricSpaceStructure
    u.harm h hH (pulledBackGeneralLinearLevel L) oL cL T (fun x => a'.op x) (fun x => θ x) k c (fun x => a'.mem x) cF cD cd cC cE
  obtain ⟨-, c2, -, -, -⟩ := hCalc _ _ _ _ _ _ (SymmetricSpaceGL₂ E n) u.w u.groupStructure₃ u.Γ (pulledBackGeneralLinearLevel L)
  have hψ : ψ = 0 := by
    by_contra p0
    have q0 : ∀ v : Pl E, (SymplecticTransfer.qv v : ℂ) ≠ 0 := fun v => by
      have := SymplecticTransfer.two_le_residueCard₃ v
      exact Complex.ofReal_ne_zero.2 (by linarith)
    let Cq : Pl E → ℕ → ℂ := fun v k => (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2)
    have Cq0 : ∀ v k, Cq v k ≠ 0 := fun v k => by
      simp only [Cq, ne_eq, Complex.cpow_eq_zero_iff, not_and]
      exact fun h => absurd h (q0 v)
    have e := hPsi hEig hDat hWig hEP hCalc hSmoo E n l u L S ψ (fun v k => θ (s v k) * (Cq v k)⁻¹) hLS pF pd pc pS pP pΦ p0
      (fun v hv k hk => by
      obtain ⟨-, -, -, -, -, -, -, -, hid⟩ := c2 ψ pF
      have hr := op_sub_smul_heckeElement_rel hc (nu_lev hLS _) (hs v hv k hk)
      have e1 := hid.1 _ hr
      rw [AutomorphicCohomology.HeckeLevelKilling.heckeActionForm_sub_left, AutomorphicCohomology.HeckeLevelKilling.heckeActionForm_smul_left₂, sub_eq_zero, (pE (s v k)).1] at e1
      have e2 : (nuH E (n + 1) (-l.ex / 2) (localToAdelicGL v (UnitaryTraceFormula.tk v (n + 1) k)) : ℂ) = Cq v k := by
        rw [normCharacter_heckeElement _ _ (Finset.mem_Icc.1 hk).2, Complex.ofReal_cpow (by have := SymplecticTransfer.two_le_residueCard₃ v; linarith)]
        simp only [Cq]
        congr 1
        push_cast; ring
      rw [e2] at e1
      rw [mul_comm, mul_smul, e1, smul_smul, inv_mul_cancel₀ (Cq0 v k), one_smul])
    exact hI (iso_congr (fun v hv k hk => by
      simp only [Cq]
      rw [mul_assoc, inv_mul_cancel₀ (Cq0 v k), mul_one]) e)
  subst hψ
  have hy : y ≠ 0 := by
    rintro rfl
    refine cN (hDual hFl hCalc _ _ _ _ _ _ (SymmetricSpaceGL₂ E n) u.w u.groupStructure₃ u.lie.star u.d.g (pulledBackGeneralLinearLevel L) oL cL c k cF cD cd
      fun c' f1 _ f2 f3 => ?_)
    rw [← pI c' f1 f2 f3, map_zero]
    simp [AutomorphicCohomology.formInnerProduct]
  obtain ⟨Zs, Pi', y', hcor, y'0, hZs, hsub, hloc⟩ := (hVec E n l u L S hLS).1 T (fun x => a'.op x) (fun x => θ x) y hy yI
    (fun x => (pE x).2)
  obtain ⟨hW, hR⟩ := hWtN hPur hLoc E n l u Zs Pi' y' hcor y'0 hZs
  obtain ⟨p, hp⟩ : ∃ p, u.i y' p ≠ 0 := by
    by_contra h
    push Not at h
    exact y'0 (u.harm.inj (by rw [map_zero]; exact funext h))
  have hk : p.1.card = k := by
    by_contra hne
    exact hsub p hp (AutomorphicCohomology.HeckeLevelKilling.repr_zero (hH.rep y p) fun x => yD x p hne)
  have hz : (-(l.ex : ℂ) / 2) = ((-l.ex / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hz] at hW
  have hR' := hR p hp
  rw [hk] at hR'
  refine ⟨hR', Pi'.twAbs ((-l.ex / 2 : ℝ) : ℂ), hW, tw_eig hLS a a' hc θ Pi' fun w => ?_⟩
  obtain ⟨z, z0, zK, zE⟩ := hloc w
  exact ⟨z, z0, zK, fun t r hr => zE t r hr⟩
end ArtinGaloisProofs.t5_top
