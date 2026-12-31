import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.Statements
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.CuspFormPurity
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.StratumStepCount
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology tN principalLevel₂ TS heckeEigensystemOfHom IsSph parabolicRationalPoints Flags)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ A0 LatticeDatumChoices₃ loI IsStandardCuspSystem₂)
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGaloisProofs.t5_a2i (nu_lev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

open ArtinAllFieldsLemmas.CuspFormPurity₂ in
set_option maxHeartbeats 800000 in
theorem ArtinAllFieldsProofs.P3_11.degCoreB_holds : ArtinAllFieldsProofs.P3_11.DegCoreB := by
  unfold ArtinAllFieldsProofs.P3_11.DegCoreB
  intro hCusp hCohN hWig hPsi hWtN hVec hKPB hKMB hCore hCharacterProjectionTrace hBalI E _ _ n _ _ l u L S T _ _ a a' θ s W k w hLS hc hs hB hWa hWe hPar hnd
  by_cases hlow : ArtinAllFieldsProofs.P3_11.IsPureOfWeight₃ l.a w ∧ k ≤ cohomologyBottomDegree E (n + 1) + lz E (n + 1)
  · exact ⟨hlow.1, by omega, fun h => by omega⟩
  have hIn := AutomorphicCohomology.deRhamInputs_holds
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id hIn
  have hDeRh := AutomorphicCohomology.deRhamIsomorphism_holds
  have hFin := AutomorphicCohomology.interiorCohomologyFinite_holds
  have hCoh := AutomorphicCohomology.cohIso_holds
  have hZ := AutomorphicCohomology.zSplit_holds
  have hTw := AutomorphicCohomology.twChar_holds
  have hPur := AutomorphicCohomology.purN_proof
  have hLoc := AutomorphicCohomology.temperedPrincipalSeriesCochains_holds
  have hEig := AutomorphicCohomology.eigToDat_holds
  have hDat := AutomorphicCohomology.dataComp_holds
  have cn := hCohN hCoh hZ hTw E n l u
  obtain ⟨oL, cL, kL, -⟩ := cn L S hLS
  obtain ⟨C, F, hCu⟩ := hCusp AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 E n u.d u.lie
  let W' : GLq E (n + 1) →* Matrix l.δ l.δ ℂ :=
    { toFun := fun γ => Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ),
      map_one' := by convert (ent_hom l W hWe).1,
      map_mul' := fun x y => by
        rw [(ent_hom l W hWe).2 x y]
        ext p q
        simp only [Matrix.mul_apply]
        exact Finset.sum_congr (Finset.ext fun z => iff_of_true (@Finset.mem_univ _ (_) z) (@Finset.mem_univ _ (_) z)) fun z _ => rfl }
  have hPd : ∀ σ : Finset (Fin n), σ.Nonempty → σ.card ≤ k + 1 →
      LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w (parabolicRationalPoints (latticeImage u.d.g) (F.par σ)) a' (k + 1 - σ.card)) := by
    intro σ hσ hcard
    by_contra hd
    obtain ⟨j₀, hj₀⟩ := hσ
    obtain ⟨hp, hk'⟩ := par_bound hFl hCalc hDeRh hCoh hZ hTw hCohN u W' (fun γ => rfl) hLS a a' hc θ s hs hB _
      (hPar _ ⟨j₀.val + 1, Finset.mem_image.2 ⟨j₀, hj₀, rfl⟩, by omega, by omega⟩)
      (ArtinGaloisProofs.t5_top.mem_par u hCu σ ⟨j₀, hj₀⟩) _ hd
    rw [properStepCount_image_eq_card] at hk'
    exact hlow ⟨hp, by omega⟩
  obtain ⟨c, cF, cD, cd, cC, cN, cE⟩ := hCore hIn hDeRh hKMB hKPB hFin _ _ _ _ _ _ (SymmetricSpaceGL₂ E n) u.w u.groupStructure₃ u.lie.star u.d.g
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
    refine hPsi hEig hDat hWig hEP hCalc hSmoo E n l u L S ψ (fun v k => θ (s v k) * (Cq v k)⁻¹) hLS pF pd pc pS pP pΦ p0
      (fun v hv k hk => ?_) w (balancedWeight_congr (S := S) (fun v hv k hk => ?_) hB)
    · obtain ⟨-, -, -, -, -, -, -, -, hid⟩ := c2 ψ pF
      have hr := ArtinGaloisProofs.t5_top.op_sub_smul_heckeElement_rel hc (nu_lev hLS _) (hs v hv k hk)
      have e1 := hid.1 _ hr
      rw [AutomorphicCohomology.HeckeLevelKilling.heckeActionForm_sub_left, AutomorphicCohomology.HeckeLevelKilling.heckeActionForm_smul_left₂, sub_eq_zero, (pE (s v k)).1] at e1
      have e2 : (nuH E (n + 1) (-l.ex / 2) (localToAdelicGL v (UnitaryTraceFormula.tk v (n + 1) k)) : ℂ) = Cq v k := by
        rw [ArtinGaloisProofs.t5_top.normCharacter_heckeElement _ _ (Finset.mem_Icc.1 hk).2, Complex.ofReal_cpow (by have := SymplecticTransfer.two_le_residueCard₃ v; linarith)]
        simp only [Cq]
        congr 1
        push_cast; ring
      rw [e2] at e1
      rw [mul_comm, mul_smul, e1, smul_smul, inv_mul_cancel₀ (Cq0 v k), one_smul]
    · simp only [Cq]
      rw [mul_assoc, inv_mul_cancel₀ (Cq0 v k), mul_one]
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
  have hE : ArtinGalois.RCt.LocEig a θ (Pi'.twAbs ((-l.ex / 2 : ℝ) : ℂ)) := ArtinGaloisProofs.t5_top.tw_eig hLS a a' hc θ Pi' fun w => by
    obtain ⟨z, z0, zK, zE⟩ := hloc w
    exact ⟨z, z0, zK, fun t r hr => zE t r hr⟩
  have hexp := exp_of (Nat.succ_pos n) (u.spectralCorrespondence₂.irr _ _ hcor).2 _ ⟨_, hW⟩
    (sat_of (Nat.succ_pos n) a θ s hLS hs hE) hB
  refine ⟨fun τ i => ?_, hR'.2, fun _ => ⟨_, hW, hE⟩⟩
  rw [pure_of hPur u hcor y'0 hZs τ i]
  push_cast at hexp ⊢
  linarith

end
