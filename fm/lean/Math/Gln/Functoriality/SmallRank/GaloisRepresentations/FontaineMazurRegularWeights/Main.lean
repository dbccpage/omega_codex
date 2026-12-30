import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.InertiaEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CongruentCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.GeometricClass
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ProjectivelyRationalMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CongruentCaseStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.RationalStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.FermatFibreDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ChoiceOfFieldsCongruent
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.AuxiliaryPrimesCongruent
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.TracesInFiniteField
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.BrauerDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.AdequateResidualImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.ChoiceOfFieldsNoncongruent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.GeneralResidualField
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.ChoiceOfFieldsCongruent
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
section

namespace DworkFamily.Q

open DworkFamily.F AutomorphicTensorProduct.TensorProductFromCohomology in
theorem fontaineMazurConsecutive_caseTwo_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.Q.FontaineMazurCongruentCase :=
  have h := LocalLanglandsCorrespondence.Top.coh
  have O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of h
  have dT : DescTC := descTC (AutomorphyLifting.tower_descent s)
  have dC : GaloisAutomorphicDescent := galoisAutomorphicDescent_holds dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : BiquadraticCMDescent := biquadraticCMDescent_of_inputs O.op4.op1.dn (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWc := automorphy_prime_switch_of_lifting (AutomorphyLifting.automorphy_lifting_odd_rank s) (AutomorphyLifting.automorphy_lifting_split s) (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialDataCongruent := step0c2 DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_congruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaineMazur_congruent_reduction DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_structure_congruent geometric_detClass_trivial (residualRealisationCongruent_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT
    dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn rational_rep_detClass_trivial (familyDetClassTrivial_of_fermatDetIsNthPower (fermat_det_isNthPower TotallyRealModularity.chebotarevDegreeOne_holds)) s0

theorem fontaineMazurConsecutive_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.FontaineMazurPrimeRank₂ :=
  fontaineMazur_of_two_cases (fontaineMazur_incongruent_case s) (fontaineMazurConsecutive_caseTwo_of_spec s) fina

end DworkFamily.Q

end
section

noncomputable section

theorem DworkFamily.St.fontaineMazurConsecutive_statement_of (fmc : DworkFamily.FontaineMazurPrimeRank₂) : DworkFamily.St.FontaineMazurConsecutiveWeights := DworkFamily.WeakInductionSupercuspidal.fontaineMazur_primeRank_statement_of fmc

theorem DworkFamily.St.fontaineMazurConsecutive_statement_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.St.FontaineMazurConsecutiveWeights := DworkFamily.St.fontaineMazurConsecutive_statement_of (DworkFamily.Q.fontaineMazurConsecutive_of_spec s)

end
end
section

namespace DworkFamily.X
open DworkFamily.F DworkFamily.Q

open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem fontaineMazurRegularFirstCase_of_hypothesis (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.X.FontaineMazurRegularFirstCase :=
  have h := LocalLanglandsCorrespondence.Top.coh
  have O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of h
  have dT : AutomorphyTowerDescentRegular := automorphyTowerDescentRegular_of_DeT0_of_Up (AutomorphyLifting.tower_descent s) lifting_auxiliary_third_holds
  have dC : DescCW := descCW dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphyBiquadraticDescentRegular := automorphyBiquadraticDescentRegular_of_weakBaseChange O.op4.op1.dn (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWw := primeSwitchRegular_of_lifting (AutomorphyLifting.X.lifting_monodromy s) (AutomorphyLifting.automorphy_lifting_split s) (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialReductionRegularCaseOne := initialReductionRegularCaseOne_of_inputs DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_incongruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaineMazurCaseOneAssembly_holds DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_of_big_monodromy_Fq (residualMatchAnyImage_of_hilbert_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT
    dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn s0

end DworkFamily.X

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.Q DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.F.QuadraticStepLemmas DworkFamily.X.AdequateImageAssembly

theorem fontaineMazurCaseTwoAssembly_holds : FontaineMazurCaseTwoAssembly := by
  intro hFAM hB2 hGB hGC hRES hSW hDesc hDescT hDescF hQuadraticStepRamification hTW hFQ hPS hFS hS0
  intro n np n2
  obtain ⟨Cb, hCb⟩ := hB2 n np n2
  obtain ⟨Cp, hCp⟩ := hSW n
  refine ⟨max (max (max Cb n) 2) Cp, ?_⟩
  intro p _ F _ _ ι r μ a hC' a0 deg4 pa tr rep pol unr reg pcr big
  have hC : max (max Cb n) 2 < p := lt_of_le_of_lt (le_max_left _ _) hC'
  have cpp : Cp < p := lt_of_le_of_lt (le_max_right _ _) hC'
  have cbp : Cb < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hC
  have npl : n < p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hC
  have p2 : 2 < p := lt_of_le_of_lt (le_max_right _ _) hC
  let J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j := fun l _ j => (hFAM l j).choose
  have Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j) :=
    fun l _ j N u hp hl => ((hFAM l j).choose_spec N n u hp hl).some
  obtain ⟨φ₀⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨B₀, hQ⟩ := hS0 n p F ι r μ a J Fm Cb (fun e => (hCp e).choose) φ₀ np n2 p2.ne' npl.ne' npl cbp a0 pa tr
    rep pol unr reg pcr big deg4
  have odd : Odd n := np.odd_of_ne_two n2
  have key : ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen r) ∧ IsAutomorphicOfWeight p n Q.k ι r μ π := by
    intro Q hs
    obtain ⟨L, _, e, e3, f, u, l, _, ιl, hpar, hp, hl, c, X, ψp, ψl, D₀, Y, tw, -, hCl, hpl, f0, fo, ep, e3p, je, ord, nde,
      m1, m2, m3, cmL, rh, sw, degc, bigc, -⟩ := hQ Q hs
    have fL : Fd L := rh.fd
    obtain ⟨Xp, Xl, f', f'0, f'd, pe, a1, a2, a3, a4⟩ := hCb (e * e3) u e p f l _ _ _ _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp)
      (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) hpar ep (dvd_mul_right e e3) ord je nde f0 rh.pf rh.l1 cbp hpl m1 m2
    have pN : p ^ f' ≡ 1 [MOD e * e3] :=
      hFQ (e * e3) n u p f' (jOf ι φ₀) _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp) Xp hpar hp nde f'0 m3 a1
    have ff : f' = f := by
      refine Nat.dvd_antisymm f'd ?_
      rw [fo]
      refine orderOf_dvd_of_pow_eq_one ?_
      have := (ZMod.natCast_eq_natCast_iff _ _ (e * e3)).2 pN
      simpa using this
    subst ff
    have geo := hGC (e * e3) n u p f' (jOf ι φ₀) _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp) Xp hpar hp nde npl f'0 pN a1
    have auxiliary_condition := hGB (e * e3) n u p f' l _ _ _ _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) hpar f'0
      ⟨Xp, Xl, a1, a2, a3, a4, geo⟩
    have psq := hPS (e * e3) n p a f' L _ np rh.a0 rh.af rh.rank_dvd_div rh.rho
    have fsq := hFS (e * e3) n u p f' l _ _ _ _ (Fm p (jOf ι φ₀) (e * e3) u hpar hp) (Fm l (jOf ιl φ₀) (e * e3) u hpar hl) L
      hpar hp nde f'0 pN npl auxiliary_condition fL.1.fd rh.k0 cmL rh.om
    obtain ⟨Lp, τ, η, η', ro, dj⟩ := hRES (e * e3) n u p f' l _ _ _ _ _ _ L c _ Y rh.par rh.pN rh.lN rh.l1 rh.p2 rh.np
      ⟨f', dvd_rfl, f'0, auxiliary_condition, FiniteFieldRationalityAscent.rho_up rh.rho rh.af, psq, fsq⟩ rh.fd rh.k0 rh.om rh.const_mem_plusField rh.c0 rh.atl rh.fY rh.gY rh.lY
    obtain ⟨L1, st, rs, gal1, tr1, sup1, hT, dj1⟩ := hQuadraticStepRamification L Lp Y
      (D₀ ∪ {P | P.IsMaximal ∧ ((p : Zb) ∈ P ∨ (l : Zb) ∈ P)}) fL ro.tr ro.gal
      (by
        rintro P (h | h)
        · exact sw.dv0.max P h
        · exact h.1)
      (by
        obtain ⟨B1, hB1⟩ := sw.dv0.fin
        refine ⟨B1 ∪ {p, l}, ?_⟩
        rintro P (h | ⟨-, h | h⟩) o
        · exact hB1 P h fun q hq => o q (by simp [hq])
        · exact o p (by simp) Fact.out h
        · exact o l (by simp) Fact.out h)
      rh.fY rh.gY rh.lY dj
    have fL1 : Fd L1 := st.2.1
    have le : L ≤ L1 := st.2.2.2.1
    have : NumberField L1 := { to_charZero := inferInstance, to_finiteDimensional := fL1.1.fd }
    have sD : ∀ P ∈ D₀, loc L P ≤ Gal L1 := fun P h => hT P (Or.inl h)
    have sP : ∀ P : Ideal Zb, P.IsMaximal → ((p : Zb) ∈ P ∨ (l : Zb) ∈ P) → loc L P ≤ Gal L1 :=
      fun P hm h => hT P (Or.inr ⟨hm, h⟩)
    have ro1 := Z.resUp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ro st fL (fun P h => h.elim)
      (fun P hm h => sP P hm (Or.inr h)) tr1 gal1 sup1
    have sw1 := primeSwitchDataRegular_extend_field sw st sD sP
    have lK : L1 ≤ (Lp ⊔ kp L1) ⊔ L1 := le_sup_right
    have bk : Big ((Lp ⊔ kp L1) ⊔ L1) (red (cj X r)) ∧
        Big ((Lp ⊔ kp L1) ⊔ L1) (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).R c 0) fun g => (ψl g)⁻¹)) := by
      rw [sup1]
      exact bigc _ (le.trans le_sup_right) dj1
    have dk : n * n < (Gal (cyc p)).relIndex (Gal ((Lp ⊔ kp L1) ⊔ L1 : Fld)) := by
      rw [sup1]
      exact degc _ (le.trans le_sup_right) dj1
    have repW : IsRep (Gal L1) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).R c 0) fun g => (ψl g)⁻¹) :=
      isRep_tw_inv ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).rep L1 c 0 inferInstance sw1.k0 (inf_le_left (a := L1) sw1.const_mem_plusField) (zero_mem _)
        sw1.c0 fun h => sw1.c0 (by rw [← h, zero_pow (mul_ne_zero ep.ne_zero e3p.ne_zero)])) sw1.ψrl
    have bo : BigOut p l ((Lp ⊔ kp L1) ⊔ L1) (cj X r)
        (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) (e * e3) u hpar hl).R c 0) fun g => (ψl g)⁻¹) η η' :=
      ⟨hTW p n _ _ η (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) sw1.rep)) ro1.cdP.hom ro1.cdP.sm bk.1,
        hTW l n _ _ η' (hom_red (BrauerDescentCMFields.isRep_mono (inf_le_left.trans (Gal_anti lK)) repW)) ro1.cdL.hom ro1.cdL.sm bk.2⟩
    obtain ⟨_, π', ao⟩ := (hCp (e * e3)).choose_spec u p l _ _ ι ιl _ _ _ _ L1 c (cj X r) ψp ψl _ τ η η' D₀ e μ
      cpp sw1 ro1 bo dk
    have irrK : Irr (Gal ((Lp ⊔ kp L1) ⊔ L1)) (gen (cj X r)) := irreducible_of_residually_irreducible p n _ _ ao.att.1 bk.1
    have irrL : Irr (Gal L1) (gen (cj X r)) := BrauerDescentCMFields.irr_mono (Gal_anti lK) irrK
    obtain ⟨π1, a1'⟩ := hDesc p n L1 _ ι _ μ π' odd np.one_lt fL1 ro1.tr ro1.gal rs sw1.rep sw1.pol irrK sw1.unrAe ao
    have twr1 : FieldTower₃ Q.k L1 := Relation.ReflTransGen.tail tw ⟨2, st⟩
    have leK : Q.k ≤ L1 := BrauerDescentCMFields.le_of_tower₁₃ twr1
    have fk : Fd Q.k := chainField_start_of_tower twr1 fL1
    have lF : Gal Q.k ≤ Gal F := Gal_anti Q.le
    have unrk : AutomorphyLifting.UnrAe Q.k (cj X r) := by
      obtain ⟨B, hB⟩ := unr
      exact ⟨B, fun P hP o => unramified_repConj X (BrauerDescentCMFields.unram_mono Q.le (hB P hP o))⟩
    obtain ⟨π2, a2', -⟩ := hDescT p n Q.k L1 ι _ μ π1 odd np.one_lt fk twr1
      (isRep_repConj X (BrauerDescentCMFields.isRep_mono lF rep)) (polarised_repConj X (pol_up Q.le fk pol)) irrL unrk a1'
    exact ⟨π2, irreducible_gen_of_repConj X (BrauerDescentCMFields.irr_mono (Gal_anti leK) irrL), automorphic_of_automorphic_conj_regular X a2'⟩
  obtain ⟨π, h⟩ := hDescF p n F ι r μ B₀ odd np.one_lt rep pol key
  exact ⟨π, h.conjSelfDual₂, h.ra, h.inf, h.att⟩

end DworkFamily.X

end
end
section

namespace DworkFamily.X
open DworkFamily.F DworkFamily.Q

open AutomorphicTensorProduct.TensorProductFromCohomology in
theorem fontaineMazurRegularCaseTwo_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.X.FontaineMazurRegularCaseTwo :=
  have h := LocalLanglandsCorrespondence.Top.coh
  have O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op h
  have Z' : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  have I : AutomorphicTensorProduct.In := tensorProduct_hypotheses_of h
  have X : PolarisedDeformation.ChainHypotheses := AutomorphicTensorProduct.TensorProductFromCohomology.lifting_hypotheses_bundle_of h
  have dT : AutomorphyTowerDescentRegular := automorphyTowerDescentRegular_of_DeT0_of_Up (AutomorphyLifting.tower_descent s) lifting_auxiliary_third_holds
  have dC : DescCW := descCW dT (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas Z')) I (SolubleTowers.mtA I SolubleTowers.art) SolubleTowers.art O.aiW
    (fun K _ h => PolarisedDeformation.fd_cm K h) BaseChangeAndInduction.Main.poleX lifting_auxiliary_first_holds global_property_holds SP_gammaComparisonOverExtensions rankinSelberg_functional_equation_holds
    (fun _ _ _ π => RankinSelbergTheory.WhittakerModels.same_self π) godement_jacquet_holds rankinSelberg_auxiliary_hypothesis
  have dF : AutomorphyBiquadraticDescentRegular := automorphyBiquadraticDescentRegular_of_weakBaseChange O.op4.op1.dn (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds O.bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds
    AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
  have sw : SWw := primeSwitchRegular_of_lifting (AutomorphyLifting.X.lifting_monodromy s) (AutomorphyLifting.automorphy_lifting_split s) (AutomorphyLifting.galoisRepresentationExistsOddRank_holds s) DworkFamily.T.cliff (DworkFamily.T.crystallineLiftWeightsConstant_of_fontaineLaffaille X.R.flirr) X.S.sp X.S.desc
    X.attachedProperties_of_chain PolarisedDeformation.K.ch X.S.lo PolarisedDeformation.K.sim PadicHodge.laws' (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p)
  have s0 : InitialReductionRegularCaseTwo := initialReductionRegularCaseTwo_of_inputs DworkFamily.Z.existsSplitPrime_holds omNegS cycTwrS
    (psiExS DworkFamily.Z.stk DworkFamily.Z.chW (WeilDeligneTheory.cmCharacterExistence_of_cft ClassFieldsTheory.classFieldTheory_of_reciprocity)) DworkFamily.Z.polM TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.T.grothendieckQuasiUnipotence_holds PolarisedDeformation.flMain
    bigl bigWe_of normMemPowersSquarefree_holds (modulus_choice_congruent (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
  fontaineMazurCaseTwoAssembly_holds DworkFamily.G.fam (bigMonodromyGoursatFormFq_of_cases bigMonodromy_auxStatement_holds DworkFamily.M.caseI (DworkFamily.M.case2 DworkFamily.M.sc) DworkFamily.M.goursatSimpleFactor_holds) goursat_structure_congruent geometric_detClass_trivial (residualRealisationCongruent_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC
    dT dF (quadraticStepKeepsDisjoint_of_quad AutomorphicTensorProduct.quad' PolarisedDeformation.flMain) big_image_twist_stable fqn rational_rep_detClass_trivial (familyDetClassTrivial_of_fermatDetIsNthPower (fermat_det_isNthPower TotallyRealModularity.chebotarevDegreeOne_holds)) s0

end DworkFamily.X

theorem DworkFamily.fontaineMazurRegular_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.FontaineMazurRegularWeights₂ :=
  DworkFamily.X.fontaineMazurRegularOfCases_holds (DworkFamily.X.fontaineMazurRegularFirstCase_of_hypothesis s) (DworkFamily.X.fontaineMazurRegularCaseTwo_of_spec s) DworkFamily.Q.fina

end
section

theorem DworkFamily.St.fontaineMazurRegular_statement_of_spec (s : UnitaryTraceFormula.TwistedSpectralExpansion) : DworkFamily.St.FontaineMazurRegularWeights := DworkFamily.St.fontaineMazurRegularWeights_of (DworkFamily.fontaineMazurRegular_of_spec s)

end
section

namespace DworkFamily
theorem spec_of_twisted_trace_formula : UnitaryTraceFormula.TwistedSpectralExpansion := UnitaryTraceFormula.spec_of TwistedTraceFormula.spec
theorem fontaineMazur_consecutiveWeights_holds : FontaineMazurPrimeRank₂ := Q.fontaineMazurConsecutive_of_spec spec_of_twisted_trace_formula
theorem fontaineMazur_regularWeights_holds : FontaineMazurRegularWeights₂ := fontaineMazurRegular_of_spec spec_of_twisted_trace_formula
theorem St.fontaineMazur_regularWeights_statement_holds : St.FontaineMazurRegularWeights := St.fontaineMazurRegular_statement_of_spec spec_of_twisted_trace_formula
theorem St.fontaineMazur_consecutiveWeights_statement_holds : St.FontaineMazurConsecutiveWeights := St.fontaineMazurConsecutive_statement_of_spec spec_of_twisted_trace_formula
theorem fontaineMazur_compatible_system₂ : X.FontaineMazurSystemOddPrimeRank := X.fontaineMazurCompatibleSystem_of_spec spec_of_twisted_trace_formula
end DworkFamily

end
