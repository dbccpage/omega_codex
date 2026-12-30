import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.HeckeRingEigenvector
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.DegreeBound
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.InvariantExtension
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated)
open ArtinGaloisProofs.t5_a2i (nu_lev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HarmonicEigenclass
open ArtinGalois.HarmonicCochainModel ArtinGalois.CuspidalCohomologyInputs
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section ip
variable {G A' ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A']
  [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
  [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A' ι κ} {w : S.CoefficientSystem δ}
theorem integ (hCa : AutomorphicCohomology.Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} (ho : LocallySymmetricDeRham.OpenLev L)
    {c c' : AutomorphicCohomology.Frm G Gf ι δ} (hc : AutomorphicCohomology.Form w (LocallySymmetricDeRham.latticeImage g) L c) (hc' : AutomorphicCohomology.Form w (LocallySymmetricDeRham.latticeImage g) L c') (s : AutomorphicCohomology.HasCompactSupportModLattice (LocallySymmetricDeRham.latticeImage g) c') :
    Integrable (fun x => ∑ p, c (g.e x) p * (starRingEnd ℂ) (c' (g.e x) p)) (g.μ.restrict g.D) := by
  have fin : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  have k1 : Continuous c := (hCa G A' ι κ Gf δ S w hLG (LocallySymmetricDeRham.latticeImage g) L).2.2.1 ho c ⟨hc.1, fun y => (hc.2 y).cont⟩
  have k2 : Continuous c' := (hCa G A' ι κ Gf δ S w hLG (LocallySymmetricDeRham.latticeImage g) L).2.2.1 ho c' ⟨hc'.1, fun y => (hc'.2 y).cont⟩
  have hu : Continuous fun x : G × Gf => ∑ p, c x p * (starRingEnd ℂ) (c' x p) :=
    continuous_finsetSum _ fun p _ => ((continuous_apply p).comp k1).mul
      (Complex.continuous_conj.comp ((continuous_apply p).comp k2))
  obtain ⟨Q, hQ, hs⟩ := s
  obtain ⟨B, hB⟩ := LocallySymmetricDeRham.RightDerivativeIntegral.bdd_of hu (fun γ hγ x => by simp only [hc.1.inv γ hγ, hc'.1.inv γ hγ]) hQ
    (fun x hx => hs x fun h0 => hx (by simp [h0]))
  exact Integrable.of_bound (hu.comp g.e.continuous).aestronglyMeasurable B (.of_forall fun x => hB _)
theorem inner_sub_left_form (hCa : AutomorphicCohomology.Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {g : Glob G Gf} {L : ArithmeticGroupCohomology.Level ℂ Gf} (ho : LocallySymmetricDeRham.OpenLev L)
    {a b c' : AutomorphicCohomology.Frm G Gf ι δ} (ha : AutomorphicCohomology.Form w (LocallySymmetricDeRham.latticeImage g) L a) (hb : AutomorphicCohomology.Form w (LocallySymmetricDeRham.latticeImage g) L b)
    (hc' : AutomorphicCohomology.Form w (LocallySymmetricDeRham.latticeImage g) L c') (s : AutomorphicCohomology.HasCompactSupportModLattice (LocallySymmetricDeRham.latticeImage g) c') :
    AutomorphicCohomology.formInnerProduct g (a - b) c' = AutomorphicCohomology.formInnerProduct g a c' - AutomorphicCohomology.formInnerProduct g b c' := by
  simp only [AutomorphicCohomology.formInnerProduct]
  rw [← integral_sub (integ hCa hLG ho ha hc' s) (integ hCa hLG ho hb hc' s)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
end ip

set_option maxHeartbeats 800000 in
theorem step (hIn : CuspidalCohomologyHypothesesFlath) {Q : ThetaMeasures.NumberFieldWithRank} [IsTotallyComplex Q.K]
    {Uw : ∀ w : RamanujanSelberg.Pl Q.K, Subgroup (GL (Fin Q.N) (w.adicCompletion Q.K))}
    {S : Set (RamanujanSelberg.Pl Q.K)} {A : RamanujanSelberg.Pl Q.K → Multiset ℂ} (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ)
    (cl : ThetaMeasures.Z.WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hr : M.u.M.Y →ₗ[ℂ] ThetaMeasures.Z.WeightModelForms M)
    (hcl : AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl) (hhr : AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr)
    (hNI : ¬ ArtinGalois.RCt.IsIsobaricSystem (M.n + 1) 2 M.S0 (AutomorphicCohomology.heckeEigensystemOfHom (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A)))
    (c : ThetaMeasures.Z.WeightModelForms M) (hc : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c)
    (cE : ∀ t, ∃ b, AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) b ∧ AutomorphicCohomology.HasCompactSupportModLattice M.u.Γ b ∧
      AutomorphicCohomology.heckeActionForm (M.a'.op t) c - ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t • c = AutomorphicCohomology.dExt M.u.w b) :
    ∃ y, LocallySymmetricDeRham.IsIsotypicVector (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.u.M y ∧ (∀ p, p.1.card ≠ i → M.u.i y p = 0) ∧
      (∀ t, M.u.M.π.asAlgebraHom (M.a'.op t) y = ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t • y) ∧ cl (hr y) = cl c := by
  obtain ⟨⟨⟨-, -, -, -, -, hCohN, -, hWig, hPsi⟩, -, -, -, -, -⟩, -⟩ := hIn
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id AutomorphicCohomology.deRhamInputs_holds
  obtain ⟨oL, cL, kL, -⟩ := hCohN AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds Q.K M.n M.l M.u M.L M.S0 M.hLev
  obtain ⟨h, hH, -, -, -, -, hIso, hHk, -⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ Q.K M.n) M.u.w M.u.groupStructure₃
    M.u.d.g M.u.M M.u.i M.u.symmetricSpaceStructure M.u.harm
  have hrh : ∀ y, hr y = h y := fun y => funext fun x => funext fun p =>
    congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hhr.rep y p) (hH.rep y p)) x
  obtain ⟨cF, cD, cd, cC⟩ := hc
  obtain ⟨y, ψ, yI, yD, pF, pD, pd, pc, pS, pP, pE, pΦ, pI⟩ := AutomorphicCohomology.harmonicProjection_holds AutomorphicCohomology.deRhamInputs_holds _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ Q.K M.n)
    M.u.w M.u.groupStructure₃ M.u.d.g M.u.M M.u.i M.u.symmetricSpaceStructure M.u.harm h hH (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) oL cL M.T (fun t => M.a'.op t)
    (fun t => ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A t) i c (fun t => M.a'.mem t) cF cD cd cC cE
  obtain ⟨-, c2, -, -, -⟩ := hCalc _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ Q.K M.n) M.u.w M.u.groupStructure₃ M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L)
  have hc' : OperatorCoefficientsRelated (-M.l.ex / 2) M.a M.a' := M.ha'
  let s : Pl Q.K → ℕ → M.T := fun v j =>
    if h : v ∉ M.S0 ∧ 1 ≤ j ∧ j ≤ M.n + 1 then MvPolynomial.X (⟨v, h.1⟩, ⟨j - 1, by omega⟩) else 0
  have hs : ∀ v ∉ M.S0, ∀ j ∈ Finset.Icc 1 (M.n + 1), ArtinGalois.RCt.IsSphericalHeckeOperatorGL M.a v j (s v j) := fun v hv j hj => by
    obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
    have := M.sph (⟨v, hv⟩, ⟨j - 1, by omega⟩)
    simp only [Nat.sub_add_cancel j1] at this
    simp only [s, dif_pos (show v ∉ M.S0 ∧ 1 ≤ j ∧ j ≤ M.n + 1 from ⟨hv, j1, j2⟩)]
    exact this
  have hψ : ψ = 0 := by
    by_contra p0
    have q0 : ∀ v : Pl Q.K, (SymplecticTransfer.qv v : ℂ) ≠ 0 := fun v => by
      have := SymplecticTransfer.two_le_residueCard₃ v
      exact Complex.ofReal_ne_zero.2 (by linarith)
    let Cq : Pl Q.K → ℕ → ℂ := fun v k => (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * M.l.ex / 2)
    have Cq0 : ∀ v k, Cq v k ≠ 0 := fun v k => by
      simp only [Cq, ne_eq, Complex.cpow_eq_zero_iff, not_and]
      exact fun h => absurd h (q0 v)
    have e := hPsi AutomorphicCohomology.eigToDat_holds AutomorphicCohomology.dataComp_holds hWig hEP hCalc hSmoo Q.K M.n M.l M.u M.L M.S0 ψ
      (fun v k => ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A (s v k) * (Cq v k)⁻¹) M.hLev pF pd pc pS pP pΦ p0
      (fun v hv k hk => by
      obtain ⟨-, -, -, -, -, -, -, -, hid⟩ := c2 ψ pF
      have hr := ArtinGaloisProofs.t5_top.op_sub_smul_heckeElement_rel hc' (nu_lev M.hLev _) (hs v hv k hk)
      have e1 := hid.1 _ hr
      rw [AutomorphicCohomology.HeckeLevelKilling.heckeActionForm_sub_left, AutomorphicCohomology.HeckeLevelKilling.heckeActionForm_smul_left₂, sub_eq_zero, (pE (s v k)).1] at e1
      have e2 : (nuH Q.K (M.n + 1) (-M.l.ex / 2) (localToAdelicGL v (UnitaryTraceFormula.tk v (M.n + 1) k)) : ℂ) = Cq v k := by
        rw [ArtinGaloisProofs.t5_top.normCharacter_heckeElement _ _ (Finset.mem_Icc.1 hk).2, Complex.ofReal_cpow (by have := SymplecticTransfer.two_le_residueCard₃ v; linarith)]
        simp only [Cq]
        congr 1
        push_cast; ring
      rw [e2] at e1
      rw [mul_comm, mul_smul, e1, smul_smul, inv_mul_cancel₀ (Cq0 v k), one_smul])
    exact hNI (ArtinGaloisProofs.t5_top.iso_congr (fun v hv k hk => by
      obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
      simp only [Cq, s, AutomorphicCohomology.heckeEigensystemOfHom, dif_pos (show v ∉ M.S0 ∧ 1 ≤ k ∧ k ≤ M.n + 1 from ⟨hv, k1, k2⟩)]
      rw [mul_assoc, inv_mul_cancel₀ (Cq0 v k), mul_one]) e)
  subst hψ
  have hyF : AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (h y) := (hIso _ y).1 yI
  have hyd : AutomorphicCohomology.dExt M.u.w (h y) = 0 := (hH.cl y).1
  have l := (hCalc _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ Q.K M.n) M.u.w M.u.groupStructure₃ M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L)).1 (h y) c (-1) hyF cF
  have dD : AutomorphicCohomology.HasFormDegree i ((-1 : ℂ) • h y + c) := fun x p hp => by
    have h1 := yD x p hp
    have h2 := cD x p hp
    simp [h1, h2]
  have dd : AutomorphicCohomology.dExt M.u.w ((-1 : ℂ) • h y + c) = 0 := by rw [l.2.1, hyd, cd]; simp
  have eqf : (-1 : ℂ) • h y + c = c - h y := by rw [neg_one_smul, neg_add_eq_sub]
  have hex : AutomorphicCohomology.IsExactForm M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) ((-1 : ℂ) • h y + c) :=
    hDual hFl hCalc _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ Q.K M.n) M.u.w M.u.groupStructure₃ M.u.lie.star M.u.d.g (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) oL cL _ i l.1 dD dd
      fun c' f1 _ f2 f3 => by
      rw [eqf, inner_sub_left_form hCalc M.u.groupStructure₃ oL cF hyF f1 f2, ← pI c' f1 f2 f3, add_zero, sub_self]
  have e0 := (hcl.ker _ l.1 dD dd).2 hex
  rw [hcl.lin _ _ (-1) hyF yD hyd cF cD cd, map_neg, map_one, neg_one_smul, neg_add_eq_zero] at e0
  refine ⟨y, yI, fun p hp => AutomorphicCohomology.HeckeLevelKilling.repr_zero (hH.rep y p) fun x => yD x p hp, fun t => (pE t).2, ?_⟩
  rw [hrh y, e0]
end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.HarmonicEigenclass
