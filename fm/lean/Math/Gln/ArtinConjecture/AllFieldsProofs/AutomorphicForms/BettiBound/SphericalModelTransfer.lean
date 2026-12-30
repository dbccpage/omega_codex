import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.TwistedHeckeOperator
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.ClosedFormsClassMaps
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.WeightModel
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.Model
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.TotallyComplexField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.Hypotheses
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.GraysonHeights
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.DegreeFunction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel coefficientCohomology latticeCoefficientCohomology)
set_option linter.unusedSectionVars false
noncomputable section
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

namespace ArtinAllFieldsLemmas.BettiHarmonicTwistedHecke

theorem ev_ne (Q : ThetaMeasures.NumberFieldWithRank) (w : RamanujanSelberg.Pl Q.K) (j : ℕ) : (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (Q.N - j)) ≠ 0 := by
  refine pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ?_))
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

set_option maxHeartbeats 800000 in
theorem main (secondComplexityImplication : ThetaMeasures.Z.HarmonicClassComparison) : ThetaMeasures.BettiHarmonicHecke := by
  intro E _ _ n _ _ wt V _ _ ρ p m S T _ _ a θ Pi v x hB M k nn f hf hind
  have hLev : ArtinGalois.RCt.IsLevelOutsideGL (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m) S := ArtinAllFieldsLemmas.BettiWeightModel.principalCongruenceLevel_good n p m S hB.mp hB.pS
  have hts : ∀ q : {w : Pl E // w ∉ S} × Fin (n + 1), ∃ t, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a q.1.1 (q.2.val + 1) t := fun q =>
    hB.sph q.1.1 q.1.2 (q.2.val + 1) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 _, q.2.isLt⟩)
  choose ts hts using hts
  let φ : AutomorphicCohomology.TS S (n + 1) →ₐ[ℂ] T := MvPolynomial.aeval ts
  let Q : ThetaMeasures.NumberFieldWithRank := ⟨E, n + 1⟩
  have hA : ∀ w : RamanujanSelberg.Pl Q.K, ∃ A : Multiset ℂ, ∀ hw : w ∉ S, ∀ j : Fin (n + 1),
      ThetaMeasures.ZCoh.ev Q w (j.val + 1) A = θ (ts (⟨w, hw⟩, j)) := fun w => by
    by_cases hw : w ∈ S
    · exact ⟨0, fun h => absurd hw h⟩
    obtain ⟨A, hA⟩ := exists_esymm (n + 1) fun j =>
      θ (ts (⟨w, hw⟩, j)) / (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ ((j.val + 1) * (Q.N - (j.val + 1)))
    refine ⟨A, fun hw j => ?_⟩
    rw [ThetaMeasures.ZCoh.ev, hA j, mul_div_cancel₀]
    exact ev_ne Q w _
  choose Am hAm using hA
  have hth : ∀ t, ThetaMeasures.Z.satakeHeckeCharacter Q S (n + 1) Am t = θ (φ t) := by
    have e : ThetaMeasures.Z.satakeHeckeCharacter Q S (n + 1) Am = θ.comp φ := by
      refine MvPolynomial.algHom_ext fun q => ?_
      rw [ThetaMeasures.Z.satakeHeckeCharacter, MvPolynomial.aeval_X, AlgHom.comp_apply]
      simp only [φ, MvPolynomial.aeval_X]
      exact hAm q.1.1 q.1.2 q.2
    intro t; rw [e]; rfl
  let Uw : ∀ w : RamanujanSelberg.Pl Q.K, Subgroup (GL (Fin Q.N) (w.adicCompletion Q.K)) := fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (n + 1) (m w)
  let MZ : ThetaMeasures.Z.WeightModel Q Uw (S : Set (RamanujanSelberg.Pl Q.K)) Am :=
    { n := n, hN := rfl, S0 := S, hS0 := rfl, l := M.l, uni := M.u.uni, u := M.u
      L := ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m
      hL := by
        show ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodGL fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) = _
        congr 2
        funext w
        have e : ArtinGalois.HarmonicCochainModel.cG (rfl : n + 1 = n + 1) (w.adicCompletion E) = MonoidHom.id _ := by
          ext g i j
          simp [ArtinGalois.HarmonicCochainModel.cG]
        exact ((congrArg (Subgroup.map · (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (n + 1) (m w))) e).trans (Subgroup.map_id _)).symm
      hLev := hLev
      a := compAct a φ
      sph := fun q => by
        show a.op (φ (MvPolynomial.X q)) - _ ∈ _
        simp only [φ, MvPolynomial.aeval_X]
        exact hts q
      a' := compAct M.a' φ
      ha' := fun t g => M.ha' (φ t) g
      Wl := M.W, hWl := M.hW, Pi := Pi
      hPi := M.la.symm ▸ hB.piWt
      eig := fun w => by
        obtain ⟨y, y0, y1, y2⟩ := hB.eig w
        exact ⟨y, y0, y1, fun t z hz => by rw [hth]; exact y2 (φ t) z hz⟩
      Zs := M.Zs, cor := M.cor }
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id AutomorphicCohomology.deRhamInputs_holds
  obtain ⟨oL, cL, kL, -⟩ := ArtinGalois.ArchimedeanStandardDatum.cohN_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds E n M.l M.u
    (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m) S hLev
  obtain ⟨C, F, hCu⟩ := ArtinGalois.ArchimedeanStandardDatum.cuspN_holds AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 E n M.u.d M.u.lie
  obtain ⟨h, hH, -, -, -, -, hIso, hHk, -⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ E n) M.u.w M.u.groupStructure₃
    M.u.d.g M.u.M M.u.i M.u.symmetricSpaceStructure M.u.harm
  obtain ⟨cl, hcl, -⟩ := ArtinGaloisProofs.c2a.deRham_class_map_hecke_natural M.u.w M.u.groupStructure₃ M.u.lie.star M.a' (AutomorphicCohomology.DiscreteLatticeParabolic.lattice_discrete₂ M.u.d.g) oL cL k
  obtain ⟨clS, hclS, -⟩ := ArtinGaloisProofs.c2a.deRham_class_map_hecke_natural M.u.w M.u.groupStructure₃ M.u.lie.star MZ.a' (AutomorphicCohomology.DiscreteLatticeParabolic.lattice_discrete₂ M.u.d.g) oL cL k
  have hLG := M.u.groupStructure₃
  let G0 := Good M.u.w M.u.Γ (pulledBackGeneralLinearLevel (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m)) k
  have hd : ∀ y, AutomorphicCohomology.dExt M.u.w (h y) = 0 := fun y => (hH.cl y).1
  have hgY : ∀ y ∈ ThetaMeasures.Y3 M.u M.Zs (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m) k, G0 (h y) := fun y hy => by
    simp only [ThetaMeasures.Y3, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Submodule.mem_comap,
      Submodule.mem_pi] at hy
    refine ⟨(hIso _ y).1 fun u => ?_, fun z q hq => ?_, hd y⟩
    · have e := hy.2 u
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at e
      exact e
    · have e2 : M.u.i y q = 0 := hy.1.2 q hq
      have r : LocallySymmetricDeRham.Repr M.u.d.g (M.u.i y q) fun _ => 0 := ⟨0, by rw [e2, map_zero], fun _ => rfl⟩
      exact congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hH.rep y q) r) z
  have hinj : ∀ y, G0 (h y) → cl (h y) = 0 → y = 0 := fun y hy e =>
    (AutomorphicCohomology.harmonicCuspFormsInject_holds AutomorphicCohomology.deRhamInputs_holds _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ E n) M.u.w M.u.groupStructure₃ M.u.d.g M.u.M M.u.i M.u.symmetricSpaceStructure
      M.u.harm h hH (pulledBackGeneralLinearLevel (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m)) (AutomorphicCohomology.KfN E n) n C hCu.dec oL kL _ ((hIso _ y).2 hy.1)).1
      ((hcl.ker _ hy.1 hy.2.1 hy.2.2).1 e)
  have hpre : ∀ i, ∃ y ∈ ThetaMeasures.Y3 M.u M.Zs (ThetaMeasures.principalCongruenceLevel₄ E (n + 1) m) k, cl (h y) = f i := fun i => by
    obtain ⟨c, cF, cD, cd, hc⟩ := hcl.surj (f i)
    have gc : G0 c := ⟨cF, cD, cd⟩
    have hX : clS c ∈ ThetaMeasures.Z.X2L MZ k := by
      show clS c ∈ ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem MZ.x
      rw [ArtinGalois.HarmonicCochainModel.generalisedEigenspaceOfSystem, Submodule.mem_iInf]
      intro q
      obtain ⟨N, hN⟩ := hf i (ts q)
      apply Submodule.mem_iSup_of_mem N
      rw [Submodule.mem_torsionBy_iff]
      refine (cl_transfer hLG hcl hclS gc ((ts q - algebraMap ℂ T (θ (ts q))) ^ N) (MZ.x q ^ N) ?_).1 (hc.symm ▸ hN)
      show M.a'.op (φ _) = _
      congr 1
      rw [map_pow, ThetaMeasures.Z.WeightModel.x, map_sub, hth]
      simp only [φ, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    obtain ⟨y, hy, e⟩ := secondComplexityImplication ArtinGaloisProofs.p2fin.cuspidalCohomologyHypothesesFlath_holds Q Uw _ Am MZ k clS h hclS hH _ hX
    refine ⟨y, hy, ?_⟩
    have gy := hgY y hy
    have gd : G0 ((-1 : ℂ) • h y + c) := good_lin hLG _ gy gc
    have e1 : clS ((-1 : ℂ) • h y + c) = 0 := by
      rw [hclS.lin _ _ (-1) gy.1 gy.2.1 gy.2.2 cF cD cd, e, map_neg, map_one, neg_one_smul, neg_add_cancel]
    have e2 := (hcl.ker _ gd.1 gd.2.1 gd.2.2).2 ((hclS.ker _ gd.1 gd.2.1 gd.2.2).1 e1)
    rw [hcl.lin _ _ (-1) gy.1 gy.2.1 gy.2.2 cF cD cd, map_neg, map_one, neg_one_smul, neg_add_eq_zero, hc] at e2
    exact e2
  choose g hgY3 hgf using hpre
  have hg0 : G0 (h 0) := hgY 0 (zero_mem _)
  have hcl0 : cl (h 0) = 0 := (hcl.ker _ hg0.1 hg0.2.1 hg0.2.2).2 ⟨h 0, hg0.1, by rw [hd 0, map_zero]⟩
  let P : Submodule ℂ M.u.M.Y :=
    { carrier := {y | G0 (h y)}
      zero_mem' := hg0
      add_mem' := fun {y y'} hy hy' => by
        show G0 (h (y + y'))
        rw [map_add, ← one_smul ℂ (h y)]; exact good_lin hLG _ hy hy'
      smul_mem' := fun s y hy => by
        show G0 (h (s • y))
        rw [← add_zero (s • y), map_add, map_smul]; exact good_lin hLG _ hy hg0 }
  have hlin : ∀ (s : ℂ) y y', y ∈ P → y' ∈ P → cl (h (s • y + y')) = algebraMap ℂ T s • cl (h y) + cl (h y') :=
    fun s y y' hy hy' => by
      rw [map_add, map_smul]
      exact hcl.lin _ _ s hy.1 hy.2.1 hy.2.2 hy'.1 hy'.2.1 hy'.2.2
  have hop : ∀ t y, y ∈ P → M.u.M.π.asAlgebraHom (M.a'.op t) y ∈ P ∧
      cl (h (M.u.M.π.asAlgebraHom (M.a'.op t) y)) = t • cl (h y) := fun t y hy => by
    rw [show M.u.M.π.asAlgebraHom (M.a'.op t) y ∈ P ↔ G0 (h (M.u.M.π.asAlgebraHom (M.a'.op t) y)) from Iff.rfl, hHk]
    exact ⟨good_hecke_op hLG M.a' t hy, hcl.hk _ t hy.1 hy.2.1 hy.2.2⟩
  refine ⟨g, fun i => ?_, ?_⟩
  · refine Submodule.mem_inf.2 ⟨hgY3 i, ?_⟩
    simp only [Submodule.mem_iInf]
    intro w hw e he
    obtain ⟨t, ht⟩ := hB.existsOpSubMemIdeal w hw e he
    rw [← hB.torusOperator_value w hw e he t ht]
    have hT := twisted_heckeOperator_sub_mem_ideal n m a M.l.ex M.a' M.ha' hLev w e t ht
    obtain ⟨N, hN⟩ := hf i t
    have hstep : ∀ y, y ∈ P → M.u.M.π.asAlgebraHom (ThetaMeasures.tG m w e) y =
        ThetaMeasures.detNormTwistFactor M.l.ex w e • M.u.M.π.asAlgebraHom (M.a'.op t) y := fun y hy => by
      refine hH.inj ?_
      rw [← LinearMap.smul_apply, ← map_smul, Algebra.smul_def, hHk, hHk]
      exact (hecke_eq_of_sub_mem_ideal hLG hT hy.1).symm
    exact gen_eig P (fun y => cl (h y)) hlin _ _ t _ _ (hop t) hstep hinj (g i) (hgY _ (hgY3 i)) N (by
      show _ • cl (h (g i)) = 0
      rw [hgf]; exact hN)
  · exact indep P (fun y => cl (h y)) hlin g (fun i => hgY _ (hgY3 i)) f hgf hcl0 hind

end ArtinAllFieldsLemmas.BettiHarmonicTwistedHecke
