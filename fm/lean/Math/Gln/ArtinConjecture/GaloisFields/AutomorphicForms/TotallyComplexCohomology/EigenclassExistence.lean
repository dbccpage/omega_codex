import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.WeightReduction
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev Repr)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology Form HasFormDegree)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ ιN δN A0 LatticeDatumChoices₃ loI)
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGaloisProofs.t5_a2i
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
set_option maxHeartbeats 800000 in
theorem parabolicStepImplication_holds₄ : CohomologyStatementOfInputs := by
  intro hG E _ _ N wt V _ _ ρ L S T _ _ a hN hw hLS Pi y hW hy
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨hHWD, hGN, hCusp, hCohN, hWtN, hArch, hVec, hZS⟩ := hG
  have hIn := AutomorphicCohomology.deRhamInputs_holds
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id hIn
  have hDeRh := AutomorphicCohomology.deRhamIsomorphism_holds
  have hInjC := AutomorphicCohomology.harmonicCuspFormsInject_holds
  have hCoh := AutomorphicCohomology.cohIso_holds
  have hZ := AutomorphicCohomology.zSplit_holds
  have hTw := AutomorphicCohomology.twChar_holds
  have hPur := AutomorphicCohomology.purN_proof
  have hLoc := AutomorphicCohomology.temperedPrincipalSeriesCochains_holds
  obtain ⟨l, W, hU, hla, hWa, hWe, e, he⟩ := wt_red hHWD hw
  obtain ⟨groupStructure₂, lgf, hex⟩ := hGN E n
  obtain ⟨u⟩ := hex l hU
  obtain ⟨h, hH, -, -, -, hpure, hIso, hHk, -⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ _ (SymmetricSpaceGL₂ E n) u.w u.groupStructure₃ u.d.g u.M u.i u.symmetricSpaceStructure u.harm
  obtain ⟨oL, cL, kL, hL⟩ := hCohN hCoh hZ hTw E n l u L S hLS
  obtain ⟨a', hc, hcoh⟩ := hL T a
  have hΔ : ∀ x, x ∈ u.Γ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) ∅ := fun x => by simp [standardParabolic]
  obtain ⟨disc, e0', e1'⟩ := hcoh ∅ u.Γ W hWe hΔ
  obtain ⟨C, F, hCu⟩ := hCusp AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 E n u.d u.lie
  subst hla
  obtain ⟨Zs, y₀, hcor, y₀0, hZ₀⟩ := hArch hPur hLoc E n l u Pi hW
  have hz : ((l.ex : ℂ) / 2) = ((l.ex / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hz] at hcor
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = l.ex / 2 := ⟨_, rfl⟩
  rw [← hx] at hcor
  have hc' : OperatorCoefficientsRelated (-x) a a' := by
    have : -x = -l.ex / 2 := by rw [hx]; ring
    rw [this]; exact hc
  obtain ⟨y₁, q₁, y₁0, y₁Z, y₁q⟩ := AutomorphicCohomology.PureEigenvector.pure_vec u.i h hH.inj hH.rep (fun y k => by
    obtain ⟨y', e⟩ := hpure y k
    exact ⟨y', fun z p => by rw [e]; rfl⟩) Zs y₀0 hZ₀
  obtain ⟨y', q, ⟨y'0, y'Z, y'q⟩, hgood⟩ := AutomorphicCohomology.PureEigenvector.good_vec u.i u.harm.inj (fun p => p.1.card) Zs (cohomologyBottomDegree E (n + 1))
    (lz E (n + 1)) q_arith (fun y y0 yZ => (hWtN hPur hLoc E n l u Zs _ y hcor y0 yZ).2)
    (fun y k y0 yZ yq => hZS E n l u Zs _ y k hcor y0 yZ yq) y₁0 y₁Z y₁q
  choose eW eW1 eW2 using fun w => tw_iso Pi w x
  obtain ⟨Y, Y0, YZ, YI, Yq, YE⟩ := (hVec E n l u L S hLS).2 Zs _ y' (fun w => eW w (y w)) hcor y'0 y'Z
    (fun w => ⟨fun e0 => (hy w).1 (by simpa using e0), fun g hg => by
      rw [eW2, nu_lev hLS x _ hg, (hy w).2 g hg, map_smul]; simp⟩)
  have YD : HasFormDegree q (h Y) := fun z p hp => by
    have r := hH.rep Y p
    rw [Yq q y'q p hp] at r
    exact AutomorphicCohomology.HeckeLevelKilling.repr_ev r z
  have hF : Form u.w u.Γ (pulledBackGeneralLinearLevel L) (h Y) := (hIso (pulledBackGeneralLinearLevel L) Y).1 YI
  have hd := (hH.cl Y).1
  obtain ⟨cl, hcl⟩ := hDeRh hFl hCalc _ _ _ _ _ _ (SymmetricSpaceGL₂ E n) u.w u.groupStructure₃ u.lie.star u.Γ T (pulledBackGeneralLinearLevel L) a' disc oL cL q
  have hx0 : cl (h Y) ≠ 0 := fun e0 => Y0 ((hInjC hIn _ _ _ _ _ _ (SymmetricSpaceGL₂ E n) u.w u.groupStructure₃ u.d.g u.M u.i u.symmetricSpaceStructure u.harm h hH (pulledBackGeneralLinearLevel L)
    (KfN E n) n C hCu.dec oL kL Y YI).1 ((hcl.ker _ hF YD hd).1 e0))
  have hE : ∀ t w r (s : ℂ), a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal → (Pi.loc w).π.asAlgebraHom r (y w) = s • y w →
      t • cl (h Y) = algebraMap ℂ T s • cl (h Y) := fun t w r s hr hs =>
    AutomorphicCohomology.ClassEigenvalue.cl_eig cl (h Y) _ t s (hcl.hk _ t hF YD hd) (hcl.lin (h Y) (h Y) (s - 1) hF YD hd hF YD hd)
      (by rw [← hHk, eig_Y u hLS hc' y eW eW1 YE t w r s hr hs, map_smul])
  have tr : ∀ j, Nonempty (coefficientCohomology a (matRep (W.comp (standardParabolic E _ ∅).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ ∅).subtype) j ≃ₗ[T]
      coefficientCohomology a ρ (rationalToAdelicGL₅ E (n + 1)) j) := fun j => by
    obtain ⟨f⟩ := coh_top hCoh a W j
    obtain ⟨f'⟩ := AutomorphicCohomology.TranslationOperatorMap.coh_tr hCoh a ρ (matRep W) (rationalToAdelicGL₅ E (n + 1)) e he j
    exact ⟨f.trans f'.symm⟩
  obtain ⟨k, X, k1, k2, X0, XE⟩ := AutomorphicCohomology.PureEigenvector.fin_alg (fun j => latticeCoefficientCohomology u.w u.Γ a' j)
    (fun j => coefficientCohomology a (matRep (W.comp (standardParabolic E _ ∅).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ ∅).subtype) j)
    (fun j => coefficientCohomology a ρ (rationalToAdelicGL₅ E (n + 1)) j) (cohomologyBottomDegree E (n + 1)) (lz E (n + 1)) q
    (fun t s => ∃ w r, a.op t - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal ∧ (Pi.loc w).π.asAlgebraHom r (y w) = s • y w)
    (cl (h Y)) hx0 (fun t s hts => by
      obtain ⟨w, r, hr, hs⟩ := hts
      exact hE t w r s hr hs) tr e0' e1' hgood
  exact ⟨k, X, k1, k2, X0, fun t w r s hr hs => XE t s ⟨w, r, hr, hs⟩⟩
end ArtinGalois.ArchimedeanStandardDatum
