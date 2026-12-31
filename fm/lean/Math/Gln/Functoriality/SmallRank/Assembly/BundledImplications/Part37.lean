import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part02
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part36
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.F
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledPrimeSwitching.fontaineMazurOddNonDvd_pieces (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (top : FontaineMazurOddNonDvdAssembly) (ci : DworkMonodromyCaseOneSmallPrime)
    (bq : DworkMonodromyCaseOneSmallPrime → DworkBigImageSmallPrime) (specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound) (auxiliary_condition : DworkBigImageSmallPrime → SpecialLinearLargeFieldBound → DworkBigImageGoursatNonDvd) (brauerNesbittIrreducibleAnyChar_holds : BrauerNesbittIrreducibleAnyChar)
    (res : DworkFamily.F.HilbertIrreducibilityGaloisForm₂ → TotallyRealModularity.ChebotarevDegreeOne₂ → BrauerNesbittIrreducibleAnyChar → DworkCurveStepOddSmallPrime) (sw : PrimeSwitchSmallPrime) (s0 : InitialReductionSmallPrime) : FontaineMazurOddNonDvd :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  top (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (auxiliary_condition (bq ci) specialLinearLargeFieldBound_holds) (res (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds brauerNesbittIrreducibleAnyChar_holds) sw dC dT dF q tw s0
end DworkFamily.FontaineMazurCoprimeCase
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.FontaineMazurCoprimeCase
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledPrimeSwitching.fontaineMazurOddNonDvd_of_doublePoint (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) : FontaineMazurOddNonDvd :=
  (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledPrimeSwitching.fontaineMazurOddNonDvd_pieces hGA1 hCoh hCRe htwistedSpectral) hq hqu fontaineMazurOddNonDvd_reduction case_one_exclusion_nonDvd bigImageNonDvd_of_case_one_alt specialLinearLargeFieldBound_holds bigImageGoursatNonDvd_of_bigImage brauerNesbittIrreducibleAnyChar_holds dworkCurveStepOddSmallPrime_of_chebotarev (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledPrimeSwitching.primeSwitchIrreducible_smallPrime hGA1 hCoh hCRe htwistedSpectral) step0xS
end DworkFamily.FontaineMazurCoprimeCase
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_odd_rank : FontaineMazurOddRankAtLeastThree := (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_odd_of_doublePoint hGA1 hCoh hCRe htwistedSpectral) DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_all_rank_of_disc (disc : DiscHyp) : FontaineMazurRankAtLeastThree := (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_all_of_doublePoint_disc hGA1 hCoh hCRe htwistedSpectral) DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds disc
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurOddNonDvd_holds : FontaineMazurCoprimeCase.FontaineMazurOddNonDvd := (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledPrimeSwitching.fontaineMazurOddNonDvd_of_doublePoint hGA1 hCoh hCRe htwistedSpectral) DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds
end DworkFamily
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily
namespace St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_odd_rank : St.FontaineMazurOddRankAtLeastThree := St.fontaineMazur_odd_rank_of (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_odd_rank hGA1 hCoh hCRe htwistedSpectral)
end St
namespace St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_all_rank_explicit_of_disc (disc : DiscHyp) : St.FontaineMazurRankGeThreeResIrred := St.fontaineMazur_all_ranks_resIrred_of ((BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_all_rank_of_disc hGA1 hCoh hCRe htwistedSpectral) disc)
end St
end DworkFamily
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix
noncomputable section
namespace DworkFamily.FontaineMazurIrreducibleResidual
variable {p n : ℕ} [Fact p.Prime]
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurIrreducibleResidual.fontaineMazurRegular_residuallyIrreducible_holds : DworkFamily.St.FontaineMazurOddPrimeRankResIrred := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurRegular_bundled hGA1 hCoh hCRe htwistedSpectral) n hn hn2
  obtain ⟨C', hB⟩ := AutomorphyLifting.Q.big_of_irreducible n hn.pos
  refine ⟨max (max C C') 2, ?_⟩
  intro p _ F _ _ ι μ r hp hz H
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h1 : C < p := by
    have := le_max_left (max C C') 2
    have := le_max_left C C'
    omega
  have h2 : C' < p := by
    have := le_max_left (max C C') 2
    have := le_max_right C C'
    omega
  obtain ⟨π, c, -, hI, ha⟩ := hC p F ι r μ h1 hz hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (hB p F r h2 inferInstance hr (irr_trans H.irr))
  exact DworkFamily.BrauerSubgroupMaps.out hn hn2 c hI ha
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurIrreducibleResidual.fontaineMazurOddRank_residuallyIrreducible_holds : DworkFamily.St.FontaineMazurOddRankResIrred := by
  intro n hn od
  obtain ⟨C, hC⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazur_odd_rank hGA1 hCoh hCRe htwistedSpectral) n hn od
  obtain ⟨C', hB⟩ := AutomorphyLifting.Q.big_of_irreducible n (by omega)
  refine ⟨max (max C C') 2, ?_⟩
  intro p _ F _ _ ι μ r hp hz H
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h1 : C < p := by
    have := le_max_left (max C C') 2
    have := le_max_left C C'
    omega
  have h2 : C' < p := by
    have := le_max_left (max C C') 2
    have := le_max_right C C'
    omega
  obtain ⟨π, c, -, hI, ha⟩ := hC p F ι r μ h1 hz hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (hB p F r h2 inferInstance hr (irr_trans H.irr))
  exact DworkFamily.FontaineMazurStatementComparison.form_half (by omega) c hI ha
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurIrreducibleResidual.fontaineMazurConsecutive_residuallyIrreducible_holds : DworkFamily.St.FontaineMazurConsecutiveResIrred := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurConsecutive_bundled hGA1 hCoh hCRe htwistedSpectral) n hn hn2
  obtain ⟨C', hB⟩ := AutomorphyLifting.Q.big_of_irreducible n hn.pos
  refine ⟨max (max C C') 2, ?_⟩
  intro p _ F _ _ ι r hp H0 hin
  have H : DworkFamily.St.ResiduallyIrreducibleHypotheses F (PolarisedDeformation.eta p n) r := DworkFamily.WeakInductionSupercuspidal.mu_eq p n ▸ H0
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h1 : C < p := by
    have := le_max_left (max C C') 2
    have := le_max_left C C'
    omega
  have h2 : C' < p := by
    have := le_max_left (max C C') 2
    have := le_max_right C C'
    omega
  obtain ⟨π, hW, ha⟩ := hC p F ι r h1 hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr
    (fun P hP hlP => DworkFamily.SatakeParameterLemmas.fin_lift H.rep hX (by
      have := (hin P hP hlP).image (Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing p).subtype)
      rwa [Set.image_image] at this))
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (hB p F r h2 inferInstance hr (irr_trans H.irr))
  exact DworkFamily.WeakInductionSupercuspidal.out hn hn2 hW.1 (DworkFamily.WeakInductionSupercuspidal.inf_w0 ι hW.2) ha
end DworkFamily.FontaineMazurIrreducibleResidual
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_regular_of_residually_irreducible : DworkFamily.St.FontaineMazurOddPrimeRankResIrred := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurIrreducibleResidual.fontaineMazurRegular_residuallyIrreducible_holds hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_odd_rank_of_residually_irreducible : DworkFamily.St.FontaineMazurOddRankResIrred := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurIrreducibleResidual.fontaineMazurOddRank_residuallyIrreducible_holds hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_consecutive_of_residually_irreducible : DworkFamily.St.FontaineMazurConsecutiveResIrred := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurIrreducibleResidual.fontaineMazurConsecutive_residuallyIrreducible_holds hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.X.T
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.X.T.fontaineMazurTotallyRealCyclotomic_holds : DworkFamily.FontaineMazurTotallyRealCyclotomic :=
  DworkFamily.fontaineMazurTotallyRealCyclotomic_of_cm (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurRegular_bundled hGA1 hCoh hCRe htwistedSpectral) cmQuad ((BundledImplications.D.P1.dworkFamily_quadraticDescent hGA1.p1 htwistedSpectral) (BundledImplications.D.P1.dworkFamily_secondQuadraticDescent hGA1.p1) quadSign)
end DworkFamily.X.T
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open scoped Matrix
noncomputable section
namespace DworkFamily.FontaineMazurIrreducibleVariants
variable {p n : ℕ} [Fact p.Prime] {F : Fld}
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurIrreducibleVariants.sysMain : DworkFamily.St.FontaineMazurCompatibleSystem := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurRegular_bundled hGA1 hCoh hCRe htwistedSpectral) n hn hn2
  obtain ⟨C', hC'⟩ := AutomorphyLifting.Q.big_of_irreducible n hn.pos
  refine ⟨max C C', ?_⟩
  intro F _ _ φ₀ r H B p _ ιp μ rp hrep hcomp hp hz hrp hyp
  obtain ⟨hn', φ, hφ, hc, hi, B₀, hm⟩ :=
    autOfHyp (ι := ιp) hn hn2 (fun F _ _ => hC p F) (fun K R => hC' p K R) hp hz hyp
  refine ⟨hn', φ, hφ, hc, hi, fun l _ ι => ⟨B₀ ∪ B ∪ {l, p}, fun P v hP ho hv => ?_⟩⟩
  obtain ⟨o0, oB, ol, op⟩ := offParts (Fact.out : l.Prime) (Fact.out : p.Prime) ho
  obtain ⟨a, hs, hf⟩ := hm P v hP o0 hv
  refine ⟨a, hs, fun s fs => ?_⟩
  have e1 := (hcomp l ι P hP oB ol).2 s fs
  have e2 := (hcomp p ιp P hP oB op).2 s fs
  have e3 := hf s fs
  rw [hrp s⁻¹ (inv_mem fs.1)] at e3
  rw [e3, mapSymm] at e2
  rw [← symmMap ι (r l ι s⁻¹).val.charpoly, e1, ← e2]
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurIrreducibleVariants.trMain : DworkFamily.St.FontaineMazurTotallyRealResIrred := by
  intro n hn hn2
  obtain ⟨C, hC⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.X.T.fontaineMazurTotallyRealCyclotomic_holds hGA1 hCoh hCRe htwistedSpectral) n hn hn2
  obtain ⟨C', hC'⟩ := AutomorphyLifting.Q.big_of_irreducible n hn.pos
  refine ⟨max C C', ?_⟩
  intro p _ F _ _ ι μ r hp hz hrep polarization_condition hunr hpcr hreg hirr
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep hrep hX
  obtain ⟨Z, hZ⟩ := polarization_condition
  obtain ⟨π, k, hu, -, ha⟩ := hC p F ι r μ (lt_of_le_of_lt (le_max_left _ _) hp)
    ⟨inferInstance, inferInstance⟩ hz hr (fun g hg => traceMult hrep hg (hZ g hg)) hunr hreg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := hpcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (hC' p F r (lt_of_le_of_lt (le_max_right _ _) hp) inferInstance hr (irrOfRes hirr))
  obtain ⟨⟨m, hm, φ, hφ⟩, e, fs, -⟩ := RamanujanSelberg.up F ⟨⟨n, π⟩, hn.pos, hu⟩
  obtain rfl : m = n := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  obtain ⟨-, B, hB⟩ := ha
  refine ⟨φ, k, hφ, B, fun P v hP ho hv => ?_⟩
  obtain ⟨⟨_, s⟩, -, hf⟩ := hB P hP ho
  have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
  have e3 := heckeHalf π k hP hv
  subst e
  refine ⟨_, fs' _ s, fun g hg => ?_⟩
  have g1 := (hf g hg).trans e3
  have g2 := congrArg (Polynomial.map ι.symm.toRingHom) g1
  rw [symmMap] at g2
  exact g2
end DworkFamily.FontaineMazurIrreducibleVariants
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_system_of_residually_irreducible : DworkFamily.St.FontaineMazurCompatibleSystem := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurIrreducibleVariants.sysMain hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazur_totallyReal_of_residually_irreducible : DworkFamily.St.FontaineMazurTotallyRealResIrred := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurIrreducibleVariants.trMain hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix
noncomputable section
namespace DworkFamily.FontaineMazurNonDvdTransfer
end DworkFamily.FontaineMazurNonDvdTransfer
namespace DworkFamily.St
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.BundledFontaineMazurStatements.fontaineMazurOddNonDvd_explicit : DworkFamily.St.FontaineMazurOddSmallPrime := DworkFamily.St.fontaineMazurOddNonDvd_explicit_of (BundledImplications.D.BundledDworkFamilyAutomorphy.fontaineMazurOddNonDvd_holds hGA1 hCoh hCRe htwistedSpectral)
end DworkFamily.St
end
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.DworkTraceIdentitySmallPrimes
open DworkFamily.F DworkFamily.FontaineMazurCoprimeCase
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurOddAllPrimes.fontaineMazurOddAllPrimes_pieces (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (top : FontaineMazurOddStrongAssembly) (ci : DworkMonodromyCaseOneTrivialInertia)
    (bq : DworkMonodromyCaseOneTrivialInertia → DworkBigImageSmallPrimeStrong) (specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound) (auxiliary_condition : DworkBigImageSmallPrimeStrong → SpecialLinearLargeFieldBound → DworkBigImageGoursatSmallPrime) (brauerNesbittIrreducibleAnyChar_holds : BrauerNesbittIrreducibleAnyChar)
    (res : DworkFamily.F.HilbertIrreducibilityGaloisForm₂ → TotallyRealModularity.ChebotarevDegreeOne₂ → BrauerNesbittIrreducibleAnyChar → DworkCurveStepOddSmallPrime) (sw : PrimeSwitchSmallPrime) (s0 : InitialReductionSmallPrime) : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurAllRanksInputs.stageEIn hGA1 hCoh hCRe htwistedSpectral)
  top (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (auxiliary_condition (bq ci) specialLinearLargeFieldBound_holds) (res (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds brauerNesbittIrreducibleAnyChar_holds) sw dC dT dF q tw s0
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurOddAllPrimes.of_dworkMonodromyCaseOneTrivialInertia (ci : DworkMonodromyCaseOneTrivialInertia) : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime :=
  (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurOddAllPrimes.fontaineMazurOddAllPrimes_pieces hGA1 hCoh hCRe htwistedSpectral) DworkPicardLefschetz.Q.doublePointCohomologyOdd_holds DworkPicardLefschetz.Q.doublePointInertiaCharZeroOdd_holds fontaineMazurOddSmallPrime_reduction ci bigImageSmallPrime_of_case_one specialLinearLargeFieldBound_holds bigImageGoursatSmallPrime_of_bigImage brauerNesbittIrreducibleAnyChar_holds dworkCurveStepOddSmallPrime_of_chebotarev (BundledImplications.D.BundledDworkFamilyAutomorphy.BundledPrimeSwitching.primeSwitchIrreducible_smallPrime hGA1 hCoh hCRe htwistedSpectral) step0xS
end DworkFamily.DworkTraceIdentitySmallPrimes
end
section
variable (hGA1 : _root_.BundledImplications.D.H) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace DworkFamily.DworkTraceIdentitySmallPrimes
include hGA1 hCoh hCRe htwistedSpectral in
theorem _root_.BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurOddAllPrimes.fontaineMazurOddSmallPrime_holds : DworkFamily.FontaineMazurCoprimeCase.FontaineMazurOddSmallPrime := (BundledImplications.D.BundledDworkFamilyAutomorphy.FontaineMazurOddAllPrimes.of_dworkMonodromyCaseOneTrivialInertia hGA1 hCoh hCRe htwistedSpectral) case_one_exclusion_smallPrime
end DworkFamily.DworkTraceIdentitySmallPrimes
end
