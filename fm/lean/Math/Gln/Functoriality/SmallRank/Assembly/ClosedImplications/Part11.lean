import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part07
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part08
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part09
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part10
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.cl (I : SpectralInputs) (hDn : Down) (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hC : CrD) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (ev : Even n) (pos : 0 < n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))), TowerStageData₂ ι n r T Q Pi → Gd k E₀ n p → SphIn Pi →
      2 * n + 8 ≤ 2 ^ (j + 1) * Module.finrank ℚ k → UnitarySimilitudeShimura.CrisBox n k Q r := by
  induction j with
  | zero =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := (FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.exists_real_quadratic_extension_splitAt hGA1) hL hQF hT S hG hS hQ hp
    have := last I hDn hL hC hT h hG.le S' G' s' rq (by rw [dg]; simpa using hd) hQ hp sa hσ hn ev pos
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
  | succ j ih =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := (FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.exists_real_quadratic_extension_splitAt hGA1) hL hQF hT S hG hS hQ hp
    have := ih k' Pi' S' G' s' (by
      rw [dg]
      rw [pow_succ] at hd
      linarith)
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
end
end ResidualFieldFrobenius
include hGA1 in
open ResidualFieldFrobenius in
theorem _root_.FurtherClosedImplications.Crystallinity₂.cRC : CrystallineCMReduction := by
  intro I hDn hQF _ hL hCS hC k _ _ p _ ι n Pi r ev pos rc wt rep irr fr w v hw hsph
  have hfin := (hCS k p ι (n + 1) Pi (fun _ => 1) (Nat.succ_pos n) rc).1
  have hb := hfin.and fr
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have S : TowerStageData₂ ι n r T v.P Pi := by
    refine ⟨rc, wt, rep, irr, fun w' v' ho => ?_, fun w' v' e => ?_⟩
    · have := not_not.1 (hT3 w' v' ho)
      exact ⟨this.1, this.2 v'⟩
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact hsph
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY rep
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (n + 3)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  obtain ⟨hle, Pi', S', sp⟩ := (FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.st_step hGA1) hL hT1 S q gX.1 hX
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) n p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine sp w' ?_
    by_contra hn
    obtain ⟨l, hl, hlw⟩ := S.cov hL _ hn
    let v' : UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
    have h8 := q.spl l (by simp [hl]) (hT1 l hl) v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  have sa : SplitAt v.P k k' := q.at' _ (q.spl p (by simp) Fact.out v.P v.max hpv)
  have hf : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have hd : 2 * n + 8 ≤ 2 ^ (2 * n + 8 + 1) * Module.finrank ℚ k' := by
    have h1 : 2 * n + 8 < 2 ^ (2 * n + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * n + 8) ≤ 2 ^ (2 * n + 8 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * n + 8 ≤ 2 ^ (2 * n + 8 + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq hle sa)).2
    ((FurtherClosedImplications.Crystallinity₂.WeightZeroBaseChange.cl hGA1) I hDn hL hQF hC hT1 v.max hpv ev pos (2 * n + 8) k' Pi' S' gd sph hd)
end Crystallinity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace Crystallinity
open UnitaryTraceFormula
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.Crystallinity₂.crD_of (h : SpectralInputs) : CrD := by
  obtain ⟨h0, hl, -, -, -, -, -, lr, -, -, -, gp, -, -, -, -, -, -, -, -, gl, -⟩ := id h
  exact cRD h (uP h (kEY h)) (conjugatePlaceReduction_holds h0 lr gl) (fS0 h0 hl lr gp cAR) (FurtherClosedImplications.Crystallinity₂.crystalline_of_supercuspidal_place hGA1 hCRe)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.Crystallinity₂.crC_of (h : SpectralInputs) : CrC :=
  (FurtherClosedImplications.Crystallinity₂.cRC hGA1) h (descentOfInputs_holds h (kEY h) (uP h (kEY h)) (seed h.1)) qF (FurtherClosedImplications.GaloisRepImplications.bCQ hGA1) pLC (FurtherClosedImplications.GaloisRepImplications.conjugateSelfDualPolarisation_holds hGA1) ((FurtherClosedImplications.Crystallinity₂.crD_of hGA1 hCRe) h)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.Crystallinity₂.cr0_of' (h : SpectralInputs) : AutomorphyLifting.CrystallineWeightZeroOddRank := crystalline_weightZero_of_cm ((FurtherClosedImplications.Crystallinity₂.crC_of hGA1 hCRe) h)
end Crystallinity
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.gal0 : GaloisRepresentationExistsOddRank := galoisRepresentationExistsOddRank_of_principalSeriesSplit ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galoisPrincipalSeriesSplit_holds₂ hGA1) s) (FurtherClosedImplications.LF.attachment_holds hGA1) AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.inp : LiftingTheoremHypotheses := ⟨unitaryFormsExistOddRank_of_ascent_descent ((FurtherClosedImplications.LF.gal0 hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s) UnitaryTraceFormula.seed' ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.up hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.down hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.upIrr hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galDall hGA1) s),
  (FurtherClosedImplications.LF.gal0 hGA1) s, (FurtherClosedImplications.Crystallinity₂.cr0_of' hGA1 hCRe) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s)⟩
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.tower_descent : TowerDescentOddRank := ((FurtherClosedImplications.LF.LiftingInputs₂.de hGA1) ((FurtherClosedImplications.LF.inp hGA1 hCRe) s))
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.lifting_statement_holds : AutomorphyLiftingOddPrimeRank := ((FurtherClosedImplications.LF.LiftingInputs₂.liftA hGA1) ((FurtherClosedImplications.LF.inp hGA1 hCRe) s))
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.automorphy_lifting_split : LiftB := ((FurtherClosedImplications.LF.LiftingInputs₂.liftB hGA1) ((FurtherClosedImplications.LF.inp hGA1 hCRe) s))
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.liftGS : LiftG := ((FurtherClosedImplications.LF.LiftingInputs₂.liftG hGA1) ((FurtherClosedImplications.LF.inp hGA1 hCRe) s))
end AutomorphyLifting
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : SpectralCrystallineHypotheses)
include s
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.crAll : CrystallineAllRanks := fun k _ _ p _ ι n P r hn => (Nat.even_or_odd n).elim
  (fun h => (FurtherClosedImplications.Crystallinity₂.crC_of hGA1 hCRe) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s.s) k p ι n P r h hn) fun h => s.c k p ι n P r h
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.cr : CrystallineWeightZeroEveryRank := crystallineWeightZeroEveryRank_of_crystallineAllRanks ((FurtherClosedImplications.LF.E.crAll hGA1 hCRe) s)
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.galS : GaloisRepresentationExistsEveryRank := galoisRepresentationExistsEveryRank_of_principalSeries ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galW hGA1) s.s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galoisPrincipalSeriesSplit_holds₂ hGA1) s.s) at'
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.ud : UnitaryFormsExistEveryRank :=
  unitaryFormsExistEveryRank_of_galoisDefiniteAllForms ((FurtherClosedImplications.LF.E.galS hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s.s) UnitaryTraceFormula.seed' ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.up hGA1) s.s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.down hGA1) s.s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.upIrr hGA1) s.s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galDall hGA1) s.s)
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.aut : T.AutOf0 := T.autOf0 ((FurtherClosedImplications.LF.E.galS hGA1) s) _root_.TameTaylorWilesSystems.finIdx (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac
  _root_.TameTaylorWilesSystems.T.psi _root_.TameTaylorWilesSystems.T.principalSeriesOfTraces_holds global_property_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.sys1 : SystemSmallAuxiliaryLevel := systemSmallAuxiliaryLevel_of_attachedProperties ((FurtherClosedImplications.LF.E.ud hGA1) s) ((FurtherClosedImplications.LF.E.aut hGA1) s) taylorWilesSystemExistsEveryRank_holds T.out0_holds ((FurtherClosedImplications.LF.E.cr hGA1 hCRe) s) _root_.TameTaylorWilesSystems.finIdx at' global_property_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.g4 : CuspFormLocalPropertyEveryRank := cuspFormLocalPropertyEveryRank_of_attachedProperties ((FurtherClosedImplications.LF.E.ud hGA1) s) ((FurtherClosedImplications.LF.E.aut hGA1) s) AutomorphyLifting.LR.interpolation_holds bf at' lifting_auxiliary_first_holds global_property_holds fieldConstructions_unconditional lifting_auxiliary_third_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.systemLargePrime_holds₄ : SystemLargePrime := systemLargePrime_of_formsFreeBaseChange ((FurtherClosedImplications.LF.E.ud hGA1) s) ((FurtherClosedImplications.LF.E.aut hGA1) s) taylorWilesSystemExistsEveryRank_holds ((FurtherClosedImplications.LF.E.cr hGA1 hCRe) s) ((FurtherClosedImplications.LF.E.g4 hGA1) s) _root_.TameTaylorWilesSystems.finIdx
  (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac _root_.TameTaylorWilesSystems.T.psi at' global_property_holds unitaryCuspSmallCentres_holds _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds
  _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.ParahoricCharacters.blkIw
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.w2 : JacobiSumWeightsMetabelianRigidity := residual_jacobiWeightsMetabelianRigidity_of_torsionFree ((FurtherClosedImplications.LF.E.ud hGA1) s) cgB T.out0_holds fieldConstructions_unconditional lifting_auxiliary_first_holds at' (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.psuIw unitaryCuspSmallCentres_holds global_property_holds)
  (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob unitaryCuspSmallCentres_holds global_property_holds) _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds global_property_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.congruenceWeightZero_holds₄ : CongruenceWeightZero := cong10_of ((FurtherClosedImplications.LF.E.ud hGA1) s) cgB T.out0_holds fieldConstructions_unconditional lifting_auxiliary_first_holds at' (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.psuIw unitaryCuspSmallCentres_holds global_property_holds)
  (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob unitaryCuspSmallCentres_holds global_property_holds) _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds global_property_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.first_lifting_theorem_of_spectral : MinimalLiftingEveryRank := minimalLiftingEveryRank_of_attachedProperties RankTwoModularityLifting.LI.patchMain ((FurtherClosedImplications.LF.E.sys1 hGA1 hCRe) s) (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) (AutomorphyLifting.T.smoothUnramifiedPoint_of_tameGalois _root_.TameTaylorWilesSystems.tameGal)
  PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimLe at' exponent_finite_place_holds
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.second_lifting_theorem_of_spectral : IharaAvoidanceParahoricEveryRank := iharaAvoidanceParahoricEveryRank_of_tameGal RankTwoModularityLifting.LI.patchMain ((FurtherClosedImplications.LF.E.systemLargePrime_holds₄ hGA1 hCRe) s) PolarisedDeformation.C.copIrr PolarisedDeformation.C.copFlat LR_T_Rw LR_T_fontaineLaffailleIrreducible _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim
  _root_.TameTaylorWilesSystems.chi _root_.TameTaylorWilesSystems.L.iA _root_.TameTaylorWilesSystems.tameGal PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.dimLe PerfectRingCohomology.dimEq
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.tower_descent : TowerDescentEveryRank := towerDescentEveryRank_of_wtOps lifting_first_hypotheses_hold ((FurtherClosedImplications.LF.E.galS hGA1) s) at' lifting_auxiliary_third_holds fieldConstructions_unconditional (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hGA1)))
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.LF.E.automorphy_lifting_split : LiftB := liftB_of_attachedPropertiesHalfExponent ((FurtherClosedImplications.LF.E.second_lifting_theorem_of_spectral hGA1 hCRe) s) ((FurtherClosedImplications.LF.E.congruenceWeightZero_holds₄ hGA1) s) ((FurtherClosedImplications.LF.E.tower_descent hGA1) s) ((FurtherClosedImplications.LF.E.galS hGA1) s) (FurtherClosedImplications.LF.potentiallyIwahoriLevel_holds₂ hGA1) bf tw DworkFamily.T.grothendieckQuasiUnipotence_holds DworkFamily.T.ju
  _root_.TameTaylorWilesSystems.tameGal at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
end AutomorphyLifting.E
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.hv hiding tI tw_stab hasFrobenius_of_weakBaseChange isobaricInner_tower_eq_relIndex_mul frobeniusEigenvalues_isobaric_sum dec frobeniusEigenvalues_isobaric_singleton hasFrobenius_of_isAttachedIntegerExponent frobeniusEigenvalues_eq_sum_of_eq_map attached_of_twist harrisField_normal_over_quadratic rel_c tr_W isUnitaryConjSelfDual_of_twist_conjHecke comm_cc regularAlgebraic_of_infChar_int_nodup
open HalfExponentBaseChange (sq tF sq_ne sq_add sq_two sq_pow isAttachedHalfExponent_iff)
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n : ℕ} {L M : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : Fin c → ℤ} {Φ : Set (Ideal Zb)}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {B : Cusp L (Fin (n * c))} {ρ : Rep n (Ol l)}
include hGA1 in
theorem _root_.FurtherClosedImplications.LF.E.IsobaricFrobeniusEigenvalues.conj_selfDual_of_mem_baseChange (S : da.Sp) (hnc : 0 < n * c) (cB : IsUnitaryConjSelfDual B) (h : L ≤ M)
    {C : Isob M} (uC : AutomorphicTensorProduct.Unit C) (bC : WBC h {cf B hnc} C) (hC : ∀ τ, isobaricInfinitesimalCharacter C τ = apM (n * c) 1) [IsCMField M] {π : AutomorphicTensorProduct.CF M}
    (hπ : π ∈ C) : π.f.cj (IsCMField.complexConj M).toRingEquiv = π.f.dual := by
  obtain ⟨uB, _, eB⟩ := cB
  set cc := (IsCMField.complexConj M).toRingEquiv with hcc
  obtain ⟨c₀, hc₀⟩ := ke.conj_ex
  obtain ⟨-, -, d, -, cjb, -⟩ := (S.wops L M h _ 0 _ 0).2 bC
  have cb := cjb (IsCMField.complexConj L).toRingEquiv cc fun x => Subtype.ext
    ((AutomorphicRepresentationsGL.La.cc_eq hc₀ _).trans (AutomorphicRepresentationsGL.La.cc_eq hc₀ x).symm)
  have e0 : cjI (IsCMField.complexConj L).toRingEquiv {cf B hnc} = AutomorphicTensorProduct.dualI {cf B hnc} :=
    congrArg (fun x => ({cf x hnc} : Isob L)) eB
  rw [e0] at cb
  have e1 : cjI cc C = AutomorphicTensorProduct.dualI C := da.weakBaseChange_unique₃ S (da.unitary_isobaricConj _ uC) (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual uC) cb d
  have cl : ∀ π ∈ C, dF (cjF cc π) ∈ C := fun π m => by
    have : cjF cc π ∈ AutomorphicTensorProduct.dualI C := e1 ▸ Multiset.mem_map_of_mem _ m
    obtain ⟨π₁, m₁, e⟩ := Multiset.mem_map.1 this
    have e' : dF π₁ = cjF cc π := e
    rw [← e', cuspFormDual_dual]; exact m₁
  obtain ⟨φ₀⟩ : Nonempty (M →+* ℂ) := inferInstance
  let i : AutomorphicRepresentationsGL.CP M := ⟨InfinitePlace.mk φ₀, IsTotallyComplex.isComplex _⟩
  have ap : ∀ x ∈ π.f.inf (AutomorphicRepresentationsGL.coE i), ∃ k : ℕ, x = k - (((n * c : ℕ) : ℂ) - 1) / 2 := fun x hx =>
    mem_ap (Multiset.mem_of_le (hC _ ▸ le_inf hπ _) hx)
  have t := (ClosedImplications.AutomorphicImplications.Top.pInf hGA1) M (.inr inferInstance) ⟨π.1, π.2, uC π hπ⟩ ⟨AutomorphicRepresentationsGL.coE i, fun a ha b hb => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨k, rfl⟩ := ap x hx
    obtain ⟨k', rfl⟩ := ap y hy
    exact ⟨k - k', by simp⟩⟩
  have tc := UnitaryTraceFormula.TwistInfinitesimalCharacter.infinitesimalCharacter_conjugate_eq_neg π.f t.2.2 i fun x hx => by
    obtain ⟨k, rfl⟩ := ap x hx
    simp
  have fx : dF (cjF cc π) = π := by
    refine eq_of_inf (τ := AutomorphicRepresentationsGL.coE i) (hC _ ▸ OddAbelianUninduction.ap_nodup _) hπ (cl π hπ) ?_
    refine (UnitaryTraceFormula.TwistInfinitesimalCharacter.infinitesimalCharacter_conjugateDual π _).trans ?_
    rw [tc, Multiset.map_map]
    simp
  have t' : (π.f.cj cc).dual = π.f := eq_form_of_cuspForm_mk_eq (π := π) (x := (π.f.cj cc).dual) fx
  have e2 := congrArg Cusp.dual t'
  rwa [Cusp.dual_dual] at e2
end AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
end
end
