import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part09
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part12
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part13
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
namespace TwistedDualForm
variable {p : ℕ} [Fact p.Prime]
open ResidualFieldFrobenius
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledCrystallineAuxiliary.exists_real_quadratic_extension_splitAt₄ {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} (S : TowerStageData₂ ι n r T Q Pi) (hG : Gd k E₀ N p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      TowerStageData₂ ι n r T Q Pi' ∧ Gd k' E₀ N p ∧ SphIn Pi' ∧ Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := (BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.st_step hGA1) hL hT S q gX.1 hX
  have hsa : SplitAt Q k k' := q.at' _ (q.spl p (by simp) Fact.out Q hQ hp)
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, hsa, ?_⟩
  · exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledCrystallineAuxiliary.cl (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hC : CrB) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (od : Odd n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))), TowerStageData₂ ι n r T Q Pi → Gd k E₀ (n + 1) p → SphIn Pi →
      2 * (n + 1) + 8 ≤ 2 ^ (j + 1) * Module.finrank ℚ k → UnitarySimilitudeShimura.CrisBox n k Q r := by
  induction j with
  | zero =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := (BundledImplications.L.BundledCrystallinity.BundledCrystallineAuxiliary.exists_real_quadratic_extension_splitAt₄ hGA1) hL hQF hT S hG hS hQ hp
    have := last hL hC hT h hG.le S' G' s' rq (by rw [dg]; simpa using hd) hQ hp sa hσ hn od
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
  | succ j ih =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := (BundledImplications.L.BundledCrystallinity.BundledCrystallineAuxiliary.exists_real_quadratic_extension_splitAt₄ hGA1) hL hQF hT S hG hS hQ hp
    have := ih k' Pi' S' G' s' (by
      rw [dg]
      rw [pow_succ] at hd
      linarith)
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
end
end TwistedDualForm
include hGA1 in
open ResidualFieldFrobenius TwistedDualForm in
theorem _root_.BundledImplications.L.BundledCrystallinity.tOW : TOW := by
  intro hQF hL hCS hC k _ _ p _ ι n Pi r od rc wt rep irr fr w v hw hsph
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
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (n + 4)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  obtain ⟨hle, Pi', S', sp⟩ := (BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.st_step hGA1) hL hT1 S q gX.1 hX
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) (n + 1) p := by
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
  have hd : 2 * (n + 1) + 8 ≤ 2 ^ (2 * (n + 1) + 8 + 1) * Module.finrank ℚ k' := by
    have h1 : 2 * (n + 1) + 8 < 2 ^ (2 * (n + 1) + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * (n + 1) + 8) ≤ 2 ^ (2 * (n + 1) + 8 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (n + 1) + 8 ≤ 2 ^ (2 * (n + 1) + 8 + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq hle sa)).2
    ((BundledImplications.L.BundledCrystallinity.BundledCrystallineAuxiliary.cl hGA1) hL hQF hC hT1 v.max hpv od (2 * (n + 1) + 8) k' Pi' S' gd sph hd)
end Crystallinity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace Crystallinity
open UnitaryTraceFormula
namespace CrystallinityAssembly
variable (s : TwistedSpectralExpansion)
include s
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.ev1 : EvenRankOnePlaceProgression := eV1 ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.key hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.up hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.down hGA1) s) (BundledImplications.L.BundledGaloisRepImplications.locc' hGA1)
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crT : CrT := cRT ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.up hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.down hGA1) s) (BundledImplications.L.BundledGaloisRepImplications.locc' hGA1) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galC hGA1) s) galoisAlgebraicCharacter_holds eXC ((BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.ev1 hGA1) s) fsK placeOfEmbeddingExists_holds (BundledImplications.L.BundledCrystallinity.crystalline_of_supercuspidal_place hGA1 hCRe)
  crystallineLimitIrreducible_holds crystallineLimitWithCharacter_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crB : CrB := cRB ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) s) mU2 twBox ((BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crT hGA1 hCRe) s)
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crystallineEvenRankCM_holds₃ : CrystallineEvenRankCM := (BundledImplications.L.BundledCrystallinity.tOW hGA1) qF pLC (BundledImplications.L.BundledGaloisRepImplications.conjugateSelfDualPolarisation_holds₂ hGA1) ((BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crB hGA1 hCRe) s)
end CrystallinityAssembly
end Crystallinity
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
include hGA1 in
theorem _root_.BundledImplications.L.LF.E.upFS : T.UpF := T.upF global_property_holds exponent_finite_place_holds lifting_first_property_holds weakLiftFormalProperties_holds SP_unitaryIsobaricStrongMultiplicityOne BaseChangeAndInduction.Main.archimedeanBaseChange_holds ((BundledImplications.K.LL.LocalLanglandsResults.op hGA1)).bcW
  ((BundledImplications.K.LL.LocalLanglandsResults.op hGA1)).op4.op1.bC4 fieldConstructions_unconditional
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.E.inp : SpectralCrystallineHypotheses := ⟨s, (BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crystallineEvenRankCM_holds₃ hGA1 hCRe) s⟩
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.E.descFS : T.BiquadraticDescent := T.biquadraticDescent_of_weakBaseChange ((BundledImplications.K.LL.LocalLanglandsResults.op hGA1)).op4.op1.dn ((BundledImplications.L.LF.E.galS hGA1) ((BundledImplications.L.LF.E.inp hGA1 hCRe) s)) at' SP_unitaryIsobaricStrongMultiplicityOne weakLiftFormalProperties_holds
  ((BundledImplications.K.LL.LocalLanglandsResults.op hGA1)).bcW global_property_holds exponent_finite_place_holds BaseChangeAndInduction.Main.archimedeanBaseChange_holds AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF
end AutomorphyLifting.E
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.G.infB' : InfinitesimalCharWeakBaseChange := infinitesimalCharWeakBaseChange_of_weakInduction (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.reRes hGA1) (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl)
include hGA1 in
theorem _root_.BundledImplications.L.BundledModularity.G.auxiliary_statement_bundled : CommonInductionMember := comOf (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).bcW (BundledImplications.L.BundledModularity.adj hGA1) (CyclicBaseChange.bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1).core.gl) trEq' (BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle hGA1)
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.G.residualPotentialAutomorphy_primeField (k : LgK) (s : IntersectionSolubleTotallyReal) : ResidualPotentialAutomorphy 6 entriesInPrimeField :=
  residual_potential_automorphy_primeField_implication BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob MoretBaillyTheory.twistedModularCurvePoint_holds (BundledImplications.L.BundledModularity.modFld hGA1 hCoh hSBg) k s cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds (BundledImplications.L.BundledModularity.bcX hGA1) (cuspCMOf chebotarevDegreeOne_holds)
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledModularity.G.galU : GaloisRepParallelEvenWeight := galUOf HilbertGaloisRepresentation.patchG (HilbertGaloisRepresentation.splitCMFieldFamilyExists_holds QuaternionJacquetLanglands.U.exQ)
  (locUOf ((BundledImplications.L.LF.E.galS hGA1) ((BundledImplications.L.LF.E.inp hGA1 hCRe) s)) existsConjugateTwistingCharacter_holds (BundledImplications.L.BundledModularity.G.infB' hGA1) ((BundledImplications.L.BundledModularity.G.bcU hGA1) (BundledImplications.K.main_theorem_of_hypothesis hGA1)) twoCharactersParallelWeight_holds BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂)
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace TotallyRealModularity.G
include hGA1 hCoh hSBg in
theorem _root_.BundledImplications.L.BundledModularity.G.residualPotentialAutomorphy_six₃ : ResidualPotentialAutomorphy 6 entriesInPrimeField := (BundledImplications.L.BundledModularity.G.residualPotentialAutomorphy_primeField hGA1 hCoh hSBg) lgK intersectionSolubleTotallyReal_holds
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
end TotallyRealModularity.G
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp coE CP Hecke chC rhoB)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.CrystallineWeightTwist
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.CrystallineWeightTwist.tw_sph {P : Cusp k (Fin N)} (hN : 0 < N) (uP : P.Unitary) (P₁ : Cusp k (Fin 1)) {v : Pl k} (sP : (P.loc v).Sph)
    (s1 : (P₁.loc v).Sph) : ((P.tw (ch P₁)).loc v).Sph ∧
      AutomorphicTensorProduct.sat ((P.tw (ch P₁)).loc v) = (AutomorphicTensorProduct.sat (P.loc v)).map (· * ((ch P₁).loc v (SymplecticTransfer.unif v) : ℂ)) := by
  have hb : AutomorphicTensorProduct.sat (P₁.loc v) = {(((ch P₁).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)} := by
    have e := eq_cusp_char P₁
    have := AttachedGaloisRepresentation.satake_character_eq_singleton (χ := ch P₁) (v := v) (e ▸ s1)
    rwa [← e] at this
  exact TotallyRealFunctoriality.SymmetricPowerRankTwo.tw_sat (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1) (P := AutomorphicTensorProduct.cf P hN) (Q := AutomorphicTensorProduct.cf P₁ Nat.one_pos) uP sP s1 hb
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.CrystallineWeightTwist.coh_tw (smos : StrongMultiplicityOneSplit) {P : Cusp k (Fin N)} (hN : 0 < N) {P₁ : Cusp k (Fin 1)} {a : (k →+* ℂ) → Fin N → ℤ}
    {b : (k →+* ℂ) → Fin 1 → ℤ} (ca : Coh a P) (cb : Coh b P₁) :
    Coh (fun τ j => a τ j + b τ 0) (P.tw (ch P₁)) := by
  have I := (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1)
  have e1 := eq_cusp_char P₁
  have cjb : ∀ τ, b (ComplexEmbedding.conjugate τ) 0 = -b τ 0 := fun τ => by
    simpa using UnitarySimilitudeShimura.HeckePolynomialTransfer.weight_conjugate_eq_neg_rev cb.2.1 cb.2.2 τ 0
  have wb : (ch P₁).cusp.Wt b := e1 ▸ cb.2.2
  have W := wt_tw ca.2.2 wb cjb
  obtain ⟨v⟩ : Nonempty (Pl k) := inferInstance
  have uh : BaseChangeAndInduction.UH (ch P₁) := (Hecke.unitary_iff (ch P₁)).1 (e1 ▸ cb.1)
  have hPu : (P.tw (ch P₁)).Unitary := ((I.glob k N P v hN).2.2.2.2.2.2.2.1 (ch P₁)).2 uh ca.1
  refine ⟨hPu, ?_, W⟩
  have e := smos k {AutomorphicTensorProduct.cf ((P.tw (ch P₁)).cj (IsCMField.complexConj k).toRingEquiv) hN} {AutomorphicTensorProduct.cf (P.tw (ch P₁)).dual hN} ?_ ?_
  · exact TwistInfinitesimalCharacter.cuspidal_eq_of_cf_eq (Multiset.singleton_inj.1 e)
  · intro π mπ
    rw [Multiset.mem_singleton.1 mπ]
    obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := inferInstance
    refine ⟨AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary hPu _, φ, fun x hx y hy => ?_⟩
    have e : CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf ((P.tw (ch P₁)).cj (IsCMField.complexConj k).toRingEquiv) hN) =
        ((P.tw (ch P₁)).inf (ComplexEmbedding.conjugate φ)).map (·.re) := congrArg _ (TwistInfinitesimalCharacter.infinitesimalCharacter_complexConj _ φ)
    rw [e, (W _).2] at hx hy
    obtain ⟨x', mx, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨y', my, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 mx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 my
    refine ⟨-(a (ComplexEmbedding.conjugate φ) i + b (ComplexEmbedding.conjugate φ) 0) +
      (a (ComplexEmbedding.conjugate φ) j + b (ComplexEmbedding.conjugate φ) 0) + (i : ℤ) - j, ?_⟩
    simp [AutomorphicRepresentationsGL.rhoB]
    ring
  · have inj : Function.Injective (cP : Pl k → Pl k) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
    have gs := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P hN)
    have g1 := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P₁ Nat.one_pos)
    have gP := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf (P.tw (ch P₁)) hN)
    have sP := TwistInfinitesimalCharacter.sat_Pi I hN P (ch P₁)
    filter_upwards [gs, g1, gP, inj.tendsto_cofinite.eventually gP, sP, inj.tendsto_cofinite.eventually sP] with w s1 t1 s2 s3 a1 a2 ne
    obtain ⟨-, b'⟩ := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp (P.tw (ch P₁)) hN hPu (IsCMField.complexConj k).toRingEquiv (cP w) s3
    have eb : AutomorphicTensorProduct.below (IsCMField.complexConj k).toRingEquiv.toRingHom (cP w) = w :=
      (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (cP w)).trans (UnitaryLift.conjPlace_conjPlace₆ w)
    rw [eb] at b'
    have d := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp (P.tw (ch P₁)) hN hPu w s2).2
    have mc : (((ch P₁).loc (cP w) (SymplecticTransfer.unif (cP w)) : ℂˣ) : ℂ) = (((ch P₁).loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ)⁻¹ := by
      have t1' : ((ch P₁).cusp.loc w).Sph := e1 ▸ t1
      obtain ⟨c1, c2⟩ := TwistInfinitesimalCharacter.conj_sat I Nat.one_pos (e1 ▸ cb.1) (e1 ▸ cb.2.1) w t1'
      rw [AttachedGaloisRepresentation.satake_character_eq_singleton c1, AttachedGaloisRepresentation.satake_character_eq_singleton t1', Multiset.map_singleton] at c2
      exact Multiset.singleton_inj.1 c2
    show (Multiset.bind _ _) = (Multiset.bind _ _)
    rw [Multiset.singleton_bind, Multiset.singleton_bind]
    show AutomorphicTensorProduct.sat (((P.tw (ch P₁)).cj (IsCMField.complexConj k).toRingEquiv).loc w) = AutomorphicTensorProduct.sat ((P.tw (ch P₁)).dual.loc w)
    rw [b', d, a1, a2, (TwistInfinitesimalCharacter.conj_sat I hN ca.1 ca.2.1 w s1).2, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun t _ => ?_
    simp only [Function.comp, mc, mul_inv, inv_inv]
end Crystallinity.CrystallineWeightTwist
end
end
