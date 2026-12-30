import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part09
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part10
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part12
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.st_step (hL : PlaceSplittingProperties) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k]
    [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {Pi : Cusp k (Fin (n + 1))}
    (S : TowerStageData₂ ι n r T Q Pi) (q : IsQuadraticStep k R T X e k' m δ η) (kX : k ≤ X) (hX : ∀ g ∈ Gal X, red r g = 1) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), TowerStageData₂ ι n r T Q Pi' ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph → (Pi'.loc w).Sph := by
  obtain ⟨h, Pi', h1, h0, hbc⟩ := (BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.base_change_step_weight_zero hGA1) q (Nat.succ_pos n) S.rc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 S.wt, rep_mono S.rep h, irr_up S.rep h kX S.irr q.dis hX, ?_, ?_⟩, fun w hw => (hbc w hw).1⟩
  · intro w v ho
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    obtain ⟨s1, f1⟩ := S.fr _ u (hu ▸ ho)
    obtain ⟨s2, e2⟩ := hbc w s1
    refine ⟨s2, ?_⟩
    rw [e2]
    exact frob_up h S.rep.1 v u hu (hu ▸ f1)
  · intro w v hv
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    exact (hbc w (S.sq _ u (hu.trans hv))).1
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.exists_real_quadratic_extension_splitAt₃ (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} (S : TowerStageData₂ ι n r T Q Pi) (hG : Gd k E₀ n p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      TowerStageData₂ ι n r T Q Pi' ∧ Gd k' E₀ n p ∧ SphIn Pi' ∧ Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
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
end
end ResidualFieldFrobenius
end Crystallinity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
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
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.cl (I : SpectralInputs) (hDn : Down) (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hC : CrD) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (ev : Even n) (pos : 0 < n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))), TowerStageData₂ ι n r T Q Pi → Gd k E₀ n p → SphIn Pi →
      2 * n + 8 ≤ 2 ^ (j + 1) * Module.finrank ℚ k → UnitarySimilitudeShimura.CrisBox n k Q r := by
  induction j with
  | zero =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := (BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.exists_real_quadratic_extension_splitAt₃ hGA1) hL hQF hT S hG hS hQ hp
    have := last I hDn hL hC hT h hG.le S' G' s' rq (by rw [dg]; simpa using hd) hQ hp sa hσ hn ev pos
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
  | succ j ih =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := (BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.exists_real_quadratic_extension_splitAt₃ hGA1) hL hQF hT S hG hS hQ hp
    have := ih k' Pi' S' G' s' (by
      rw [dg]
      rw [pow_succ] at hd
      linarith)
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
end
end ResidualFieldFrobenius
include hGA1 in
open ResidualFieldFrobenius in
theorem _root_.BundledImplications.L.BundledCrystallinity.cRC : CrystallineCMReduction := by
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
    ((BundledImplications.L.BundledCrystallinity.BundledWeightZeroBaseChange.cl hGA1) I hDn hL hQF hC hT1 v.max hpv ev pos (2 * n + 8) k' Pi' S' gd sph hd)
end Crystallinity
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace Crystallinity
open UnitaryTraceFormula
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledCrystallinity.crD_of (h : SpectralInputs) : CrD := by
  obtain ⟨h0, hl, -, -, -, -, -, lr, -, -, -, gp, -, -, -, -, -, -, -, -, gl, -⟩ := id h
  exact cRD h (uP h (kEY h)) (conjugatePlaceReduction_holds h0 lr gl) (fS0 h0 hl lr gp cAR) (BundledImplications.L.BundledCrystallinity.crystalline_of_supercuspidal_place hGA1 hCRe)
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledCrystallinity.crC_of (h : SpectralInputs) : CrC :=
  (BundledImplications.L.BundledCrystallinity.cRC hGA1) h (descentOfInputs_holds h (kEY h) (uP h (kEY h)) (seed h.1)) qF (BundledImplications.L.BundledGaloisRepImplications.bCQ hGA1) pLC (BundledImplications.L.BundledGaloisRepImplications.conjugateSelfDualPolarisation_holds₂ hGA1) ((BundledImplications.L.BundledCrystallinity.crD_of hGA1 hCRe) h)
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledCrystallinity.cr0_of' (h : SpectralInputs) : AutomorphyLifting.CrystallineWeightZeroOddRank := crystalline_weightZero_of_cm ((BundledImplications.L.BundledCrystallinity.crC_of hGA1 hCRe) h)
end Crystallinity
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
include hGA1 in
theorem _root_.BundledImplications.L.LF.gal0 : GaloisRepresentationExistsOddRank := galoisRepresentationExistsOddRank_of_principalSeriesSplit ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galW hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galoisPrincipalSeriesSplit_holds₅ hGA1) s) (BundledImplications.L.LF.attachment_bundled hGA1) AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.inp : LiftingTheoremHypotheses := ⟨unitaryFormsExistOddRank_of_ascent_descent ((BundledImplications.L.LF.gal0 hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) s) UnitaryTraceFormula.seed' ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.up hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.down hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.upIrr hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galDall hGA1) s),
  (BundledImplications.L.LF.gal0 hGA1) s, (BundledImplications.L.BundledCrystallinity.cr0_of' hGA1 hCRe) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) s)⟩
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.tower_descent : TowerDescentOddRank := ((BundledImplications.L.LF.BundledLiftingInputs.de hGA1) ((BundledImplications.L.LF.inp hGA1 hCRe) s))
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.lifting_statement_bundled : AutomorphyLiftingOddPrimeRank := ((BundledImplications.L.LF.BundledLiftingInputs.liftA hGA1) ((BundledImplications.L.LF.inp hGA1 hCRe) s))
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.automorphy_lifting_split : LiftB := ((BundledImplications.L.LF.BundledLiftingInputs.liftB hGA1) ((BundledImplications.L.LF.inp hGA1 hCRe) s))
end AutomorphyLifting
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace AutomorphyLifting.E
open AutomorphicTensorProduct.TensorProductFromCohomology
variable (s : SpectralCrystallineHypotheses)
include s
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.E.crAll : CrystallineAllRanks := fun k _ _ p _ ι n P r hn => (Nat.even_or_odd n).elim
  (fun h => (BundledImplications.L.BundledCrystallinity.crC_of hGA1 hCRe) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) s.s) k p ι n P r h hn) fun h => s.c k p ι n P r h
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.E.cr : CrystallineWeightZeroEveryRank := crystallineWeightZeroEveryRank_of_crystallineAllRanks ((BundledImplications.L.LF.E.crAll hGA1 hCRe) s)
include hGA1 in
theorem _root_.BundledImplications.L.LF.E.galS : GaloisRepresentationExistsEveryRank := galoisRepresentationExistsEveryRank_of_principalSeries ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galW hGA1) s.s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galoisPrincipalSeriesSplit_holds₅ hGA1) s.s) at'
include hGA1 in
theorem _root_.BundledImplications.L.LF.E.ud : UnitaryFormsExistEveryRank :=
  unitaryFormsExistEveryRank_of_galoisDefiniteAllForms ((BundledImplications.L.LF.E.galS hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) s.s) UnitaryTraceFormula.seed' ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.up hGA1) s.s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.down hGA1) s.s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.upIrr hGA1) s.s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galDall hGA1) s.s)
include hGA1 in
theorem _root_.BundledImplications.L.LF.E.aut : T.AutOf0 := T.autOf0 ((BundledImplications.L.LF.E.galS hGA1) s) _root_.TameTaylorWilesSystems.finIdx (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac
  _root_.TameTaylorWilesSystems.T.psi _root_.TameTaylorWilesSystems.T.principalSeriesOfTraces_holds global_property_holds
include hGA1 in
theorem _root_.BundledImplications.L.LF.E.g4 : CuspFormLocalPropertyEveryRank := cuspFormLocalPropertyEveryRank_of_attachedProperties ((BundledImplications.L.LF.E.ud hGA1) s) ((BundledImplications.L.LF.E.aut hGA1) s) AutomorphyLifting.LR.interpolation_holds bf at' lifting_auxiliary_first_holds global_property_holds fieldConstructions_unconditional lifting_auxiliary_third_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.E.systemLargePrime_holds₆ : SystemLargePrime := systemLargePrime_of_formsFreeBaseChange ((BundledImplications.L.LF.E.ud hGA1) s) ((BundledImplications.L.LF.E.aut hGA1) s) taylorWilesSystemExistsEveryRank_holds ((BundledImplications.L.LF.E.cr hGA1 hCRe) s) ((BundledImplications.L.LF.E.g4 hGA1) s) _root_.TameTaylorWilesSystems.finIdx
  (_root_.TameTaylorWilesSystems.uComm _root_.TameTaylorWilesSystems.finIdx) _root_.TameTaylorWilesSystems.jac _root_.TameTaylorWilesSystems.T.psi at' global_property_holds unitaryCuspSmallCentres_holds _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds
  _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.ParahoricCharacters.blkIw
include hGA1 in
theorem _root_.BundledImplications.L.LF.E.w2 : JacobiSumWeightsMetabelianRigidity := residual_jacobiWeightsMetabelianRigidity_of_torsionFree ((BundledImplications.L.LF.E.ud hGA1) s) cgB T.out0_holds fieldConstructions_unconditional lifting_auxiliary_first_holds at' (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.psuIw unitaryCuspSmallCentres_holds global_property_holds)
  (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob unitaryCuspSmallCentres_holds global_property_holds) _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds global_property_holds
include hGA1 in
theorem _root_.BundledImplications.L.LF.E.congruenceWeightZero_holds₆ : CongruenceWeightZero := cong10_of ((BundledImplications.L.LF.E.ud hGA1) s) cgB T.out0_holds fieldConstructions_unconditional lifting_auxiliary_first_holds at' (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.psuIw unitaryCuspSmallCentres_holds global_property_holds)
  (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob unitaryCuspSmallCentres_holds global_property_holds) _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds global_property_holds
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.E.second_lifting_theorem_of_spectral : IharaAvoidanceParahoricEveryRank := iharaAvoidanceParahoricEveryRank_of_tameGal RankTwoModularityLifting.LI.patchMain ((BundledImplications.L.LF.E.systemLargePrime_holds₆ hGA1 hCRe) s) PolarisedDeformation.C.copIrr PolarisedDeformation.C.copFlat LR_T_Rw LR_T_fontaineLaffailleIrreducible _root_.TameTaylorWilesSystems.TameRingJordanTypes.tDim
  _root_.TameTaylorWilesSystems.chi _root_.TameTaylorWilesSystems.L.iA _root_.TameTaylorWilesSystems.tameGal PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.dimLe PerfectRingCohomology.dimEq
include hGA1 in
theorem _root_.BundledImplications.L.LF.E.tower_descent : TowerDescentEveryRank := towerDescentEveryRank_of_wtOps lifting_first_hypotheses_hold ((BundledImplications.L.LF.E.galS hGA1) s) at' lifting_auxiliary_third_holds fieldConstructions_unconditional (AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1)))
include hGA1 hCRe in
theorem _root_.BundledImplications.L.LF.E.automorphy_lifting_split : LiftB := liftB_of_attachedPropertiesHalfExponent ((BundledImplications.L.LF.E.second_lifting_theorem_of_spectral hGA1 hCRe) s) ((BundledImplications.L.LF.E.congruenceWeightZero_holds₆ hGA1) s) ((BundledImplications.L.LF.E.tower_descent hGA1) s) ((BundledImplications.L.LF.E.galS hGA1) s) (BundledImplications.L.LF.potentiallyIwahoriLevel_holds₃ hGA1) bf tw DworkFamily.T.grothendieckQuasiUnipotence_holds DworkFamily.T.ju
  _root_.TameTaylorWilesSystems.tameGal at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
end AutomorphyLifting.E
end
