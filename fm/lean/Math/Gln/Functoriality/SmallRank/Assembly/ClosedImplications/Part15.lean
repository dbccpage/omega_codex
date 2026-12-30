import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part09
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part10
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part14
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
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
namespace CrystallineTowerWeights
open ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.cl (hL : PlaceSplittingProperties) (hP : PlaceOfEmbeddingExists) (hQF : QuadraticStepExistence) (hR : Rmf) (hC : CrystallineOverBaseField) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld} {M : ℕ}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (ev : Even M) (pos : 0 < n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ),
      Sw ι n r T Q Pi a → Gd k E₀ (M + 1) p → SphIn Pi → (∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) →
      2 * (M + 1) + 8 ≤ 2 ^ (j + 2) * Module.finrank ℚ k → IsCrystallineInWeightRange ι a Q r := by
  induction j with
  | zero =>
    intro k _ _ Pi a S hG hS bd hd
    obtain ⟨k₁, i1, i2, P₁, h, S₁, G₁, t₁, d₁, -, sa₁, σ₁, s1, n1⟩ := (FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.exists_real_quadratic_splitAt_of_primes hGA1) hL hQF hR hT S hG hS hQ hp
    obtain ⟨k₂, j1, j2, P₂, h', S₂, G₂, t₂, d₂, rq, sa₂, σ₂, s2, n2⟩ := (FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.exists_real_quadratic_splitAt_of_primes hGA1) hL hQF hR hT S₁ G₁ t₁ hQ hp
    have sa : SplitAt Q k k₂ := fun g hg => sa₂ ⟨hg.1, sa₁ hg⟩
    have e4 : (2 : ℕ) ^ (0 + 2) = 4 := by norm_num
    rw [e4] at hd
    have := last hL hP hC hT h h' hG.le S₂ G₂ t₂ rq (by rw [d₂, d₁]; omega) hQ hp sa s1 n1 s2 n2 ev pos (fun τ => bd _)
    exact box_down h (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa₁) (box_down h' (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h' sa₂) this)
  | succ j ih =>
    intro k _ _ Pi a S hG hS bd hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, -, sa, -⟩ := (FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.exists_real_quadratic_splitAt_of_primes hGA1) hL hQF hR hT S hG hS hQ hp
    have := ih k' Pi' _ S' G' s' (fun τ => bd _) (by
      rw [dg]
      calc _ ≤ _ := hd
        _ = _ := by ring)
    exact box_down h (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa) this
end
end CrystallineTowerWeights
include hGA1 in
open ResidualFieldFrobenius CrystallineTowerWeights in
theorem _root_.FurtherClosedImplications.Crystallinity₂.closed_statement_holds : CrystallinityFromBaseField₂ := by
  intro hQF hL hCS hP hR hC k _ _ p _ ι n Pi a r pos rc wt rep ss rm fr w v hw hsph
  have hfin := (hCS k p ι (n + 1) Pi (fun _ => 1) (Nat.succ_pos n) rc).1
  have hb := hfin.and fr
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have S : Sw ι n r T v.P Pi a := by
    refine ⟨rc, wt, rep, ss, rm, fun w' v' ho => ?_, fun w' v' e => ?_⟩
    · have := not_not.1 (hT3 w' v' ho)
      exact ⟨this.1, this.2 v'⟩
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact hsph
  obtain ⟨M, ev, bd⟩ : ∃ M : ℕ, Even M ∧ ∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M := by
    obtain ⟨C, hC'⟩ := (Set.finite_range fun τ : k →+* ℂ => a τ 0 - a τ (Fin.last n) + n).bddAbove
    refine ⟨2 * C.toNat, even_two_mul _, fun τ => ?_⟩
    have : a τ 0 - a τ (Fin.last n) + n ≤ C := hC' (Set.mem_range_self τ)
    push_cast
    omega
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY rep
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (M + 4)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  obtain ⟨hle, Pi', S', sp⟩ := (FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.exists_cusp_lift_preserving_spherical hGA1) hL hR hT1 S q gX.1 hX
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) (M + 1) p := by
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
  have hd : 2 * (M + 1) + 8 ≤ 2 ^ (2 * (M + 1) + 8 + 2) * Module.finrank ℚ k' := by
    have h1 : 2 * (M + 1) + 8 < 2 ^ (2 * (M + 1) + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * (M + 1) + 8) ≤ 2 ^ (2 * (M + 1) + 8 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (M + 1) + 8 ≤ 2 ^ (2 * (M + 1) + 8 + 2) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact box_down hle (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq hle sa)
    ((FurtherClosedImplications.Crystallinity₂.CrystallineTowerWeights.cl hGA1) hL hP hQF hR hC hT1 v.max hpv ev pos (2 * (M + 1) + 8) k' Pi' _ S' gd sph (fun τ => bd _) hd)
end Crystallinity
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace Crystallinity
open UnitaryTraceFormula
namespace CrystallinityAssembly
variable (s : TwistedSpectralExpansion)
include s
include hGA1 in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.evG : EvG := eVG frameTwoNegativePlaces₂ (gP2 localInputs) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.key hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.up hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.down hGA1) s) (FurtherClosedImplications.GaloisRepImplications.locc' hGA1)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crI : CrI := cRI ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.up hGA1) s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.down hGA1) s) (FurtherClosedImplications.GaloisRepImplications.locc' hGA1) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.galC hGA1) s) galoisAlgebraicCharacter_holds existsCharactersOfWeight_holds ((FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.evG hGA1) s) fsK fsE (FurtherClosedImplications.Crystallinity₂.crystalline_of_supercuspidal_place hGA1 hCRe)
  residually_multiplicity_free_statement crLimG
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crystallineOverBaseField_holds : CrystallineOverBaseField := (FurtherClosedImplications.Crystallinity₂.crystallineOverBaseFieldOf_holds₂ hGA1) ((FurtherClosedImplications.GaloisRepImplications.AscentDescentVariant.in1 hGA1) s) mU2 eXC residually_multiplicity_free_statement ((FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crI hGA1 hCRe) s)
include hGA1 hCRe in
theorem _root_.FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crW : CrW := (FurtherClosedImplications.Crystallinity₂.closed_statement_holds hGA1) qF pLC (FurtherClosedImplications.GaloisRepImplications.conjugateSelfDualPolarisation_holds hGA1) placeOfEmbeddingExists_holds residually_multiplicity_free_statement ((FurtherClosedImplications.Crystallinity₂.CrystallinityVariant.crystallineOverBaseField_holds hGA1 hCRe) s)
end CrystallinityAssembly
end Crystallinity
end
