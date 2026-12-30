import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part11
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part12
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part16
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
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
namespace CrystallineTowerWeights
open ResidualFieldFrobenius
section bc
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction AutomorphicTensorProduct UnitaryTraceFormula.RamifiedTwistIsobaric
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.bCW (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (s σ η)
    (C : CycExt k k' 2 s σ η) (N : ℕ) (P : Cusp k (Fin N)) (hN : 0 < N) (rc : P.IsRegularAlgebraicConjSelfDual)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ (∀ a, P.Wt a → P'.Wt fun φ => a (φ.comp (incl C.le))) ∧
      ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
      (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w) := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1)
  have O : TotallyRealFunctoriality.Open := (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1)
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  refine ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩,
    fun b hb => UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' hb, fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.bcw {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {R T : Finset ℕ}
    {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R T X e k' m δ η) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (hRA : Pi.IsRegularAlgebraicConjSelfDual) (hT : ∀ l ∈ T, l.Prime)
    (hcov : ∀ w : AdelicSymplecticBasics.Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin N)), Pi'.IsRegularAlgebraicConjSelfDual ∧ (∀ a, Pi.Wt a → Pi'.Wt fun φ => a (φ.comp (incl h))) ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph →
      (Pi'.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi'.loc w) = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w) := by
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have hv : (Pi.loc v).Sph := by
    by_contra hv
    obtain ⟨l, hl, hlv⟩ := hcov v hv
    have hlm : l ≠ m := fun h => q.pr.2 (h ▸ hl)
    have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) q.pr.1).2 hlm
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
    have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
      have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
      rw [← h2]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨P', h1, h0, h2⟩ := (BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.bCW hGA1) k k' s σ η C N Pi hN hRA ⟨v, hv, x, hx, hne⟩
  exact ⟨C.le, P', h1, h0, h2⟩
end bc
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.exists_cusp_lift_preserving_spherical₂ (hL : PlaceSplittingProperties) (hR : Rmf) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k]
    [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {Pi : Cusp k (Fin (n + 1))} {a}
    (S : Sw ι n r T Q Pi a) (q : IsQuadraticStep k R T X e k' m δ η) (kX : k ≤ X) (hX : ∀ g ∈ Gal X, red r g = 1) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), Sw ι n r T Q Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph → (Pi'.loc w).Sph := by
  obtain ⟨h, Pi', h1, h0, hbc⟩ := (BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.bcw hGA1) q (Nat.succ_pos n) S.rc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 a S.wt, rep_mono S.rep h,
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff (n + 1) p k k' (gen r) inferInstance h (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen S.rep.1) S.ss,
    isResiduallyMultiplicityFree_of_disjoint hR S.rep.1 h kX S.rm q.dis hX, ?_, ?_⟩, fun w hw => (hbc w hw).1⟩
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
theorem _root_.BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.exists_real_quadratic_splitAt_of_primes₂ {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hR : Rmf) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} {a} (S : Sw ι n r T Q Pi a) (hG : Gd k E₀ N p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      Sw ι n r T Q Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ Gd k' E₀ N p ∧ SphIn Pi' ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := (BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.exists_cusp_lift_preserving_spherical₂ hGA1) hL hR hT S q gX.1 hX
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
end CrystallineTowerWeights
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
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
namespace CrystallineTowerWeights
open ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
include hGA1 in
theorem _root_.BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.cl (hL : PlaceSplittingProperties) (hP : PlaceOfEmbeddingExists) (hQF : QuadraticStepExistence) (hR : Rmf) (hC : CrystallineOverBaseField) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld} {M : ℕ}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (ev : Even M) (pos : 0 < n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ),
      Sw ι n r T Q Pi a → Gd k E₀ (M + 1) p → SphIn Pi → (∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) →
      2 * (M + 1) + 8 ≤ 2 ^ (j + 2) * Module.finrank ℚ k → IsCrystallineInWeightRange ι a Q r := by
  induction j with
  | zero =>
    intro k _ _ Pi a S hG hS bd hd
    obtain ⟨k₁, i1, i2, P₁, h, S₁, G₁, t₁, d₁, -, sa₁, σ₁, s1, n1⟩ := (BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.exists_real_quadratic_splitAt_of_primes₂ hGA1) hL hQF hR hT S hG hS hQ hp
    obtain ⟨k₂, j1, j2, P₂, h', S₂, G₂, t₂, d₂, rq, sa₂, σ₂, s2, n2⟩ := (BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.exists_real_quadratic_splitAt_of_primes₂ hGA1) hL hQF hR hT S₁ G₁ t₁ hQ hp
    have sa : SplitAt Q k k₂ := fun g hg => sa₂ ⟨hg.1, sa₁ hg⟩
    have e4 : (2 : ℕ) ^ (0 + 2) = 4 := by norm_num
    rw [e4] at hd
    have := last hL hP hC hT h h' hG.le S₂ G₂ t₂ rq (by rw [d₂, d₁]; omega) hQ hp sa s1 n1 s2 n2 ev pos (fun τ => bd _)
    exact box_down h (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa₁) (box_down h' (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h' sa₂) this)
  | succ j ih =>
    intro k _ _ Pi a S hG hS bd hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, -, sa, -⟩ := (BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.exists_real_quadratic_splitAt_of_primes₂ hGA1) hL hQF hR hT S hG hS hQ hp
    have := ih k' Pi' _ S' G' s' (fun τ => bd _) (by
      rw [dg]
      calc _ ≤ _ := hd
        _ = _ := by ring)
    exact box_down h (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa) this
end
end CrystallineTowerWeights
include hGA1 in
open ResidualFieldFrobenius CrystallineTowerWeights in
theorem _root_.BundledImplications.L.BundledCrystallinity.bundled_first_unconditional_statement : CrystallinityFromBaseField₂ := by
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
  obtain ⟨hle, Pi', S', sp⟩ := (BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.exists_cusp_lift_preserving_spherical₂ hGA1) hL hR hT1 S q gX.1 hX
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
    ((BundledImplications.L.BundledCrystallinity.CrystallineTowerWeights.cl hGA1) hL hP hQF hR hC hT1 v.max hpv ev pos (2 * (M + 1) + 8) k' Pi' _ S' gd sph (fun τ => bd _) hd)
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
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.evG : EvG := eVG frameTwoNegativePlaces₂ (gP2 localInputs) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.key hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.up hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.down hGA1) s) (BundledImplications.L.BundledGaloisRepImplications.locc' hGA1)
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crI : CrI := cRI ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.up hGA1) s) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.down hGA1) s) (BundledImplications.L.BundledGaloisRepImplications.locc' hGA1) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.galC hGA1) s) galoisAlgebraicCharacter_holds existsCharactersOfWeight_holds ((BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.evG hGA1) s) fsK fsE (BundledImplications.L.BundledCrystallinity.crystalline_of_supercuspidal_place hGA1 hCRe)
  residually_multiplicity_free_statement crLimG
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crystallineOverBaseField_holds₂ : CrystallineOverBaseField := (BundledImplications.L.BundledCrystallinity.crystallineOverBaseFieldOf_holds₃ hGA1) ((BundledImplications.L.BundledGaloisRepImplications.BundledAscentDescentVariant.in1 hGA1) s) mU2 eXC residually_multiplicity_free_statement ((BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crI hGA1 hCRe) s)
include hGA1 hCRe in
theorem _root_.BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crW : CrW := (BundledImplications.L.BundledCrystallinity.bundled_first_unconditional_statement hGA1) qF pLC (BundledImplications.L.BundledGaloisRepImplications.conjugateSelfDualPolarisation_holds₂ hGA1) placeOfEmbeddingExists_holds residually_multiplicity_free_statement ((BundledImplications.L.BundledCrystallinity.BundledCrystallinityVariant.crystallineOverBaseField_holds₂ hGA1 hCRe) s)
end CrystallinityAssembly
end Crystallinity
end
