import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part08
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct RamifiedTwistIsobaric
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {N : ℕ}
end GaloisRepBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct RamifiedTwistIsobaric
namespace GaloisRepBaseChangeInduction
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.GaloisRepBaseChangeInduction.bcU {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {s σ η} (C : CycExt k k' 2 s σ η)
    {N : ℕ} (P : Cusp k (Fin N)) (hN : 0 < N) (un : P.Unitary) (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.Unitary ∧ ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
      (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w) := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  have O : TotallyRealFunctoriality.Open := (ClosedImplications.AutomorphicImplications.T.op hGA1)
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
  refine ⟨τ, un', fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
end GaloisRepBaseChangeInduction
end UnitaryTraceFormula
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt Hecke iC CP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.GaloisRepBaseChangeInduction.exists_semisimple_rep_over_extension (g : WeakGaloisRepresentationsOfCuspForms) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ} (hN : 0 < N)
    (P : Cusp k (Fin N)) (hU : P.Unitary) (θ₀ : Hecke k) (hθ : ∀ x, ‖(θ₀.χ x : ℂ)‖ = 1) (e : ℤ)
    (hco : ∀ (i : CP k) (z : ℂˣ), θ₀.χ (iC i z) = UnramifiedReciprocity.sI z ^ e) (hQ : (P.tw θ₀).IsRegularAlgebraicConjSelfDual)
    {T₀ : Finset ℕ} (hT1 : ∀ l ∈ T₀, l.Prime) (c1 : ∀ w : Pl k, ¬ (P.loc w).Sph → ∃ l ∈ T₀, (l : 𝓞 k) ∈ w.asIdeal)
    (c2 : ∀ w : Pl k, ¬ ((P.tw θ₀).loc w).Sph → ∃ l ∈ T₀, (l : 𝓞 k) ∈ w.asIdeal)
    (c3 : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T₀ v.P → (P.loc w).Sph)
    (f : Ideal Zb → ℕ) (hf : ∀ Q : Ideal Zb, Q.IsMaximal → (f Q).Prime ∧ ((f Q : ℕ) : Zb) ∈ Q)
    {B : Finset (Ideal Zb)} {R : Finset ℕ} (hBR : B.image f ⊆ R) {X k' : Fld} [NumberField k'] [IsCMField k'] {m : ℕ} {δ : Qb} {η : Hecke k}
    (q : IsQuadraticStep k R T₀ X (-1) k' m δ η) :
    ∃ (r' : Rep N (Ol p)) (T : Finset ℕ), IsRep (Gal k') r' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k') (gen r') ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → Off T Q → Dec Q ≤ Gal k' → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' Q r' (Hh e N P Q)) ∧
      ∀ Q ∈ B, Q ∈ GaloisPatchingTotallyReal.SphericalPrimesAway P p → Q.IsMaximal → SplitAt Q k k' ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' Q r' (Hh e N P Q) := by
  have hL := pLC
  have hC' := hL.2.2.1 k'
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have spP : (P.loc v).Sph := GaloisPatchingTotallyReal.sph_m q.pr hT1 c1 hmv
  have spQ : ((P.tw θ₀).loc v).Sph := GaloisPatchingTotallyReal.sph_m q.pr hT1 c2 hmv
  obtain ⟨P', uP', bcP⟩ := (FurtherClosedImplications.GaloisRepImplications.GaloisRepBaseChangeInduction.bcU hGA1) C P hN hU ⟨v, spP, x, hx, hne⟩
  obtain ⟨Q', rcQ, bcQ⟩ := (FurtherClosedImplications.GaloisRepImplications.bCQ hGA1) k k' s σ η C N (P.tw θ₀) hN hQ ⟨v, spQ, x, hx, hne⟩
  have uΘ : ∀ y, ‖((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀).χ y : ℂ)‖ = 1 := fun y => hθ _
  have uT := twU hN uP' uΘ
  have eQ := eq_tw C hN (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rcQ) uT bcP bcQ
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have hdec : ∀ Q ∈ B, Q.IsMaximal → Dec Q ≤ Gal (IntermediateField.adjoin ℚ {δ}) := fun Q hQB hQm =>
    q.spl _ (hBR (Finset.mem_image_of_mem f hQB)) (hf Q hQm).1 Q hQm (hf Q hQm).2
  obtain ⟨w₀⟩ : Nonempty (Pl k') := inferInstance
  have hex : ∀ Q : Ideal Zb, ∃ w : Pl k', Q.IsMaximal → ∃ v : UnitarySimilitudeShimura.Over k' w, v.P = Q := fun Q => by
    by_cases hQ' : Q.IsMaximal
    · obtain ⟨w, v, h⟩ := hC'.1 Q hQ'
      exact ⟨w, fun _ => ⟨v, h⟩⟩
    · exact ⟨w₀, fun h => absurd h hQ'⟩
  choose gw hgw using hex
  let T : Finset (Pl k') := (B.filter fun Q => Q.IsMaximal ∧ Q ∈ GaloisPatchingTotallyReal.SphericalPrimesAway P p).image gw
  have hTs : ∀ w ∈ T, (P'.loc w).Sph ∧ cP w ≠ w := fun w hw => by
    obtain ⟨Q, hQf, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hQB, hQm, hQG⟩ := Finset.mem_filter.1 hQf
    obtain ⟨v', hv'⟩ := hgw Q hQm
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' C.le _ v'
    have h4 := GaloisPatchingTotallyReal.spherical_of_mem_sphericalPrimesAway hL hQG _ u (hu.trans hv')
    have h9 := hL.2.1 k' _ _ v' iq hE0
    exact ⟨(bcP _ h4.1).1, h9.2 (h9.1 (by rw [hv']; exact hdec Q hQB hQm))⟩
  have hcs : (P'.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀)).cj (IsCMField.complexConj k').toRingEquiv = (P'.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀)).dual := by
    rw [← eQ]; exact rcQ.2
  obtain ⟨ξ, ξu, ξ0, ξ1, ξT⟩ := thetaFix (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀) uΘ T fun w hw =>
    ⟨(hTs w hw).2, fun h2 y hy => unr_conj hN uP' _ hcs (hTs w hw).1 (hTs _ h2).1 y hy⟩
  let θ₁ : Hecke k' := (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀).hmul ξ
  have eR : Q'.tw ξ = P'.tw θ₁ := by rw [eQ, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_tw]; rfl
  have rcR : (P'.tw θ₁).IsRegularAlgebraicConjSelfDual := eR ▸ regularAlgebraic_conjSelfDual_cuspidal_twist rcQ ξ ξ0 ξ1
  obtain ⟨r₁, g1, g2, -, g3⟩ := g k' p ι N (P'.tw θ₁) hN rcR
  obtain ⟨a, a1, a2⟩ := exists_padic_avatar (p := p) ι θ₁ e fun i => by
    obtain ⟨m', h1, h2⟩ := exists_heckeCharCompNorm_complexIdele_eq_zpow C.le θ₀ e hco i
    refine ⟨m', h1, fun z => ?_⟩
    show (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le θ₀).χ (iC i z) * ξ.χ (iC i z) = _
    rw [h2, ξ0, mul_one]
  have hfin : {w : Pl k' | ¬ θ₁.Unr w}.Finite := Filter.eventually_cofinite.1 (LocalCoefficients.BaseChangeRankOne.unr_ae θ₁)
  obtain ⟨T₁, t1, t2, t3⟩ := hC'.2.2.2.2 _ hfin
  refine ⟨TensorProductLifting.tw r₁ (rankOneCharacter₂ a), insert p (T₀ ∪ T₁), AutomorphicRepresentationsGL.rep_tw g1 (isCharacter_rankOneCharacter a1), semi_tw _ g2, ?_, ?_⟩
  · intro Q hQ' hOff hDec
    obtain ⟨w', v', rfl⟩ := hC'.1 Q hQ'
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' C.le w' v'
    have hsp : (P.loc (AutomorphicTensorProduct.und C.le w')).Sph := c3 _ u (by
      rw [hu]
      exact fun l hl hlp => hOff l (by simp [hl]) hlp)
    have hθ₁ : θ₁.Unr w' := by
      by_contra hn
      exact t3 w' v' (fun l hl hlp => hOff l (by simp [hl]) hlp) hn
    exact frobenius_baseChange_of_spherical hL hN e C.le bcP θ₁ g3 a2 v' hsp (hOff p (by simp) Fact.out) (inf_le_left.trans hDec) hθ₁
  · intro Q hB' hG' hQ'
    obtain ⟨v', hv'⟩ := hgw Q hQ'
    have hwT : gw Q ∈ T := Finset.mem_image_of_mem gw (Finset.mem_filter.2 ⟨hB', hQ', hG'⟩)
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' C.le _ v'
    have h4 := GaloisPatchingTotallyReal.spherical_of_mem_sphericalPrimesAway hL hG' _ u (hu.trans hv')
    have hsa : SplitAt v'.P k k' := q.at' _ (by rw [hv']; exact hdec _ hB' hQ')
    rw [← hv']
    exact ⟨hsa, frobenius_baseChange_of_spherical hL hN e C.le bcP θ₁ g3 a2 v' h4.1 (by rw [hv']; exact h4.2) hsa (ξT _ hwT)⟩
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.GaloisRepBaseChangeInduction.core (g : WeakGaloisRepresentationsOfCuspForms) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ} (hN : 0 < N)
    (P : Cusp k (Fin N)) (hU : P.Unitary) (θ₀ : Hecke k) (hθ : ∀ x, ‖(θ₀.χ x : ℂ)‖ = 1) (e : ℤ)
    (hco : ∀ (i : CP k) (z : ℂˣ), θ₀.χ (iC i z) = UnramifiedReciprocity.sI z ^ e) (hQ : (P.tw θ₀).IsRegularAlgebraicConjSelfDual) :
    ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p →
      (P.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (ShiftedHeckePolynomial e N w (AutomorphicTensorProduct.sat (P.loc w))) := by
  have hL := pLC
  have hC := hL.2.2.1 k
  have gP := BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (AutomorphicTensorProduct.cf P hN)
  have gQ := BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (AutomorphicTensorProduct.cf (P.tw θ₀) hN)
  have hfin : ({w : Pl k | ¬ (P.loc w).Sph} ∪ {w : Pl k | ¬ ((P.tw θ₀).loc w).Sph}).Finite :=
    (Filter.eventually_cofinite.1 gP).union (Filter.eventually_cofinite.1 gQ)
  obtain ⟨T₀, hT1, hT2, hT3⟩ := hC.2.2.2.2 _ hfin
  obtain ⟨f, hf⟩ := exists_prime_mem_of_isMaximal k
  obtain ⟨R₀, hR₀⟩ := (qF k).2
  obtain ⟨r, h1, h2, h3⟩ := patching_holds k p ι N (Hh e N P) (GaloisPatchingTotallyReal.SphericalPrimesAway P p) (by
    intro B X hX hGX
    obtain ⟨k', i1, i2, m, δ, η, q, -, -⟩ := hR₀ (R₀ ∪ B.image f) T₀ X Finset.subset_union_left hX hGX
    obtain ⟨s, σ, C⟩ := q.cyc
    obtain ⟨r', T, a1, a2, a3, a4⟩ := (FurtherClosedImplications.GaloisRepImplications.GaloisRepBaseChangeInduction.exists_semisimple_rep_over_extension hGA1) g ι hN P hU θ₀ hθ e hco hQ hT1 (fun w h => hT2 w (.inl h)) (fun w h => hT2 w (.inr h))
      (fun w v ho => by
        by_contra hn
        exact hT3 w v ho (.inl hn)) f hf Finset.subset_union_right q
    exact ⟨k', i1, r', T, C.le, q.idx, q.dis, a1, a2, a3, a4⟩)
  refine ⟨r, h1, h2, fun w v hw hsp => ?_⟩
  have := h3 _ ⟨w, v, rfl, hsp, hw⟩ v.max
  rwa [twistedPolynomialUnderPrime_eq hL e N P v] at this
end GaloisRepBaseChangeInduction
end UnitaryTraceFormula
end
end
