import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part03
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open UnitaryLift (cP)
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.strongMultiplicityOneSplit_holds₃ : StrongMultiplicityOneSplit := by
  intro E _ _ A B h1 h2
  have I : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1)
  obtain ⟨c, tg⟩ := (BundledImplications.L.BundledAutomorphicImplications.Top.tGx hGA1) E (Or.inr inferInstance)
  refine EulerProductPoleOrder.core I (fun π hπ => (h1 π hπ).1) (fun π hπ => ?_) ?_
  · obtain ⟨u, φ, hφ⟩ := h1 π hπ
    exact ((BundledImplications.L.BundledAutomorphicImplications.Top.cls hGA1) E c tg.1 (CyclicBaseChange.exI φ) ((BundledImplications.L.BundledAutomorphicImplications.Top.invI hGA1) E φ) π u).1 hφ
  · filter_upwards [h2] with w hw hs
    refine hw ?_
    have e : AutomorphicTensorProduct.cv w = AutomorphyLiftingStatement.conjPlace E w := UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply w
    intro h
    exact hs (e.trans h)
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.twistAux₂ : CuspFormTwists₂ := fun E _ _ W =>
  ⟨fun N hN l a Pi ha hc hC => TwistInfinitesimalCharacter.twist_infChar_and_satake_conj (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1) W hN l a Pi ha hc hC,
    fun a b μ l S lA lB lam A B hμ hS hA hB hl => TwistInfinitesimalCharacter.exists_twist_isobaric_sum (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1) W a b μ l S lA lB lam A B hμ hS hA hB hl⟩
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.mem (h : StrongMultiplicityOneSplit) : Mem := TwistInfinitesimalCharacter.mem_of (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1) (BundledImplications.L.BundledAutomorphicImplications.Top.pInf hGA1) (BundledImplications.L.BundledAutomorphicImplications.Top.exponentDictionary_of_bundle hGA1) h
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
include hGA1 in
open UnitarySimilitudeShimura UnitarySimilitudeShimura.HeckePolynomialTransfer in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.galoisOddRankSupercuspidal_holds₂ : GaloisOddRankSupercuspidal := by
  intro k _ _ p _ ι E₀ N P s hB hU hO h1 hCoh hSph hs hSC hsp
  obtain ⟨un, cs, w0⟩ := hCoh
  have I : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1)
  have ga : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary := BundledImplications.K.ga1 hGA1
  have hN : 0 < N := by omega
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists k
  let S : Finset (Pl k) := {s, conjPlace k s}
  have hS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) ∧ conjPlace k w ≠ w ∧ conjPlace k w ∈ S := fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨hSC, hs, by simp [S]⟩
    · obtain rfl := Finset.mem_singleton.1 hw
      refine ⟨by rw [cPl_eq]; exact supercuspidal_conjugatePlace I cs hN hSC, ?_, by simp [S, cPl_cPl]⟩
      rw [cPl_cPl]; exact hs.symm
  obtain ⟨B, _, _, _, _, _, hD, ⟨A⟩⟩ := TameTaylorWilesSystems.exB k N C S hU hO h1 ⟨s, by simp [S]⟩ fun w hw => (hS w hw).2
  have soft := AutomorphicTensorProduct.ubsoft k B N C S A hU hO h1 hD
  obtain ⟨F, hF⟩ := soft.2.1
  have H : DefiniteUnitaryGroup.FrameFacts F := F.facts
  have scS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w) := fun w hw => (hS w hw).1
  have nS : ∀ w, (P.loc w).Sph → w ∉ S := fun w hsw hw =>
    SupercuspidalBaseChange.not_sph I.glob h1 (SupercuspidalBaseChange.cuspidal_class_of_supercuspidal (scS w hw)) hsw
  obtain ⟨π', c1, c2, c3, c4⟩ := AutomorphicTensorProduct.TensorProductFromCohomology.UB_unitaryBaseChangeDescent k B N C S A hU hO h1 hD (weightZero₃ A) P un cs w0 scS hSph
  have const := const_T H c1
  have mo := AutomorphicTensorProduct.TensorProductFromCohomology.unitary_multiplicity_one_holds k B N C S A hU hO h1 hD _ const (fun w hw => ⟨_, localJacquetLanglandsComponent_map_Tm (c3 w hw)⟩)
    (fun w hw => ⟨_, hF w hw, fixed_map_linearEquiv (c4 w hw _ (hF w hw))⟩)
  obtain ⟨r, r1, r2, r3, r4⟩ := ga k E₀ B N C S _ p ι hB hU hO h1 hD const mo.1 mo.2
  refine ⟨r, r1, r2, fun w v hw hsp' => ?_⟩
  have hsph : (P.loc w).Sph := by
    by_contra h
    exact hw (Or.inr h)
  have hwp : (p : 𝓞 k) ∉ w.asIdeal := fun h => hw (Or.inl h)
  obtain ⟨ψ, σ, α, c, hα, e⟩ := point I hO h1 c2 hD (nS _ hsph) (split_of hsp') hsph
  have far : Far S w := ⟨s, by simp [S], fun p' pp hw' hs' => hwp (by
    have := UnitarySimilitudeShimura.FromSplitPrimes.prime_uniq pp (Fact.out : p.Prime) hs' hsp
    rwa [this] at hw')⟩
  have := (r4 w v ψ _ hsp' far (hpoly_of_comp H (split_of hsp') ψ (comp_T c) hα)).1
    fun h => hwp ((UnitarySimilitudeShimura.Cg.nat_over v p).2 h)
  rw [← e] at this
  have hq : (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) = (SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) := by
    obtain ⟨m, hm⟩ := hO
    have e1 : (N - 1) / 2 = m := by omega
    have e2 : ((N : ℂ) - 1) / 2 = (m : ℂ) := by rw [hm]; push_cast; ring
    rw [e1, e2, Complex.cpow_natCast]
  have e' : NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)) =
      ((AutomorphicTensorProduct.sat (P.loc w)).map fun a => X - Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) * a)).prod := by
    simp only [NormalizedHeckePolynomial, hq]
  change HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
  rw [e']
  exact this
end UnitaryTraceFormula
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace RamifiedTwistIsobaric
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {N : ℕ}
end RamifiedTwistIsobaric
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct RamifiedTwistIsobaric
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.bCQ : RamifiedCuspidalBaseChange := by
  intro k k' _ _ _ _ s σ η C N P hN rc ⟨v, hs, x, hx, hne⟩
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
  refine ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩, fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
end UnitaryTraceFormula
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace RankInductionImplications
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {N d : ℕ}
variable [IsCMField k] [IsCMField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
include hGA1 in
theorem _root_.BundledImplications.L.BundledGaloisRepImplications.RankInductionImplications.bcd (C : CycExt k k' d s σ η) (hd : d.Prime) {P : Cusp k (Fin N)} (hN : 0 < N) (rc : P.IsRegularAlgebraicConjSelfDual) (v : AutomorphicTensorProduct.Pl k)
    (hs : (P.loc v).Sph) (x : (ptV k v).Kˣ) (ho : WeilDeligneTheory.F.od x = 0) (hne : lch η v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ P'.Unitary ∧ AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P' hN} := by
  have I : AutomorphicTensorProduct.In := (BundledImplications.L.BundledAutomorphicImplications.Top.inn hGA1)
  have O : TotallyRealFunctoriality.Open := (BundledImplications.L.BundledAutomorphicImplications.T.op hGA1)
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' d s σ η C hd {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  have pw : lch η v ^ d = 1 := (AutomorphicTensorProduct.fl.places k k' d s σ η C hd v).2.2.2.2.1
  have hj : ∀ j ∈ Finset.range d, j ≠ 0 → AutomorphicTensorProduct.cf P hN ∉ twI (η.pow (j : ℤ)) {AutomorphicTensorProduct.cf P hN} := fun j hj j0 m => by
    have e : AutomorphicTensorProduct.cf (P.tw (η.pow (j : ℤ))) hN = AutomorphicTensorProduct.cf P hN := by
      simpa [twI] using (Multiset.mem_singleton.1 (by simpa [twI] using m)).symm
    have a1 : (lch η v x) ^ d = 1 := by rw [← MonoidHom.pow_apply, pw]; rfl
    have L : (lch η v ^ j) x ≠ 1 := by
      rw [MonoidHom.pow_apply]; exact pow_ne hd a1 hne j0 (Finset.mem_range.1 hj)
    have nx : ‖(x : (ptV k v).K)‖ = 1 := by
      have := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ x)
      rw [ho] at this
      simpa using this
    refine RamifiedTwistIsobaric.tw_ne I.glob hN hs (η := η.pow (j : ℤ)) (fun z e2 => L ?_) e
    rw [← localCharacter_npow, e2]
    exact BaseChangeAndInduction.TwistActionPoleCount.absValuePow_unramified v z x nx
  have h0 : twI (η.pow ((0 : ℕ) : ℤ)) {AutomorphicTensorProduct.cf P hN} = {AutomorphicTensorProduct.cf P hN} := by
    refine (Multiset.map_congr rfl fun π _ => ?_).trans (Multiset.map_id' _)
    rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one _ fun _ => by simp [Hecke.pow]]
    rfl
  rw [multiplicityPairing_orb h0 hj hd.pos] at hip
  obtain ⟨a, rfl⟩ := RamifiedTwistIsobaric.exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : AutomorphicTensorProduct.rank ({a} : Isob k') = N :=
    (((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN)
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := by
    simp only [AutomorphicTensorProduct.rank] at hr
    exact hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  exact ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I hd hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩, un', W'⟩
end RankInductionImplications
end UnitaryTraceFormula
end
end
