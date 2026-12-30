import Gln.Functoriality.SmallRank.Assembly.EndTheorems.Part03
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part08
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace RankInductionImplications
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalCoefficients.Loc (WeilGroupRankOne.weil WeilGroupRankOne.rc)
variable {N l : ℕ} [Fact l.Prime]
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.RankInductionImplications.ps_step (W : WeakGaloisRepresentationsOfCuspForms) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (ι : Ql l ≃+* ℂ) (hN : 0 < N) (n : ℕ)
    (IH : ∀ m < n, PS ι N m) : PS ι N n := by
  intro k _ _ π r uk rc ir ss hF P hP hl sp ξ hc hs sm H oH iH hn hH
  by_cases sph : (π.loc (pk k P hP).v).Sph
  · have fr := fr_at hF hP hl sph
    exact ⟨⟨1, one_pos, fun g hg => by simp [fr.1 g hg]⟩, fun g _ => tr_sph' I hN hP ir fr sph ξ hs g⟩
  have ht : H ≠ ⊤ := fun e => sph (sph_of_unr I hN hP hs sm fun u hu i => hH u (e ▸ Subgroup.mem_top u) hu i)
  obtain ⟨d, η₁, hd, cη, ne, pw, hle⟩ := exists_eta H oH (iH ▸ hn) ht
  let v : AutomorphicTensorProduct.Pl k := (pk k P hP).v
  have he : {u : AutomorphicTensorProduct.Pl k | ¬ (π.loc u).Sph}.Finite := (I.glob k N π v hN).2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨s, hsR, ssp, hsq⟩ := aux_place (insert v (insert (AutomorphicTensorProduct.cv v) he.toFinset)) hd
  have s1 : s ≠ v := fun e => hsR (by simp [e])
  have s2 : s ≠ AutomorphicTensorProduct.cv v := fun e => hsR (by simp [e])
  have s3 : (π.loc s).Sph := by
    by_contra c
    exact hsR (by simp [c])
  obtain ⟨μ, cμ, pμ, u, ou, hu⟩ := ram_char (ptV k s) hd (by rw [q_card]; exact hsq)
  let η₀ : ∀ v' : AutomorphicTensorProduct.Pl k, BaseChangeAndInduction.Chr (ptV k v') := Function.update (Function.update (fun _ => 1) v η₁) s μ
  have e0 : η₀ s = μ := Function.update_self _ _ _
  have e1 : η₀ v = η₁ := (Function.update_of_ne s1.symm _ _).trans (Function.update_self _ _ _)
  have cc : ∀ a : AutomorphicTensorProduct.Pl k, AutomorphicTensorProduct.cv (AutomorphicTensorProduct.cv a) = a := fun a => ((AutomorphicTensorProduct.splitF k k k le_rfl le_rfl).2.2.2.2.1 a).1
  have a1 : Continuous (η₀ v) ∧ η₀ v ^ d = 1 ∧ (η₀ v ≠ 1 → AutomorphicTensorProduct.Split v ∧ AutomorphicTensorProduct.cv v ∉ ({v, s} : Finset (AutomorphicTensorProduct.Pl k))) :=
    ⟨e1 ▸ cη, e1 ▸ pw, fun _ => ⟨sp, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨sp, s2.symm⟩⟩⟩
  have a2 : Continuous (η₀ s) ∧ η₀ s ^ d = 1 ∧ (η₀ s ≠ 1 → AutomorphicTensorProduct.Split s ∧ AutomorphicTensorProduct.cv s ∉ ({v, s} : Finset (AutomorphicTensorProduct.Pl k))) :=
    ⟨e0 ▸ cμ, e0 ▸ pμ, fun _ => ⟨ssp, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => s2 (by rw [← e, cc]), ssp⟩⟩⟩
  obtain ⟨k', nk, ck, t, σ, ξ₁, C, ok, -, loc⟩ := F.a21 k d k {v, s} η₀ uk hd inferInstance
    ⟨le_rfl, fun g hg h' hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ (fun v' hv' => by
      rcases Finset.mem_insert.1 hv' with e | e
      · rw [e]; exact a1
      · rw [Finset.mem_singleton.1 e]; exact a2)
  have PL := F.places k k' d t σ ξ₁ C hd
  have el : ξ₁.loc v = η₁ := (loc v (by simp)).trans e1
  have es : ξ₁.loc s = μ := (loc s (by simp)).trans e0
  have hNv : ¬ AutomorphicTensorProduct.SplitIn C.le v := fun e => ne (el.symm.trans ((PL v).2.1.1 e))
  obtain ⟨w₀, hw₀⟩ := (PL v).2.2.1.1 hNv
  let w : AutomorphicTensorProduct.Pl k' := (pk k' P hP).v
  have ew : AutomorphicTensorProduct.und C.le w = v := und_pk_eq C.le hP
  have hov : BaseChangeAndInduction.ov C.le v = {w} := by
    have hm : w ∈ BaseChangeAndInduction.ov C.le v := AutomorphicTensorProduct.mem_placesOver₅.2 ew
    rw [hw₀] at hm ⊢
    rw [Finset.mem_singleton.1 hm]
  have un : π.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  obtain ⟨π', rc', un', wbc⟩ := (FurtherClosedImplications.GaloisRepImplications.RankInductionImplications.bcd hGA1) C hd hN rc s s3 u ou (by
    show ξ₁.loc s u ≠ 1
    rw [es]; exact hu)
  obtain ⟨ir', ss', F'⟩ := down W I ι C hd uk ok.1 hN rc' un un' wbc s ir ss hF
  have sp' : AutomorphicTensorProduct.Split (k := k') (pk k' P hP).v := fun e => by
    have h1 : AutomorphicTensorProduct.und C.le (AutomorphicTensorProduct.cv w) = AutomorphicTensorProduct.cv (AutomorphicTensorProduct.und C.le w) := (PL v).2.2.2.2.2.2 w
    have e' : AutomorphicTensorProduct.cv w = w := e
    rw [e', ew] at h1
    exact sp h1.symm
  have L := placeBelow_le_placeBelow C.le hP
  have sup' := supp_up I C hd hN un un' wbc hP hov hc hs
  have rng : (completionNorm C.le hP).range = η₁.ker := by
    ext a
    have key := AutomorphicTensorProduct.mem_ker_iff C hd v w ew a
    rw [el] at key
    exact ⟨fun ⟨b, hb⟩ => key.2 ⟨b, hb.symm⟩, fun hh => by obtain ⟨b, hb⟩ := key.1 hh; exact ⟨b, hb.symm⟩⟩
  obtain ⟨lt, ne0⟩ := index_comap_lt_and_ne_zero H η₁.ker (completionNorm C.le hP) rng hle (fun e => ne (MonoidHom.ext fun a => by
    have : a ∈ η₁.ker := e ▸ Subgroup.mem_top a
    exact this)) (iH ▸ hn)
  have R := IH _ (iH ▸ lt) k' π' r ok.1 rc' ir' ss' F' P hP hl sp' (fun i => (ξ i).comp (completionNorm C.le hP))
    (fun i => (hc i).comp (LocalCoefficients.BaseChangeRankOne.continuous_nmP L)) sup' (fun i => small_up C.le hP (sm i)) (H.comap (completionNorm C.le hP))
    (oH.preimage (LocalCoefficients.BaseChangeRankOne.continuous_nmP L)) rfl ne0 (fun u hu hO i => hH _ hu (WeilDeligneTheory.F.mem_completionUnits_iff_ord.2
      ((AutomorphicTensorProduct.order_localNorm_eq_inertiaDegree_mul C.le v w ew u).trans (mul_eq_zero_of_right _ (WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hO)))) i)
  exact transfer C hd hP ir ξ H (fun a ha => (congrArg (fun f : BaseChangeAndInduction.Chr (ptV k v) => f a) el).trans (hle ha)) R.1 R.2
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.RankInductionImplications.ps_all (W : WeakGaloisRepresentationsOfCuspForms) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (ι : Ql l ≃+* ℂ) (hN : 0 < N) (n : ℕ) : PS ι N n :=
  Nat.strong_induction_on n fun n IH => (FurtherClosedImplications.GaloisRepImplications.RankInductionImplications.ps_step hGA1) W I F ι hN n IH
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.RankInductionImplications.ps_final (W : WeakGaloisRepresentationsOfCuspForms) (I : AutomorphicTensorProduct.In) (F : AutomorphicTensorProduct.Fl) (ι : Ql l ≃+* ℂ) (hN : 0 < N)
    {k : Fld} [NumberField k] [IsCMField k] {π : Cusp k (Fin N)} {r : Rep N (Ol l)} (uk : AutomorphicTensorProduct.IsUnramifiedCMField k) (rc : π.IsRegularAlgebraicConjSelfDual)
    (ir : IsRep (Gal k) r) (ss : IsSemisimpleOn₂ (Gal k) (gen r)) (hF : Fr ι k π r) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (sp : AutomorphicTensorProduct.Split (k := k) (pk k P hP).v) {ξ : Fin N → BaseChangeAndInduction.Chr (pk k P hP)} (hc : ∀ i, Continuous (ξ i))
    (hs : supp (cl (x := pk k P hP) (π.loc (pk k P hP).v)) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξ i))
    (hun : ∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu _ 1) :
    (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧ ∀ g : (pk k P hP).W,
      ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := by
  have un : π.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have sm := small_of_cuspidal_support I hN un hP hc hs hun
  have key : ∀ g : (pk k P hP).W, WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) g) ≠ 0 →
      (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal k, r g ^ e = 1) ∧
      ι (gen r g).val.trace = ∑ i, chQ (pk k P hP) (ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)) g := fun g hg => by
    obtain ⟨H, oH, iH, aH, uH⟩ := exists_H (weilReciprocityMap (pk k P hP) g) hg ξ hc
    have R := (FurtherClosedImplications.GaloisRepImplications.RankInductionImplications.ps_all hGA1) W I F ι hN H.index k π r uk rc ir ss hF P hP hl sp ξ hc hs sm H oH rfl iH uH
    exact ⟨R.1, R.2 g aH⟩
  let Φ : (pk k P hP).W := ⟨_, ClassFieldsTheory.D.phi_W _⟩
  have o1 : WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) Φ) = 1 := ClassFieldsTheory.D.order_localReciprocity_frobenius ClassFieldsTheory.classFieldTheory_of_reciprocity _
  refine ⟨(key Φ (by rw [o1]; exact one_ne_zero)).1, fun g => ?_⟩
  by_cases h0 : WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) g) = 0
  · let θ : Fin N → BaseChangeAndInduction.Chr (pk k P hP) := fun i => ξ i * BaseChangeAndInduction.nu _ ((1 - (N : ℂ)) / 2)
    have ch : ∀ i (w : (pk k P hP).W), chQ (pk k P hP) (θ i) w = (θ i (weilReciprocityMap (pk k P hP) w) : ℂ) :=
      fun i w => by rw [chQ, subgroupExtendByZero_coe]
    have R := rec0 (weilGroupComplexRep hP ι ir g) (weilGroupComplexRep hP ι ir Φ) ((weilGroupComplexRep hP ι ir).toHomUnits Φ).isUnit
      (fun i => (θ i (weilReciprocityMap (pk k P hP) Φ) : ℂ)) (fun i => (θ i (weilReciprocityMap (pk k P hP) g) : ℂ))
      (fun i => Units.ne_zero _) (fun m hm => by
        rw [← map_pow, ← map_mul, trace_rho hP ι ir]
        have od : WeilDeligneTheory.F.od (weilReciprocityMap (pk k P hP) (g * Φ ^ m)) ≠ 0 := by
          rw [map_mul, map_pow, WeilDeligneTheory.F.completion_ord_mul, h0, ← zpow_natCast, WeilDeligneTheory.F.completion_ord_zpow, o1]
          simpa using hm.ne'
        rw [(key _ od).2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ch i, map_mul, map_pow, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val])
    rw [← trace_rho hP ι ir, R]
    exact Finset.sum_congr rfl fun i _ => (ch i g).symm
  · exact (key g h0).2
end RankInductionImplications
end UnitaryTraceFormula
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.galoisPrincipalSeriesSplit_of : WeakGaloisRepresentationsOfCuspForms → GaloisPrincipalSeriesSplit :=
  fun W k _ _ p _ ι uk N π r hN rc ir ss fr P hP hl sp ξ hc hs hun =>
    (FurtherClosedImplications.GaloisRepImplications.RankInductionImplications.ps_final hGA1) W (ClosedImplications.AutomorphicImplications.Top.inn hGA1) AutomorphicTensorProduct.fl ι hN uk rc ir ss fr hP hl sp hc hs hun
end UnitaryTraceFormula
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped NumberField Classical
open NumberField Polynomial Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.ConjugateSelfDualSatake
variable {k : Fld} [NumberField k] [IsCMField k]
end UnitaryTraceFormula.ConjugateSelfDualSatake
namespace UnitaryTraceFormula
open ConjugateSelfDualSatake
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.conjugateSelfDualPolarisation_holds : ConjugateSelfDualPolarisation := fun k _ _ p _ ι N P r hN hP => by
  have I : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  have sph : ∀ᶠ w in cofinite, (P.loc w).Sph := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf P hN)
  refine ⟨sph, fun hR hss hF => ?_⟩
  have hS : (ovP k p ∪ ({w | ¬ (P.loc w).Sph} ∪
      {w | ¬ AutomorphicTensorProduct.sat (P.loc (cP w)) = (AutomorphicTensorProduct.sat (P.loc w)).map (·⁻¹)})).Finite :=
    (UnitarySimilitudeShimura.E.finite_over _ Fact.out).union ((Filter.eventually_cofinite.1 sph).union
      (Filter.eventually_cofinite.1 (sat_c I hN P hP)))
  refine conjSelfDual_of_satake_conjPlace_eq_inv ι hN hR hss (fun w => AutomorphicTensorProduct.sat (P.loc w)) hS (fun w hw => ?_) fun w v hw => ?_
  · by_contra h
    exact hw (.inr (.inr h))
  · refine hF w v (fun h => hw (.inl h)) ?_
    by_contra h
    exact hw (.inr (.inl h))
end UnitaryTraceFormula
end
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace ConjugateSelfDualLift
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {N : ℕ}
end ConjugateSelfDualLift
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct RamifiedTwistIsobaric ConjugateSelfDualLift
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.bCT : TotallyRealBaseChange₂ := by
  intro k k' _ _ tk ck s σ η C N P hN ra hd ⟨v, hs, x, hx, hne⟩
  have I : AutomorphicTensorProduct.In := (ClosedImplications.AutomorphicImplications.Top.inn hGA1)
  have O : TotallyRealFunctoriality.Open := (ClosedImplications.AutomorphicImplications.T.op hGA1)
  have un : P.Unitary := AutomorphicRepresentationsGL.sd_unit P hd
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inl tk) (Or.inr ck) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := ra
  refine ⟨(I.glob k _ P v hN).2.2.2.2.2.2.2.2.2.2.2.2, τ,
    ⟨⟨_, wt_lift (ClosedImplications.AutomorphicImplications.T.reRes hGA1) C.le hN un un' W' ha⟩, conjSelfDual_lift_of_selfDual I C.le hN un' W' hd⟩, fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inl tk) (Or.inr ck) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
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
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.galW_of (h : GaloisRepresentationsOfCuspForms) : WeakGaloisRepresentationsOfCuspForms := (aSM patching_holds qF (FurtherClosedImplications.GaloisRepImplications.bCQ hGA1) pLC (FurtherClosedImplications.GaloisRepImplications.conjugateSelfDualPolarisation_holds hGA1) h).2
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.galoisTotallyRealSelfDual_of (h : GaloisRepresentationsOfCuspForms) : GaloisTotallyRealSelfDual := totallyRealReduction_holds patching_holds qFT (FurtherClosedImplications.GaloisRepImplications.bCT hGA1) pLC (ClosedImplications.AutomorphicImplications.Top.inn hGA1).glob ((FurtherClosedImplications.GaloisRepImplications.galW_of hGA1) h)
end UnitaryTraceFormula
end
section
variable (hGA1 : _root_.UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
namespace UnitaryTraceFormula
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille (h : UnitOrbitalIntegralBasics) : ConjugatePlaceComponent := conjugatePlaceReduction_holds (in0 h) localTraceProperties_holds (ClosedImplications.AutomorphicImplications.Top.inn hGA1).glob
namespace DefiniteGroupConsequences
variable (h : UnitOrbitalIntegralBasics) (f : UnitaryFundamentalLemma) (c : RationalClassesInAdelicClass) (s : TwistedSpectralExpansion)
include h f c s
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.in1 : SpectralInputs := ⟨in0 h, hL0, transfer_properties, sEP, bOX, hCT, euler, localTraceProperties_holds, iND, pOS, fR0, gPK, gD, mu, unitaryEllipticCount_of_orbitalBasics h c, trans h f,
  hPK (in0 h) hL0 localTraceProperties_holds (ClosedImplications.AutomorphicImplications.Top.inn hGA1).smo (ClosedImplications.AutomorphicImplications.Top.inn hGA1).glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2 s, sYS (in0 h) hL0 sEP (twistedEllipticCount_of_orbitalBasics h), (FurtherClosedImplications.GaloisRepImplications.strongMultiplicityOneSplit_holds₂ hGA1), (FurtherClosedImplications.GaloisRepImplications.twistAux₂ hGA1),
  (ClosedImplications.AutomorphicImplications.Top.inn hGA1).glob, SimpleTraceFormula.supercuspidalCoefficients_holds⟩
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.key : Key := kEY ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.in1 hGA1) h f c s)
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.up : Up := uP ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.in1 hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.key hGA1) h f c s)
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.down : Down := descentOfInputs_holds ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.in1 hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.key hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.up hGA1) h f c s) (seed (in0 h))
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.ev2 : EvenRankOccurrence := eV2 ((FurtherClosedImplications.GaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille hGA1) h) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.in1 hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.key hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.up hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.down hGA1) h f c s) fRM (gp h)
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.galois_dual_and_conj : GaloisRepresentationsOfDefiniteForms ∧ GaloisRepresentationsOfCuspForms :=
  galoisDefiniteReduction_of_conjugatePlaceComponent ((FurtherClosedImplications.GaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille hGA1) h) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.in1 hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.up hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.down hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.ev2 hGA1) h f c s) (fs h) galoisLimitsAndTwists_holds (FurtherClosedImplications.GaloisRepImplications.galoisOddRankSupercuspidal_holds hGA1) galoisAlgebraicCharacter_holds mU2 eXC
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.galW : WeakGaloisRepresentationsOfCuspForms := (FurtherClosedImplications.GaloisRepImplications.galW_of hGA1) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.galois_dual_and_conj hGA1) h f c s).2
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.galoisTotallyRealSelfDual_holds : GaloisTotallyRealSelfDual := (FurtherClosedImplications.GaloisRepImplications.galoisTotallyRealSelfDual_of hGA1) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.galois_dual_and_conj hGA1) h f c s).2
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.upIrr : UpIrr := ascentIrreducibleReduction_of_conjugatePlaceComponent ((FurtherClosedImplications.GaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille hGA1) h) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.in1 hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.up hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.mem hGA1) (FurtherClosedImplications.GaloisRepImplications.strongMultiplicityOneSplit_holds₂ hGA1)) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.galW hGA1) h f c s) galoisAlgebraicCharacter_holds galoisLimitsAndTwists_holds
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.galoisPrincipalSeriesSplit_holds : GaloisPrincipalSeriesSplit := (FurtherClosedImplications.GaloisRepImplications.galoisPrincipalSeriesSplit_of hGA1) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.galW hGA1) h f c s)
include hGA1 in
theorem _root_.FurtherClosedImplications.GaloisRepImplications.AscentDescent.galDall : GaloisDefiniteAllForms := galoisDefiniteAllReduction_holds ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.in1 hGA1) h f c s) ((FurtherClosedImplications.GaloisRepImplications.conjugatePlaceComponent_of_fontaineLaffaille hGA1) h) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.up hGA1) h f c s) (fs h) ((FurtherClosedImplications.GaloisRepImplications.AscentDescent.galW hGA1) h f c s)
end DefiniteGroupConsequences
end UnitaryTraceFormula
end
