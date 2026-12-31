import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedInductionDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.EulerPolynomialCounts
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnramifiedSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Quartering
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.WeakInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.WeakTensorSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.Induction
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ArtinRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SplitMultiplicityOne
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
namespace SolubleTowers.UnramifiedCharacterCounts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem satake_trivialChar (v : AutomorphicTensorProduct.Pl K) : satI ({LocalBaseChange₃.trivialCuspForm K} : Isob K) v = {1} := by
  simp only [satI, Multiset.singleton_bind]; exact LocalBaseChange₃.satake_trivialCuspForm v
theorem support_trivialChar (v : AutomorphicTensorProduct.Pl K) : isobaricSupport ({LocalBaseChange₃.trivialCuspForm K} : Isob K) v = {ch 1} := by
  simp only [isobaricSupport, Multiset.singleton_bind]; rw [LocalBaseChange₃.localClass_trivial_character]; exact (cuspidal_charClass continuous_const).supp
theorem weakBaseChange_one (h : k ≤ K) : WBC h {LocalBaseChange₃.trivialCuspForm k} {LocalBaseChange₃.trivialCuspForm K} :=
  Eventually.of_forall fun w => by rw [satake_trivialChar, satake_trivialChar]; simp
theorem dualClass_trivialChar {x : Pt} : mirrorClass (ch (1 : Chr x)) = ch 1 := by
  rw [classDual_character]; congr 1
theorem support_dual_trivialChar (gl : Glob) (v : AutomorphicTensorProduct.Pl K) : isobaricSupport (dualI {LocalBaseChange₃.trivialCuspForm K}) v = {ch 1} := by
  rw [LocalBaseChange₃.isobaricSupport_isobaricDual_eq_map gl, support_trivialChar, Multiset.map_singleton, dualClass_trivialChar]
theorem cuspidal_trivialChar (x : Pt) : AllCuspidal ({ch 1} : Multiset (Cl x)) := fun a ha => by
  rw [Multiset.mem_singleton.1 ha]; exact cuspidal_charClass continuous_const
theorem cnt (I : AutomorphicTensorProduct.In) {h : k ≤ K} {B : Isob K} {A : Isob k} (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction h B A)
    (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : FF (isobaricSupport A v) {ch 1} s = ∑ w ∈ ov h v, FF (isobaricSupport B w) {ch 1} s := by
  have gl := I.glob
  have hD := ((I.wops k K h {LocalBaseChange₃.trivialCuspForm k} {LocalBaseChange₃.trivialCuspForm k} {LocalBaseChange₃.trivialCuspForm K} {LocalBaseChange₃.trivialCuspForm K}).2 (weakBaseChange_one h)).2.2.1
  obtain ⟨c, c0, hc⟩ := LocalBaseChange₃.pairs I.gammaComparisonOverExtensions₂ gl uB (LocalBaseChange₃.unit_dual LocalBaseChange₃.unitary_trivialCuspForm) uA (LocalBaseChange₃.unit_dual LocalBaseChange₃.unitary_trivialCuspForm) (LocalBaseChange₃.eu1 W hD)
  have e := hc v 1 continuous_const
  simp only [support_dual_trivialChar gl, Multiset.map_singleton, characterCompNorm_one, BaseChangeAndInduction.tw_one] at e
  have dA := divLoc _ (ψv v) (isobaricSupport A v) {ch 1} (WeilDeligneTheory.F.psi_good _) (LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl A v) (cuspidal_trivialChar _)
  have dB := fun w => divLoc _ (ψv w) (isobaricSupport B w) {ch 1} (WeilDeligneTheory.F.psi_good _) (LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl B w) (cuspidal_trivialChar _)
  refine congrFun (eq_of_sub_shift_eq_of_bounded_support (f := fun s => FF (isobaricSupport A v) {ch 1} s) (g := fun s => ∑ w ∈ ov h v, FF (isobaricSupport B w) {ch 1} s)
    dA.2.1 (TotallyRealFunctoriality.QuadraticStepLifting.bd_sum _ _ fun w _ => (dB w).2.1) fun s => ?_) s
  have o := e.order s
  rw [LocalBaseChange₃.meromorphicOrderAt_const_mul (meromorphic_gamM_of_cuspidal (WeilDeligneTheory.F.psi_good _) (LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl A v) (cuspidal_trivialChar _)) (c0 v) s, dA.1 s,
    TotallyRealFunctoriality.QuadraticStepLifting.ord_prod _ _ (fun w s => (FF (isobaricSupport B w) {ch 1} s : ℤ) - (FF (isobaricSupport B w) {ch 1} (s - 1) : ℤ))
      (fun w _ => meromorphic_gamM_of_cuspidal (WeilDeligneTheory.F.psi_good _) (LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl B w) (cuspidal_trivialChar _)) (fun w _ s => (dB w).1 s) s] at o
  have o' : ∑ w ∈ ov h v, ((FF (isobaricSupport B w) {ch 1} s : ℤ) - (FF (isobaricSupport B w) {ch 1} (s - 1) : ℤ)) =
      (FF (isobaricSupport A v) {ch 1} s : ℤ) - (FF (isobaricSupport A v) {ch 1} (s - 1) : ℤ) := by exact_mod_cast o
  rw [Finset.sum_sub_distrib] at o'
  push_cast
  linarith
theorem FF_trivial_eq_count_character {x : Pt} (S : Multiset (Cl x)) (s : ℂ) : FF S {ch 1} s = S.count (ch (nu x (-s))) := by
  rw [FF, Multiset.map_singleton, dualClass_trivialChar, classScalarProduct_comm, scalarProduct_singleton_left,
    ← Multiset.count_map_eq_count' _ _ (tw_inj (nu x s)) (ch (nu x (-s))), twist_charClass, ← nu_add, add_neg_cancel, BaseChangeAndInduction.nu_zero]
theorem count_unramified_support_weakInduction (I : AutomorphicTensorProduct.In) {h : k ≤ K} {B : Isob K} {A : Isob k} (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction h B A)
    (v : AutomorphicTensorProduct.Pl k) (t : ℂ) : (isobaricSupport A v).count (ch (nu _ t)) = ∑ w ∈ ov h v, (isobaricSupport B w).count (ch (nu _ t)) := by
  have := cnt I uB uA W v (-t)
  simpa only [FF_trivial_eq_count_character, neg_neg] using this
end SolubleTowers.UnramifiedCharacterCounts
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
namespace SolubleTowers.UnramifiedCharacterCounts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem unramifiedChar_eq_iff_cpow_eq {x : Pt} (t z : ℂ) : ch (nu x t) = ch (nu x z) ↔ (SymplecticTransfer.qv x.v : ℂ) ^ (-t) = (SymplecticTransfer.qv x.v : ℂ) ^ (-z) :=
  ⟨fun e => TwistActionPoleCount.residueCard_cpow_eq_of_char_eq e, fun e => congrArg ch (SupportCharacterSeparation.nu_eq e)⟩
theorem cnt_map {x : Pt} (Y : Multiset ℂ) (t : ℂ) : (Y.map fun z => ch (nu x z)).count (ch (nu x t)) =
    Multiset.card (Y.filter fun z => (SymplecticTransfer.qv x.v : ℂ) ^ (-t) = (SymplecticTransfer.qv x.v : ℂ) ^ (-z)) := by
  rw [Multiset.count_map]
  congr 1
  exact Multiset.filter_congr fun z _ => unramifiedChar_eq_iff_cpow_eq t z
theorem fill {x : Pt} (S : Multiset (Cl x)) (Y : Multiset ℂ) (hp : ∀ a ∈ S, 0 < dm a)
    (hc : ∀ t, S.count (ch (nu x t)) = (Y.map fun z => ch (nu x z)).count (ch (nu x t)))
    (hr : rk S = Multiset.card Y) : S = Y.map fun z => ch (nu x z) := by
  have le : (Y.map fun z => ch (nu x z)) ≤ S := Multiset.le_iff_count.2 fun d => by
    by_cases m : d ∈ Y.map fun z => ch (nu x z)
    · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
      exact (hc z).ge
    · simp [Multiset.count_eq_zero_of_notMem m]
  obtain ⟨R, eR⟩ := Multiset.le_iff_exists_add.1 le
  have r1 : rk (Y.map fun z => ch (nu x z)) = Multiset.card Y := Ai.rk_chars Y _ fun z => nu_cont z
  have r6 : rk S = rk (Y.map fun z => ch (nu x z)) + rk R := by rw [eR]; simp [rk]
  have r7 : rk R = 0 := by omega
  have r8 : R = 0 := Multiset.eq_zero_of_forall_notMem fun c m => by
    have h1 : 0 < dm c := hp c (eR ▸ Multiset.mem_add.2 (Or.inr m))
    have h2 : dm c ≤ rk R := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem dm m)
    omega
  rw [eR, r8, add_zero]
theorem root_cnt {ζ : ℂ} {f : ℕ} (hζ : IsPrimitiveRoot ζ f) (f0 : 0 < f) {α β : ℂ} (a0 : α ≠ 0) :
    Multiset.card ((Finset.range f).val.filter fun j => β = α * ζ ^ j) = if β ^ f = α ^ f then 1 else 0 := by
  have e0 : Multiset.card ((Finset.range f).val.filter fun j => β = α * ζ ^ j) =
      ((Finset.range f).filter fun j => β = α * ζ ^ j).card := rfl
  rw [e0]
  split_ifs with e
  · have h1 : (β / α) ^ f = 1 := by rw [div_pow, e, div_self (pow_ne_zero _ a0)]
    haveI : NeZero f := ⟨f0.ne'⟩
    obtain ⟨i, hi, hz⟩ := hζ.eq_pow_of_pow_eq_one h1
    refine Finset.card_eq_one.2 ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, ej⟩
      refine hζ.pow_inj hj hi ?_
      rw [hz, ej, mul_div_cancel_left₀ _ a0]
    · rintro rfl
      exact ⟨hi, by rw [hz, mul_div_cancel₀ _ a0]⟩
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j hj ej => e ?_)
    rw [ej, mul_pow, ← pow_mul, mul_comm j, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
def dw (h : k ≤ K) (w : AutomorphicTensorProduct.Pl K) (Z : Multiset ℂ) : Multiset ℂ :=
  Z.bind fun z => (Finset.range (fd h w)).val.map fun j => z + CMBaseChange.sh (und h w) (fd h w) j
theorem dw1 (h : k ≤ K) (w : AutomorphicTensorProduct.Pl K) (z t : ℂ) :
    (((Finset.range (fd h w)).val.map fun j => z + CMBaseChange.sh (und h w) (fd h w) j).map fun z => ch (nu (ptV k (und h w)) z)).count
      (ch (nu _ t)) = if ch (nu (ptV K w) t) = ch (nu (ptV K w) z) then 1 else 0 := by
  have f0 := BaseChangeAndInduction.fd_pos h w
  have hq := SymplecticTransfer.residueCard_pos₃ (und h w)
  rw [cnt_map, Multiset.filter_map, Multiset.card_map]
  have hp := CMBaseChange.isPrimitiveRoot_cpow_neg_unramifiedShift (und h w) f0
  have a0 : (SymplecticTransfer.qv (und h w) : ℂ) ^ (-z) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne')]; exact Complex.exp_ne_zero _
  have e1 := root_cnt (β := (SymplecticTransfer.qv (und h w) : ℂ) ^ (-t)) hp f0 a0
  have e2 : ((Finset.range (fd h w)).val.filter ((fun z => (SymplecticTransfer.qv (ptV k (und h w)).v : ℂ) ^ (-t) = (SymplecticTransfer.qv (ptV k (und h w)).v : ℂ) ^ (-z)) ∘
      fun j => z + CMBaseChange.sh (und h w) (fd h w) j)) = (Finset.range (fd h w)).val.filter fun j => (SymplecticTransfer.qv (und h w) : ℂ) ^ (-t) =
        (SymplecticTransfer.qv (und h w) : ℂ) ^ (-z) * ((SymplecticTransfer.qv (und h w) : ℂ) ^ (-CMBaseChange.sh (und h w) (fd h w) 1)) ^ j :=
    Multiset.filter_congr fun j _ => by
      simp only [Function.comp_apply]
      rw [CMBaseChange.unramifiedShift_eq_mul_one]
      have e3 := Ai.cpow_neg_add_nat (SymplecticTransfer.qv (und h w)) hq z (CMBaseChange.sh (und h w) (fd h w) 1) j
      show (SymplecticTransfer.qv (und h w) : ℂ) ^ (-t) = (SymplecticTransfer.qv (und h w) : ℂ) ^ (-(z + j * CMBaseChange.sh (und h w) (fd h w) 1)) ↔ _
      rw [e3]
  rw [e2, e1]
  refine if_congr ?_ rfl rfl
  rw [unramifiedChar_eq_iff_cpow_eq]
  show _ ↔ (SymplecticTransfer.qv w : ℂ) ^ (-t) = (SymplecticTransfer.qv w : ℂ) ^ (-z)
  rw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, UnitarityOfLifts.cpow_pow _ hq, UnitarityOfLifts.cpow_pow _ hq]
theorem count_dw_und_eq_count (h : k ≤ K) (w : AutomorphicTensorProduct.Pl K) (Z : Multiset ℂ) (t : ℂ) :
    ((dw h w Z).map fun z => ch (nu (ptV k (und h w)) z)).count (ch (nu _ t)) =
      (Z.map fun z => ch (nu (ptV K w) z)).count (ch (nu _ t)) := by
  induction Z using Multiset.induction_on with
  | empty => simp [dw]
  | cons z Z ih =>
    rw [dw, Multiset.cons_bind, Multiset.map_add, Multiset.count_add, dw1, ← dw, ih, Multiset.map_cons,
      Multiset.count_cons, add_comm]
end SolubleTowers.UnramifiedCharacterCounts
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
namespace SolubleTowers.UnramifiedCharacterCounts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem count_dw_eq_count_of_und_eq {h : k ≤ K} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K} (e : und h w = v) (Z : Multiset ℂ) (t : ℂ) :
    ((dw h w Z).map fun z => ch (nu (ptV k v) z)).count (ch (nu _ t)) =
      (Z.map fun z => ch (nu (ptV K w) z)).count (ch (nu _ t)) := by
  subst e; exact count_dw_und_eq_count h w Z t
theorem card_descendExponents (h : k ≤ K) (w : AutomorphicTensorProduct.Pl K) (Z : Multiset ℂ) : Multiset.card (dw h w Z) = fd h w * Multiset.card Z := by
  simp [dw, Multiset.card_bind, mul_comm]
theorem exists_re_eq_of_mem_dw {h : k ≤ K} {w : AutomorphicTensorProduct.Pl K} {Z : Multiset ℂ} {y : ℂ} (hy : y ∈ dw h w Z) : ∃ z ∈ Z, y.re = z.re := by
  obtain ⟨z, hz, hy⟩ := Multiset.mem_bind.1 hy
  obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hy
  exact ⟨z, hz, by rw [Complex.add_re, CMBaseChange.unramifiedShift_re, add_zero]⟩
theorem eulP_dw_eq_expand {h : k ≤ K} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K} (e : und h w = v) (Z : Multiset ℂ) :
    eulerPolynomial₂ ((dw h w Z).map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) =
      Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (Z.map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z))) := by
  subst e
  rw [dw, Multiset.map_bind, Ai.eulerPoly_bind₂, eulerPolynomial₂, map_multiset_prod]
  simp only [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  exact CMBaseChange.eulerPolynomial_shifted_exponent_eq_expand h w z
theorem wXa (I : AutomorphicTensorProduct.In) : WXa := by
  intro k K _ _ h B A v uB uA W hU hs
  have gl := I.glob
  have H : ∀ w : AutomorphicTensorProduct.Pl K, ∃ Z : Multiset ℂ, und h w = v → isobaricSupport B w = Z.map (fun z => ch (nu (ptV K w) z)) ∧
      satI B w = Z.map (fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z)) ∧ ∀ z ∈ Z, |z.re| < 1 / 2 := fun w => by
    by_cases e : und h w = v
    · obtain ⟨Z, a, b, c⟩ := TwistActionPoleCount.exps gl I.exp uB w (hs w e)
      exact ⟨Z, fun _ => ⟨a, b, c⟩⟩
    · exact ⟨0, fun e' => absurd e' e⟩
  choose Zf hZ using H
  have hcard : ∀ w, und h w = v → Multiset.card (Zf w) = rank B := fun w e => by
    have r := AutomorphicTensorProduct.rk_isobaricSupport B w
    rwa [(hZ w e).1, Ai.rk_chars _ _ fun z => nu_cont z] at r
  set Y : Multiset ℂ := ∑ w ∈ ov h v, dw h w (Zf w) with hY
  have cY : ∀ t, (Y.map fun z => ch (nu (ptV k v) z)).count (ch (nu _ t)) =
      ∑ w ∈ ov h v, (isobaricSupport B w).count (ch (nu _ t)) := fun t => by
    rw [hY, Ai.multiset_map_finset_sum₆, Multiset.count_sum']
    refine Finset.sum_congr rfl fun w hw => ?_
    have e := BaseChangeAndInduction.mem_placesOver₆.1 hw
    rw [count_dw_eq_count_of_und_eq e, (hZ w e).1]
  have hr : rk (isobaricSupport A v) = Multiset.card Y := by
    rw [AutomorphicTensorProduct.rk_isobaricSupport, ((I.wops k K h A A B B).1 W).2.1, ← CMBaseChange.sum_inertiaDeg_eq_relfinrank h hU, hY, Multiset.card_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [card_descendExponents, hcard w (BaseChangeAndInduction.mem_placesOver₆.1 hw), mul_comm]
  have e := fill (isobaricSupport A v) Y (fun a ha => (LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl A v a ha).pos)
    (fun t => by rw [cY, count_unramified_support_weakInduction I uB uA W v t]) hr
  have hb : ∀ z ∈ Y, |z.re| < 1 / 2 := fun y hy => by
    obtain ⟨w, hw, hy⟩ := Ai.mem_fsum' hy
    obtain ⟨z, hz, e'⟩ := exists_re_eq_of_mem_dw hy
    rw [e']; exact (hZ w (BaseChangeAndInduction.mem_placesOver₆.1 hw)).2.2 z hz
  obtain ⟨s1, s2⟩ := TwistActionPoleCount.sph_of gl v Y hb e
  refine ⟨s1, ?_⟩
  rw [s2, hY, Ai.multiset_map_finset_sum₆, Ai.eulerPoly_sum₂, CMBaseChange.inducedEulerFactor]
  refine Finset.prod_congr rfl fun w hw => ?_
  have e' := BaseChangeAndInduction.mem_placesOver₆.1 hw
  rw [eulP_dw_eq_expand e', (hZ w e').2.1]
end SolubleTowers.UnramifiedCharacterCounts
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
namespace SolubleTowers.UnramifiedCharacterCounts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem hasTensorProducts_conjPlace_equiv (σ : k' ≃+* k') (x : AutomorphicTensorProduct.Pl k') :
    AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (show (ptV k' (plE σ x)).K ≃+* (ptV k' x).K from completionTransportEquiv σ x) :=
  ⟨norm_completionTransportEquiv x, (Over.residue_card_eq_of_over (over_placeTransport σ x)).symm⟩
theorem cnt_step (gl : Glob) {A' : Isob k'} (hσ : cjI σ A' = A') (u : AutomorphicTensorProduct.Pl k') (t : ℂ) :
    (isobaricSupport A' (below σ.toRingHom u)).count (ch (nu _ t)) = (isobaricSupport A' u).count (ch (nu _ t)) := by
  rw [BaseChangeAndInduction.TwistActionPoleCount.below_eq_placeEquiv₂]
  let c : (ptV k' (plE σ u)).K ≃+* (ptV k' u).K := completionTransportEquiv σ u
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := hasTensorProducts_conjPlace_equiv σ u
  have e : isobaricSupport A' (plE σ u) = (isobaricSupport A' u).map (pull c.toRingHom) := by
    have e := TotallyRealFunctoriality.cuspidalSupport_conj gl σ A' u
    rwa [hσ] at e
  have e2 : ch (nu (ptV k' (plE σ u)) t) = pull c.toRingHom (ch (nu (ptV k' u) t)) := by rw [pull_character_class, nu_pull tp]
  rw [e, e2]
  exact Multiset.count_map_eq_count' _ _ (pull_inj c) _
theorem sup_step (gl : Glob) {A' : Isob k'} (hσ : cjI σ A' = A') (u : AutomorphicTensorProduct.Pl k') (Z : Multiset ℂ)
    (h : isobaricSupport A' u = Z.map fun z => ch (nu (ptV k' u) z)) :
    isobaricSupport A' (below σ.toRingHom u) = Z.map fun z => ch (nu _ z) := by
  rw [BaseChangeAndInduction.TwistActionPoleCount.below_eq_placeEquiv₂]
  let c : (ptV k' (plE σ u)).K ≃+* (ptV k' u).K := completionTransportEquiv σ u
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := hasTensorProducts_conjPlace_equiv σ u
  have e : isobaricSupport A' (plE σ u) = (isobaricSupport A' u).map (pull c.toRingHom) := by
    have e := TotallyRealFunctoriality.cuspidalSupport_conj gl σ A' u
    rwa [hσ] at e
  rw [e, h, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [pull_character_class, nu_pull tp]
theorem below_succ (σ : k' ≃+* k') (j : ℕ) (w : AutomorphicTensorProduct.Pl k') :
    below (σ ^ (j + 1)).toRingHom w = below σ.toRingHom (below (σ ^ j).toRingHom w) := by
  rw [← BaseChangeAndInduction.below_comp]
  congr 1
theorem below_zero (σ : k' ≃+* k') (w : AutomorphicTensorProduct.Pl k') : below (σ ^ 0).toRingHom w = w := by
  rw [pow_zero]; exact UnitarityOfLifts.below_id' w
theorem cnt_pow (gl : Glob) {A' : Isob k'} (hσ : cjI σ A' = A') (w : AutomorphicTensorProduct.Pl k') (t : ℂ) (j : ℕ) :
    (isobaricSupport A' (below (σ ^ j).toRingHom w)).count (ch (nu _ t)) = (isobaricSupport A' w).count (ch (nu _ t)) := by
  induction j with
  | zero =>
    rw [below_zero]
  | succ j ih => rw [below_succ, cnt_step gl hσ, ih]
theorem sup_pow (gl : Glob) {A' : Isob k'} (hσ : cjI σ A' = A') (w : AutomorphicTensorProduct.Pl k') (Z : Multiset ℂ)
    (h : isobaricSupport A' w = Z.map fun z => ch (nu (ptV k' w) z)) (j : ℕ) :
    isobaricSupport A' (below (σ ^ j).toRingHom w) = Z.map fun z => ch (nu _ z) := by
  induction j with
  | zero =>
    rw [below_zero]; exact h
  | succ j ih => rw [below_succ]; exact sup_step gl hσ _ Z ih
variable (I : AutomorphicTensorProduct.In) (C : CycExt k k' d s σ η) (hd : d.Prime)
include I C hd
theorem support_baseChange_of_unramified {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC C.le A A') (w : AutomorphicTensorProduct.Pl k')
    (Z : Multiset ℂ) (hZ : isobaricSupport A (und C.le w) = Z.map fun z => ch (nu (ptV k (und C.le w)) z)) :
    isobaricSupport A' w = Z.map fun z => ch (nu (ptV k' w) z) := by
  have gl := I.glob
  have hPl := AutomorphicTensorProduct.places
  by_cases hsp : SplitIn C.le (und C.le w)
  · obtain ⟨hσ, -, -, -, hI⟩ := (I.p1 k k' d s σ η C hd A A A' A' uA uA uA' uA').1 W
    have uO : AutomorphicTensorProduct.Unit (twistOrbitSum η d A) := LocalBaseChange₃.unitary_twistOrbit₂ gl (LocalBaseChange₃.isUnitaryHeckeCharacter_of_cyclic C hd.ne_zero) d uA
    have hf : fd C.le w = 1 := fd_split hPl C hd rfl hsp
    have hq : SymplecticTransfer.qv w = SymplecticTransfer.qv (und C.le w) := by rw [qv_eq_qv_placeUnder_pow_residueDegree C.le w, hf, pow_one]
    refine fill _ Z (fun a ha => (LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl A' w a ha).pos) (fun t => ?_) ?_
    · have c1 := count_unramified_support_weakInduction I uA' uO hI (und C.le w) t
      obtain ⟨e, i⟩ := UnitarityOfLifts.orbit_split C hd _ hsp w (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
      have c2 : ∑ w' ∈ ov C.le (und C.le w), (isobaricSupport A' w').count (ch (nu (ptV k' w') t)) = d * (isobaricSupport A' w).count (ch (nu _ t)) := by
        rw [← e, Finset.sum_image i]
        rw [Finset.sum_congr rfl fun j _ => cnt_pow gl hσ w t j]
        simp
      have c3 : (isobaricSupport (twistOrbitSum η d A) (und C.le w)).count (ch (nu _ t)) = d * (isobaricSupport A (und C.le w)).count (ch (nu _ t)) := by
        have e1 : ∀ j : ℕ, (isobaricSupport A (und C.le w)).map (tw (lch η (und C.le w) ^ j)) = isobaricSupport A (und C.le w) := fun j => by
          have e2 : (lch η (und C.le w) ^ j : Chr (ptV k (und C.le w))) = 1 := by
            rw [(splitIn_iff hPl C hd _).1 hsp]; exact @one_pow (Chr (ptV k (und C.le w))) _ j
          rw [e2, funext BaseChangeAndInduction.tw_one, Multiset.map_id']
        rw [LocalBaseChange₃.isobaricSupport_twistOrbit_eq_sum gl, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_const, Finset.card_range, Multiset.count_nsmul]
      rw [c2, c3] at c1
      have c4 := Nat.eq_of_mul_eq_mul_left hd.pos c1
      rw [← c4, hZ, cnt_map, cnt_map]
      show _ = Multiset.card (Z.filter fun z => (SymplecticTransfer.qv w : ℂ) ^ (-t) = (SymplecticTransfer.qv w : ℂ) ^ (-z))
      rw [hq]
      rfl
    · have r := AutomorphicTensorProduct.rk_isobaricSupport A (und C.le w)
      rw [hZ, Ai.rk_chars _ _ fun z => nu_cont z] at r
      rw [AutomorphicTensorProduct.rk_isobaricSupport, ((I.wops k k' C.le A A A' A').2 W).2.1 , r]
  · obtain ⟨w1, hw1⟩ := (not_splitIn_iff_placesOver_eq_singleton hPl C hd _).1 hsp
    have : w = w1 := Finset.mem_singleton.1 (hw1 ▸ BaseChangeAndInduction.mem_placesOver₆.2 rfl)
    subst this
    obtain ⟨X, hXc, hX1, hX2⟩ := ((I.locN k k' d s σ η C hd _ w hw1).1 A A' uA uA' W).1 fun a ha => by
      rw [hZ] at ha; obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha; exact dim_charClass (nu_cont z)
    have hX : X = Z.map (nu (ptV k (und C.le w))) :=
      Multiset.map_injective charClass_injective (by rw [← hX1, hZ, Multiset.map_map]; rfl)
    rw [hX2, hX, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; rw [characterCompNorm_nu rfl]
end SolubleTowers.UnramifiedCharacterCounts
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
namespace SolubleTowers.UnramifiedCharacterCounts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
theorem sph_orb {k : Fld} [NumberField k] {d : ℕ} (d0 : 0 < d) {η : Hecke k} {A : Isob k} {v : AutomorphicTensorProduct.Pl k}
    (h : SphI (twistOrbitSum η d A) v) : SphI A v := fun π hπ => by
  have m : π ∈ twistOrbitSum η d A := Multiset.mem_sum.2 ⟨0, Finset.mem_range.2 d0, by
    refine Multiset.mem_map.2 ⟨π, hπ, ?_⟩
    rw [TwistActionPoleCount.tw_pow_zero]
    rfl⟩
  exact h π m
theorem wXb (I : AutomorphicTensorProduct.In) : WXb := by
  intro k k' _ _ d s σ η C hd A A' w uA uA' W
  have gl := I.glob
  have hPl := AutomorphicTensorProduct.places
  refine ⟨fun hs => ?_, fun hU hs' => ?_⟩
  · obtain ⟨Z, hZs, hZt, hZb⟩ := TwistActionPoleCount.exps gl I.exp uA _ hs
    obtain ⟨sph, sat⟩ := TwistActionPoleCount.sph_of gl w Z hZb (support_baseChange_of_unramified I C hd uA uA' W w Z hZs)
    refine ⟨sph, ?_⟩
    rw [sat, hZt, Multiset.map_map, qv_eq_qv_placeUnder_pow_residueDegree C.le w]
    exact Multiset.map_congr rfl fun z _ => UnitarityOfLifts.cpow_pow _ (by linarith [SymplecticTransfer.one_lt_residueCard₇ (und C.le w)]) _ z
  · obtain ⟨Z', hZs, -, hZb⟩ := TwistActionPoleCount.exps gl I.exp uA' w hs'
    obtain ⟨hσ, -, -, -, hI⟩ := (I.p1 k k' d s σ η C hd A A A' A' uA uA uA' uA').1 W
    have uO : AutomorphicTensorProduct.Unit (twistOrbitSum η d A) := LocalBaseChange₃.unitary_twistOrbit₂ gl (LocalBaseChange₃.isUnitaryHeckeCharacter_of_cyclic C hd.ne_zero) d uA
    refine sph_orb hd.pos ((wXa I k k' C.le A' (twistOrbitSum η d A) (und C.le w) uA' uO hI hU fun w' e => ?_).1)
    by_cases hsp : SplitIn C.le (und C.le w)
    · obtain ⟨e1, -⟩ := UnitarityOfLifts.orbit_split C hd _ hsp w (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
      have m : w' ∈ (Finset.range d).image fun j => below (σ ^ j).toRingHom w := e1 ▸ BaseChangeAndInduction.mem_placesOver₆.2 e
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 m
      exact (TwistActionPoleCount.sph_of gl _ Z' hZb (sup_pow gl hσ w Z' hZs j)).1
    · obtain ⟨w1, hw1⟩ := (not_splitIn_iff_placesOver_eq_singleton hPl C hd _).1 hsp
      have a1 : w = w1 := Finset.mem_singleton.1 (hw1 ▸ BaseChangeAndInduction.mem_placesOver₆.2 rfl)
      have a2 : w' = w1 := Finset.mem_singleton.1 (hw1 ▸ BaseChangeAndInduction.mem_placesOver₆.2 e)
      rw [a2, ← a1]; exact hs'
theorem sph_ae (gl : Glob) {k : Fld} [NumberField k] (A : Isob k) : ∀ᶠ v in cofinite, SphI A v := by
  have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph gl π
  exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
theorem rank_weakTensor₂ (I : AutomorphicTensorProduct.In) {k : Fld} [NumberField k] {X Z B : Isob k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (uB : AutomorphicTensorProduct.Unit B)
    (W : IsWeakTensorProduct₂ X Z B) : rank B = rank X * rank Z := by
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨u, e, h1, h2, h3⟩ := (W.and ((sph_ae I.glob X).and ((sph_ae I.glob Z).and (sph_ae I.glob B)))).exists
  rw [← TotallyRealFunctoriality.QuadraticStepLifting.card_satake_eq_rank₂ I uB h3, e, ← TotallyRealFunctoriality.QuadraticStepLifting.card_satake_eq_rank₂ I uX h1, ← TotallyRealFunctoriality.QuadraticStepLifting.card_satake_eq_rank₂ I uZ h2]
  simp [tens, Multiset.card_bind]
theorem re0 {q : ℝ} (hq : 1 < q) {z : ℂ} (h : ‖(q : ℂ) ^ (-z)‖ = 1) : z.re = 0 := by
  have q0 : 0 < q := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.neg_re] at h
  have l := congrArg Real.log h
  rw [Real.log_rpow q0, Real.log_one] at l
  have := Real.log_pos hq
  rcases mul_eq_zero.1 l with e | e
  · linarith
  · linarith
theorem wXt (I : AutomorphicTensorProduct.In) : WXt := by
  intro k _ X Z B v uX uZ uB W hT hZ
  have gl := I.glob
  obtain ⟨ZX, a1, a2, a3⟩ := TwistActionPoleCount.exps gl I.exp uX v hT.1
  obtain ⟨ZZ, b1, b2, b3⟩ := TwistActionPoleCount.exps gl I.exp uZ v hZ
  have hre : ∀ z ∈ ZX, z.re = 0 := fun z hz =>
    re0 (SymplecticTransfer.one_lt_residueCard₇ v) (hT.2 _ (by rw [a2]; exact Multiset.mem_map_of_mem _ hz))
  have e := PolarisedDeformation.kd2.sup I.lemG I.chSupp gl uX uZ uB W (rank_weakTensor₂ I uX uZ uB W) v (P := ZX.map (nu _)) (Q := ZZ.map (nu _))
    (PolarisedDeformation.kd2.nu_cont' ZX) (PolarisedDeformation.kd2.nu_cont' ZZ) (by rw [PolarisedDeformation.kd2.map_nu, a1]) (by rw [PolarisedDeformation.kd2.map_nu, b1])
  rw [PolarisedDeformation.kd2.charProducts_normPower] at e
  obtain ⟨s1, s2⟩ := TwistActionPoleCount.sph_of gl v _ (fun y hy => by
    obtain ⟨a, ha, hy⟩ := Multiset.mem_bind.1 hy
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hy
    rw [Complex.add_re, hre a ha, zero_add]; exact b3 b hb) e
  refine ⟨s1, ?_⟩
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  rw [s2, a2, b2, tens, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun a _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun b _ => ?_
  simp only [Function.comp_apply]
  rw [neg_add, Complex.cpow_add _ _ q0]
end SolubleTowers.UnramifiedCharacterCounts
end
end
section
namespace SolubleTowers
theorem wXa (I : AutomorphicTensorProduct.In) : WXa := UnramifiedCharacterCounts.wXa I
theorem wXb (I : AutomorphicTensorProduct.In) : WXb := UnramifiedCharacterCounts.wXb I
theorem wXt (I : AutomorphicTensorProduct.In) : WXt := UnramifiedCharacterCounts.wXt I
end SolubleTowers
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
namespace LevelTensorInnerProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver RR)
open LocalLanglandsCorrespondence.pg (qe prod_toType tens_psum)
open BaseChangeAndInduction.UnitarityOfLifts (D isobaricPairFamily prod_eulerFactor_isobaricPairFamily_refl card_pole_dual_eq_isobaricInner unit_D isobaricSatake_map_dual)
open CMBaseChange (dualPairFamily heckeCharPoleCount sum_map_conj_pow_eq_sum_zpow_neg card_filter_sum_elim card_filter_pole_eq_polePairCount)
variable {k : Fld} [NumberField k]
theorem level {n : ℕ} (ρ : Gal k →* Mat n ℂ) (h : HasFiniteLevel₅ ρ) : ∃ L : Fld, FiniteDimensional ℚ L ∧ GalOver k L ∧
    ∀ g : Gal k, (g : G) ∈ Gal L → ρ g = 1 := by
  obtain ⟨N, fN, t⟩ := h
  obtain ⟨L, fL, le, st, -⟩ := CMBaseChange.exists_normalClosure_rat (k ⊔ N)
  refine ⟨L, fL, ⟨le_sup_left.trans le, fun g _ h hh => mem_Gal.2 fun x hx => ?_⟩, fun g hg => t g (Gal_anti (le_sup_right.trans le) hg)⟩
  have e := mem_Gal.1 hh (g⁻¹ x) (st _ x hx)
  show g (h (g⁻¹ x)) = x
  rw [e]
  show (g * g⁻¹) x = x
  simp
theorem tens (I : In) {S S' : Isob k} {Θ Θ' : Ideal Zb → G → ℂ} {Dp Dm : Multiset (UnitaryHeckeCharacterOver k)} (R : LocalLanglandsCorrespondence.Real S Θ) (R' : LocalLanglandsCorrespondence.Real S' Θ')
    (e : ∀ P hP, ∀ g ∈ (PolarisedDeformation.pt k P hP).W, RR Dp P g - RR Dm P g = (Θ P g - Θ' P g) * (Θ P g⁻¹ - Θ' P g⁻¹)) :
    ∀ᶠ v in cofinite, (∀ a ∈ satI S v, ‖a‖ = 1) → (∀ a ∈ satI S' v, ‖a‖ = 1) → ∃ t t' : Multiset ℂ,
      eulerPolynomial₂ t = (Dp.map fun c => (qe c).eul v).prod ∧ eulerPolynomial₂ t' = (Dm.map fun c => (qe c).eul v).prod ∧
      tens (satI S v) ((satI S v).map (starRingEnd ℂ)) + tens (satI S' v) ((satI S' v).map (starRingEnd ℂ)) + t' =
      tens (satI S v) ((satI S' v).map (starRingEnd ℂ)) + tens (satI S' v) ((satI S v).map (starRingEnd ℂ)) + t := by
  obtain ⟨-, B, hB⟩ := R
  obtain ⟨-, B', hB'⟩ := R'
  obtain ⟨B₀, hB₀⟩ := LocalLanglandsCorrespondence.pg.ex_t I LocalLanglandsCorrespondence.M.me Dp
  obtain ⟨B₁, hB₁⟩ := LocalLanglandsCorrespondence.pg.ex_t I LocalLanglandsCorrespondence.M.me Dm
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := B ∪ B' ∪ B₀ ∪ B₁) fun P hP o n1 n2 => ?_
  have o1 : Off B P := fun p m => o p (by simp [m])
  have o2 : Off B' P := fun p m => o p (by simp [m])
  have o3 : Off B₀ P := fun p m => o p (by simp [m])
  have o4 : Off B₁ P := fun p m => o p (by simp [m])
  obtain ⟨t, te, tg⟩ := hB₀ P hP o3
  obtain ⟨t', te', tg'⟩ := hB₁ P hP o4
  refine ⟨t, t', te, te', AutomorphicRepresentationsGL.psum_inj fun m => ?_⟩
  have := hP
  obtain ⟨g, hg⟩ := ClassFieldsTheory.K.ex_deg k P (-(m : ℤ))
  have gW : (g : G) ∈ (PolarisedDeformation.pt k P hP).W := (LocalCoefficients.Loc.WeilGroupRankOne.weil.mem (PolarisedDeformation.pt k P hP) g).2 ⟨_, hg⟩
  have dg : deg k P g = -(m : ℤ) := LocalCoefficients.Loc.WeilGroupRankOne.weil.uniq (PolarisedDeformation.pt k P hP) g _ hg
  have gW' : (g : G)⁻¹ ∈ (PolarisedDeformation.pt k P hP).W := inv_mem gW
  have dg' : deg k P (g : G)⁻¹ = (m : ℤ) := by rw [LocalLanglandsCorrespondence.pg.deg_inv hP gW, dg, neg_neg]
  have a₁ := tg g gW
  have a₂ := tg' g gW
  have b₁ := hB P hP o1 g gW
  have b₂ := hB' P hP o2 g gW
  have c₁ := hB P hP o1 _ gW'
  have c₂ := hB' P hP o2 _ gW'
  have e₀ := e P hP g gW
  rw [dg] at a₁ a₂ b₁ b₂
  rw [dg'] at c₁ c₂
  simp only [neg_neg, zpow_natCast] at a₁ a₂ b₁ b₂
  simp only [Multiset.map_add, Multiset.sum_add, tens_psum, sum_map_conj_pow_eq_sum_zpow_neg _ n1 m, sum_map_conj_pow_eq_sum_zpow_neg _ n2 m, ← a₁, ← a₂, ← b₁, ← b₂, ← c₁, ← c₂]
  linear_combination -e₀
theorem ip (I : In) {S S' : Isob k} {Θ Θ' : Ideal Zb → G → ℂ} {Dp Dm : Multiset (UnitaryHeckeCharacterOver k)} (R : LocalLanglandsCorrespondence.Real S Θ) (R' : LocalLanglandsCorrespondence.Real S' Θ')
    (T : CMBaseChange.IsTemperedAlmostEverywhere₃ S) (T' : CMBaseChange.IsTemperedAlmostEverywhere₃ S')
    (e : ∀ P hP, ∀ g ∈ (PolarisedDeformation.pt k P hP).W, RR Dp P g - RR Dm P g = (Θ P g - Θ' P g) * (Θ P g⁻¹ - Θ' P g⁻¹)) :
    ipI S S + ipI S' S' + heckeCharPoleCount Dm = ipI S S' + ipI S' S + heckeCharPoleCount Dp := by
  have u := R.1
  have u' := R'.1
  let p := Sum.elim (Sum.elim (dualPairFamily u u) (dualPairFamily u' u')) fun j : Dm.ToType => qe (j : UnitaryHeckeCharacterOver k)
  let q := Sum.elim (Sum.elim (dualPairFamily u u') (dualPairFamily u' u)) fun j : Dp.ToType => qe (j : UnitaryHeckeCharacterOver k)
  have ev : ∀ᶠ v in cofinite, ∏ i, (p i).eul v = ∏ j, (q j).eul v := by
    filter_upwards [LevelTensorInnerProduct.tens I R R' e, T, T'] with v h ⟨s, n⟩ ⟨s', n'⟩
    obtain ⟨t, t', te, te', T⟩ := h n n'
    have e1 : ∀ {X Y : Isob k} (a : AutomorphicTensorProduct.Unit X) (b : AutomorphicTensorProduct.Unit Y), SphI Y v →
        ∏ i, (dualPairFamily a b i).eul v = eulerPolynomial₂ (AutomorphicTensorProduct.tens (satI X v) ((satI Y v).map (starRingEnd ℂ))) := fun a b c => by
      rw [prod_eulerFactor_isobaricPairFamily_refl, isobaricSatake_map_dual I.glob I.exp _ b v c]
    simp only [p, q, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [e1 u u s, e1 u' u' s', e1 u u' s', e1 u' u s, prod_toType Dm fun c => (qe c).eul v, prod_toType Dp fun c => (qe c).eul v,
      ← te, ← te', ← LocalLanglandsCorrespondence.pg.eulerPoly_add₃, ← LocalLanglandsCorrespondence.pg.eulerPoly_add₃, ← LocalLanglandsCorrespondence.pg.eulerPoly_add₃, ← LocalLanglandsCorrespondence.pg.eulerPoly_add₃, T]
  have pole := BaseChangeAndInduction.Main.poleX k _ _ p q ev
  have a1 := card_filter_sum_elim (Sum.elim (dualPairFamily u u) (dualPairFamily u' u')) (fun j : Dm.ToType => qe (j : UnitaryHeckeCharacterOver k)) UnitaryCuspFormPair.Pole
  have a2 := card_filter_sum_elim (dualPairFamily u u) (dualPairFamily u' u') UnitaryCuspFormPair.Pole
  have a3 := card_filter_sum_elim (Sum.elim (dualPairFamily u u') (dualPairFamily u' u)) (fun j : Dp.ToType => qe (j : UnitaryHeckeCharacterOver k)) UnitaryCuspFormPair.Pole
  have a4 := card_filter_sum_elim (dualPairFamily u u') (dualPairFamily u' u) UnitaryCuspFormPair.Pole
  simp only [p, q] at pole
  rw [a1, a2, a3, a4, card_pole_dual_eq_isobaricInner (le_refl k) S S u u, card_pole_dual_eq_isobaricInner (le_refl k) S' S' u' u', card_pole_dual_eq_isobaricInner (le_refl k) S S' u u', card_pole_dual_eq_isobaricInner (le_refl k) S' S u' u, card_filter_pole_eq_polePairCount, card_filter_pole_eq_polePairCount] at pole
  exact pole
end LevelTensorInnerProduct
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver RR)
theorem virtualIrreducibleCuspidal_of (I : AutomorphicTensorProduct.In) (hA : MtA) : VirtualIrreducibleCuspidal := by
  rintro k _ θ ⟨N, ρ, fl, ir, hθ⟩ ⟨X, Y, θ₁, θ₂, c1, c2, m1, m2, hd⟩
  obtain ⟨L, fL, gL, t⟩ := LevelTensorInnerProduct.level ρ fl
  have := fL
  obtain ⟨σ, -, -, h2, h3⟩ := exists_fin (kron ρ (dualMatrixRep₅ ρ)) (m := N * N) (by simp)
  have tr : ∀ x, (σ x).trace = (ρ x).trace * (ρ x⁻¹).trace := fun x => by
    rw [h3]
    show (ρ x ⊗ₖ (ρ x⁻¹).transpose).trace = _
    rw [Matrix.trace_kronecker, Matrix.trace_transpose]
  have tσ : ∀ x : Gal k, (x : G) ∈ Gal L → σ x = 1 := fun x hx => h2 x (by
    show ρ x ⊗ₖ (ρ x⁻¹).transpose = 1
    rw [t x hx, t x⁻¹ (inv_mem hx)]
    simp)
  obtain ⟨I₂, _, m₂, c₂, -, R2, cnt⟩ := CMBaseChange.exists_brauer_decomposition_pole_count σ gL tσ
  have cnt := cnt ρ ir t tr
  have R₁ : LocalLanglandsCorrespondence.Real X fun _ => θ₁ := m1
  have R₂ : LocalLanglandsCorrespondence.Real Y fun _ => θ₂ := m2
  have T₁ := (hA k X Y θ₁ θ₂ m1).2.2.2.2.2.2.1 c1
  have T₂ := (hA k Y X θ₂ θ₁ m2).2.2.2.2.2.2.1 c2
  have ip := LevelTensorInnerProduct.ip I R₁ R₂ T₁ T₂ (Dp := CMBaseChange.positivePartMultiset m₂ c₂) (Dm := CMBaseChange.positivePartMultiset (-m₂) c₂) fun P hP x hx => by
    have gk : x ∈ Gal k := ((weil.le (PolarisedDeformation.pt k P hP)).2 hx).2
    have e : RR (CMBaseChange.positivePartMultiset m₂ c₂) P x - RR (CMBaseChange.positivePartMultiset (-m₂) c₂) P x = (σ ⟨x, gk⟩).trace := by
      rw [← CMBaseChange.restrict_character_weil_eq_trace σ hx gk, ← R2 P hP]; rfl
    rw [e, tr, ← hd x gk, ← hd _ (inv_mem gk), hθ ⟨x, gk⟩, hθ ⟨x⁻¹, inv_mem gk⟩]
    rfl
  obtain ⟨π, h | h⟩ := CMBaseChange.exists_eq_add_singleton_of_innerProduct _ _ _ _ ip (by rw [CMBaseChange.polePairCount_positivePartMultiset_sub]; exact cnt)
  · have m' : MatchesAlmostEverywhere₂ {π} (θ₁ - θ₂) := (hA k Y {π} θ₂ (θ₁ - θ₂) m2).2.2.2.2.1 (by
      rw [← h, add_sub_cancel]; exact m1)
    exact ⟨π, ((hA k {π} 0 (θ₁ - θ₂) θ m').1 fun g hg => hd g hg)⟩
  · exfalso
    have m' : MatchesAlmostEverywhere₂ {π} (θ₂ - θ₁) := (hA k X {π} θ₁ (θ₂ - θ₁) m1).2.2.2.2.1 (by
      rw [← h, add_sub_cancel]; exact m2)
    have rk := (hA k {π} 0 (θ₂ - θ₁) 0 m').2.1
    have e1 := hd 1 (one_mem _)
    have e2 := hθ 1
    rw [map_one, Matrix.trace_one] at e2
    have e3 : θ 1 = (N : ℂ) := by simpa using e2
    have e4 : ((π.rk + N : ℕ) : ℂ) = 0 := by
      push_cast
      have r : (rank ({π} : Isob k) : ℂ) = π.rk := by simp [rank]
      rw [← r, rk, Pi.sub_apply]
      linear_combination e1 - e3
    have h0 : π.rk + N = 0 := Nat.cast_eq_zero.1 e4
    have h1 : 0 < π.rk := π.2
    omega
end SolubleTowers
end
end
section
namespace SolubleTowers.Sh
theorem extC : IdeleClassUnitaryCharacterExtension := SolubleTowers.extC extA
theorem xG : GaloisCharactersWithGivenValues := SolubleTowers.xG xH art
theorem rtG : RtG := SolubleTowers.rtG rtH art
variable (I : AutomorphicTensorProduct.In)
include I
theorem mtA : MtA := SolubleTowers.mtA I art
theorem mtB : MtB := SolubleTowers.mtB I art
theorem virtualIrreducibleCuspidal_holds : VirtualIrreducibleCuspidal := SolubleTowers.virtualIrreducibleCuspidal_of I (mtA I)
theorem exU (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : ExU := SolubleTowers.exU I (mtA I) Z
theorem all (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : SplitSMO ∧ SplitC ∧ FiniteOrderCharactersWithComponents ∧ GaloisCharactersWithGivenValues ∧ IdeleClassUnitaryCharacterExtension ∧ RtH ∧ RtG ∧ WXa ∧ WXb ∧ WXt ∧ MtA ∧ MtB ∧ ArtinReciprocityForCharacters ∧ VirtualIrreducibleCuspidal ∧ ExU ∧ LFactorsAtAllFinitePlaces :=
  ⟨splitSMO I, splitC I, xH, xG, extC, rtH, rtG, wXa I, wXb I, wXt I, mtA I, mtB I, art, virtualIrreducibleCuspidal_holds I, exU I Z, lFac I Z⟩
end SolubleTowers.Sh
end
