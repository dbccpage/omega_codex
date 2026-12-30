import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
section
namespace AutomorphicTensorProduct
theorem segment_first_statement_holds : GenericClassSegments := genericClassSegments_holds
theorem segment_pole_count_holds : SegmentPairLFactors := segmentPairLFactors_holds
theorem segment_irreducible_product_holds : IrreducibleProductProperties := irreducibleProductProperties_holds
theorem segment_global_statement_of_inputs (I : In) : UnitaryCuspSmallCentres := unitaryCuspSmallCentres_of_inputs I
end AutomorphicTensorProduct
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.TowerSupportLifts
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx unramifiedTwistClass unramifiedTwistClass_add unramifiedTwistClass_zero nx_twc_eq_add)
variable {x : Pt} {ψ : AddChar x.K Circle} {a b : Cl x} {M N : Multiset (Cl x × ℕ)} {χ : Chr x}
def SegmentPoleCount (M N : Multiset (Cl x × ℕ)) (s : ℂ) : ℕ := (M.map fun p => (N.map fun p' =>
  ∑ i ∈ Finset.range (min p.2 p'.2 + 1), FF {p.1} {p'.1} (s + ((p.2 + p'.2 : ℂ) / 2 - i))).sum).sum
def twM (χ : Chr x) (M : Multiset (Cl x × ℕ)) : Multiset (Cl x × ℕ) := M.map fun p => (tw χ p.1, p.2)
theorem oL_eq_PO_of_segments (G : GoodPsi x ψ) (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b)
    (s : IsUnlinkedSegmentProduct a M) (s' : IsUnlinkedSegmentProduct b N) (z : ℂ) : localFactorPoleOrder₂ ψ a b z = SegmentPoleCount M N z :=
  AutomorphicTensorProduct.segmentPairLFactors_holds x ψ a b M N G h h' k k' s s' z
theorem FF_singleton_tw_nu_eq_shift (c : Cl x) (T : Multiset (Cl x)) (z u : ℂ) : FF {tw (nu x z) c} T u = FF {c} T (u + z) := by
  rw [← twistDualCount_map_twist_nu, Multiset.map_singleton]
theorem PO_twM_nu_eq_shift (z s : ℂ) : SegmentPoleCount (twM (nu x z) M) N s = SegmentPoleCount M N (s + z) := by
  simp only [SegmentPoleCount, twM, Multiset.map_map, Function.comp]
  refine congrArg _ (Multiset.map_congr rfl fun p _ => congrArg _ (Multiset.map_congr rfl fun p' _ =>
    Finset.sum_congr rfl fun i _ => ?_))
  rw [FF_singleton_tw_nu_eq_shift]; congr 1; ring
theorem poleCount_eq_sum_singleton (S T : Multiset (Cl x)) (u : ℂ) : FF S T u = (S.map fun c => FF {c} T u).sum := by
  induction S using Multiset.induction with
  | empty => simp
  | cons c S ih => rw [← Multiset.singleton_add, twistDualCount_add_left, ih]; simp
abbrev f1 (c : Cl x) (u : ℂ) : ℕ := FF {c} {ch 1} u
theorem FF_str_eq_sum_range (c : Cl x) (k : ℕ) (u : ℂ) :
    FF (str (c, k)) {ch 1} u = ∑ i ∈ Finset.range (k + 1), f1 c (u + ((i : ℂ) - (k : ℂ) / 2)) := by
  rw [poleCount_eq_sum_singleton, str, Multiset.map_map, Finset.sum_eq_multiset_sum]
  refine congrArg _ (Multiset.map_congr rfl fun i _ => ?_)
  simp only [Function.comp]
  rw [FF_singleton_tw_nu_eq_shift]
theorem segment_pole_count_telescope (c : Cl x) (k : ℕ) (u : ℂ) :
    (FF (str (c, k)) {ch 1} u : ℤ) - FF (str (c, k)) {ch 1} (u - 1) =
      (f1 c (u + (k : ℂ) / 2) : ℤ) - f1 c (u - 1 - (k : ℂ) / 2) := by
  rw [FF_str_eq_sum_range, FF_str_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ']
  have e1 : ∑ i ∈ Finset.range k, f1 c (u + ((i : ℂ) - (k : ℂ) / 2)) =
      ∑ i ∈ Finset.range k, f1 c (u - 1 + (((i + 1 : ℕ) : ℂ) - (k : ℂ) / 2)) :=
    Finset.sum_congr rfl fun i _ => by congr 1; push_cast; ring
  have e2 : f1 c (u + ((k : ℕ) - (k : ℂ) / 2)) = f1 c (u + (k : ℂ) / 2) := by congr 1; ring
  have e3 : f1 c (u - 1 + (((0 : ℕ) : ℂ) - (k : ℂ) / 2)) = f1 c (u - 1 - (k : ℂ) / 2) := by congr 1; push_cast; ring
  rw [e1, e2, e3]; push_cast; ring
theorem FF_bind_str_sub_eq_sum_sub_sum (M : Multiset (Cl x × ℕ)) (u : ℂ) :
    (FF (M.bind str) {ch 1} u : ℤ) - FF (M.bind str) {ch 1} (u - 1) =
      (M.map fun p => (f1 p.1 (u + (p.2 : ℂ) / 2) : ℤ)).sum - (M.map fun p => (f1 p.1 (u - 1 - (p.2 : ℂ) / 2) : ℤ)).sum := by
  induction M using Multiset.induction with
  | empty => simp
  | cons p M ih =>
    simp only [Multiset.cons_bind, twistDualCount_add_left, Multiset.map_cons, Multiset.sum_cons]
    have t := segment_pole_count_telescope p.1 p.2 u
    push_cast at ih t ⊢
    linarith
theorem PO_trivial_eq_sum (M : Multiset (Cl x × ℕ)) (u : ℂ) :
    SegmentPoleCount M {(ch 1, 0)} u = (M.map fun p => f1 p.1 (u + (p.2 : ℂ) / 2)).sum := by
  simp only [SegmentPoleCount, Multiset.map_singleton, Multiset.sum_singleton, Nat.min_zero, zero_add, Finset.sum_range_one,
    Nat.cast_zero, add_zero, sub_zero]
theorem f1_ne {c : Cl x} {u : ℂ} (h : f1 c u ≠ 0) : tw (nu x u) c = mirrorClass (ch 1) := by
  have := twistDualCount_singleton (a := c) (b := ch (1 : Chr x)) u
  by_contra e; unfold f1 at h; rw [this, if_neg e] at h; exact h rfl
theorem top_bot {p q : Cl x × ℕ} (hp : Cu p.1 ∧ |nx p.1| < 1 / 2) (hq : Cu q.1 ∧ |nx q.1| < 1 / 2) (u : ℂ)
    (h1 : f1 (tw χ p.1) (u + (p.2 : ℂ) / 2) ≠ 0) (h2 : f1 (tw χ q.1) (u - 1 - (q.2 : ℂ) / 2) ≠ 0) : False := by
  have e := (f1_ne h1).trans (f1_ne h2).symm
  set r : ℝ := 1 + ((p.2 : ℝ) + q.2) / 2
  have e2 : q.1 = unramifiedTwistClass p.1 r := by
    rw [← tw_re]
    apply tw_inj χ
    apply tw_inj (nu x (u - 1 - (q.2 : ℂ) / 2))
    rw [← e, tw_comm χ (nu x r), tw_tw (nu x _) (nu x r), ← nu_add]
    congr 2; simp only [r]; push_cast; ring
  have n := nx_twc_eq_add hp.1.pos r
  rw [← e2] at n
  have hr : r = 1 + ((p.2 : ℝ) + q.2) / 2 := rfl
  have := hp.2; have := hq.2
  rw [abs_lt] at *
  have : (0 : ℝ) ≤ ((p.2 : ℝ) + q.2) / 2 := by positivity
  linarith
theorem sig_le (hM : ∀ p ∈ M, Cu p.1 ∧ |nx p.1| < 1 / 2) (χ : Chr x) (u : ℂ) :
    (SegmentPoleCount (twM χ M) {(ch 1, 0)} u : ℤ) ≤
      max ((FF ((twM χ M).bind str) {ch 1} u : ℤ) - FF ((twM χ M).bind str) {ch 1} (u - 1)) 0 := by
  rw [FF_bind_str_sub_eq_sum_sub_sum, PO_trivial_eq_sum]
  simp only [twM, Multiset.map_map, Function.comp]
  by_cases z : (M.map fun p => f1 (tw χ p.1) (u + (p.2 : ℂ) / 2)).sum = 0
  · rw [z]; simp
  · obtain ⟨p, m, hp⟩ : ∃ p ∈ M, f1 (tw χ p.1) (u + (p.2 : ℂ) / 2) ≠ 0 := by
      by_contra c; push Not at c
      exact z (Multiset.sum_eq_zero fun y my => by
        obtain ⟨p, m, rfl⟩ := Multiset.mem_map.1 my; exact c p m)
    have b : (M.map fun q => (f1 (tw χ q.1) (u - 1 - (q.2 : ℂ) / 2) : ℤ)).sum = 0 :=
      Multiset.sum_eq_zero fun y my => by
        obtain ⟨q, m', rfl⟩ := Multiset.mem_map.1 my
        by_contra c
        exact top_bot (hM p m) (hM q m') u hp (by exact_mod_cast c)
    rw [b, sub_zero]
    refine le_max_of_le_left (le_of_eq ?_)
    rw [Nat.cast_multiset_sum, Multiset.map_map]; rfl
end AutomorphicTensorProduct.TowerSupportLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.TowerSupportLifts
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K]
theorem localClass_hecke_one_eq_trivial (v : Pl K) : localComponentClass (Hecke.one K).cusp v = ch 1 := by
  have i : AutomorphicRepresentationsGL.IsIsomorphicRep ((Hecke.one K).cusp.loc v) (LocalCoefficients.chr (ptV K v) ((Hecke.one K).loc v)) :=
    AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalCoefficients.locF_holds _ _ _ v).2.2.1 _ ((Hecke.one K).isLoc v))
  have e : (Hecke.one K).loc v = 1 := by ext; simp [AutomorphicRepresentationsGL.Hecke.loc_apply, Hecke.one]
  have c := LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso (x := ptV K v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good _ v) i
  rw [e] at c
  exact c
theorem isobaric_support_trivial (v : Pl K) : isobaricSupport (oneI K) v = {ch 1} := by
  simp only [isobaricSupport, oneI, Multiset.singleton_bind]
  rw [localClass_hecke_one_eq_trivial]; exact Cu.supp (cuspidal_charClass continuous_const)
theorem isobaric_support_singleton (π : CF K) (v : Pl K) : isobaricSupport {π} v = supp (localComponentClass π.f v) := by simp [isobaricSupport]
theorem gl (I : In) (π : CF K) (v : Pl K) : GoodPsi (ptV K v) (ψv v) ∧ 0 < dm (localComponentClass π.f v) ∧ IsGenericClass (ψv v) (localComponentClass π.f v) :=
  let g := I.glob K π.rk π.f v π.2; ⟨g.2.2.1, by rw [g.2.2.2.1]; exact π.2, g.2.2.2.2.1⟩
theorem cuspidal_trivial_character {x : Pt} : Cu (ch (1 : Chr x)) := cuspidal_charClass continuous_const
theorem cus_map_tw_supp {x : Pt} {a : Cl x} (h : 0 < dm a) {χ : Chr x} (k : Continuous χ) : AllCuspidal ((supp a).map (tw χ)) :=
  Multiset.forall_mem_map_iff.2 fun c m => (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp h c m).tw k
theorem isUnlinkedSegmentProduct_ch_one {x : Pt} : IsUnlinkedSegmentProduct (ch (1 : Chr x)) {(ch 1, 0)} := by
  have h := AutomorphicTensorProduct.isUnlinkedSegmentProduct_qs_singleton (p := ((ch (1 : Chr x)), 0)) (cuspidal_charClass continuous_const)
  rwa [AutomorphicTensorProduct.segmentClass_zero (cuspidal_charClass continuous_const)] at h
theorem pole_order_le_of_tensor_ae [Fact CharCusp] (I : In) (hG : UnitaryCuspSmallCentres) (τ τ' σ : CF K) (uτ : τ.f.Unitary) (uτ' : τ'.f.Unitary)
    (uσ : σ.f.Unitary) (hW : IsWeakTensorProduct₂ {τ} {τ'} {σ}) (v : Pl K) (χ : Chr (ptV K v)) (hχ : Continuous χ) (s : ℂ) :
    localFactorPoleOrder₂ (ψv v) (tw χ (localComponentClass σ.f v)) (ch 1) s ≤ localFactorPoleOrder₂ (ψv v) (tw χ (localComponentClass τ.f v)) (localComponentClass τ'.f v) s := by
  obtain ⟨c, hc⟩ := I.weakProductFinitePlacesNonunitary₂ K {τ} {τ'} {σ} (by simpa [Unit] using uτ) (by simpa [Unit] using uτ') hW
  obtain ⟨c0, hE⟩ := hc v
  have E := hE χ hχ
  simp only [isobaricTwistedLocalGamma, isobaric_support_singleton, isobaric_support_trivial] at E
  obtain ⟨G, pσ, kσ⟩ := gl I σ v
  obtain ⟨-, pτ, kτ⟩ := gl I τ v
  obtain ⟨-, pτ', kτ'⟩ := gl I τ' v
  have c1 : AllCuspidal ({ch 1} : Multiset (Cl (ptV K v))) := by simp [AllCuspidal, cuspidal_trivial_character]
  have hSσ := cus_map_tw_supp pσ hχ
  have hSτ := cus_map_tw_supp pτ hχ
  have hTτ' : AllCuspidal (supp (localComponentClass τ'.f v)) := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp pτ'
  have o1 := E.order s
  rw [BaseChangeAndInduction.LocalBaseChange₃.meromorphicOrderAt_const_mul (meromorphic_gamM_of_cuspidal G hSτ hTτ') c0, (BaseChangeAndInduction.divLoc _ _ _ _ G hSσ c1).1 s] at o1
  have o2 : meromorphicOrderAt (BaseChangeAndInduction.gam (tw χ (localComponentClass τ.f v)) (localComponentClass τ'.f v) (ψv v)) s =
      meromorphicOrderAt (multisetGammaFactor ((supp (localComponentClass τ.f v)).map (tw χ)) (supp (localComponentClass τ'.f v)) (ψv v)) s := by
    rw [← supp_tw hχ pτ]
    exact (gam_supp G ((rank_class_twist hχ _).symm ▸ pτ) pτ' (kτ.tw hχ) kτ').order s
  have o3 := ord_gam_le G ((rank_class_twist hχ _).symm ▸ pτ) pτ' (kτ.tw hχ) kτ' s
  rw [o2, ← o1] at o3
  have d := WithTop.coe_le_coe.1 o3
  obtain ⟨M, hM, sM⟩ := hG K σ v uσ
  have hMt := hM.tw pσ hχ
  have e1 : localFactorPoleOrder₂ (ψv v) (tw χ (localComponentClass σ.f v)) (ch 1) s = SegmentPoleCount (twM χ M) {(ch 1, 0)} s := oL_eq_PO_of_segments G ((rank_class_twist hχ _).symm ▸ pσ) cuspidal_trivial_character.pos (kσ.tw hχ) (cuspidal_trivial_character.gp G)
    hMt isUnlinkedSegmentProduct_ch_one s
  have e2 := sig_le (AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.1 sM) χ s
  have e3 : (twM χ M).bind str = (supp (localComponentClass σ.f v)).map (tw χ) := by
    rw [← supp_tw hχ pσ, hMt.supp]; rfl
  rw [← e1, e3] at e2
  have : (localFactorPoleOrder₂ (ψv v) (tw χ (localComponentClass σ.f v)) (ch 1) s : ℤ) ≤ localFactorPoleOrder₂ (ψv v) (tw χ (localComponentClass τ.f v)) (localComponentClass τ'.f v) s :=
    e2.trans (max_le d (Int.natCast_nonneg _))
  exact_mod_cast this
end AutomorphicTensorProduct.TowerSupportLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.TowerSupportLifts
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section loc
variable {x : Pt} {ψ : AddChar x.K Circle} {a b : Cl x} {M N : Multiset (Cl x × ℕ)} {χ : Chr x}
theorem oL_tw_nu_eq_shift (G : GoodPsi x ψ) (h : 0 < dm a) (h' : 0 < dm b) (k : IsGenericClass ψ a) (k' : IsGenericClass ψ b) (z s : ℂ) :
    localFactorPoleOrder₂ ψ (tw (nu x z) a) b s = localFactorPoleOrder₂ ψ a b (s + z) := by
  obtain ⟨M, hM⟩ := AutomorphicTensorProduct.exists_isUnlinkedSegmentProduct G h k
  obtain ⟨N, hN⟩ := AutomorphicTensorProduct.exists_isUnlinkedSegmentProduct G h' k'
  rw [oL_eq_PO_of_segments G ((rank_class_twist (nu_cont z) a).symm ▸ h) h' (k.tw (nu_cont z)) k' (hM.tw h (nu_cont z)) hN, oL_eq_PO_of_segments G h h' k k' hM hN]
  exact PO_twM_nu_eq_shift z s
theorem centre_unr (hM : IsUnlinkedSegmentProduct a M) (u : UnrS (supp a)) : ∀ p ∈ M, ∃ y, p.1 = ch (nu x y) := by
  intro p m
  have h0 : tw (nu x (((0 : ℕ) : ℂ) - (p.2 : ℂ) / 2)) p.1 ∈ supp a := by
    rw [hM.supp]
    exact Multiset.mem_bind.2 ⟨p, m, Multiset.mem_map.2 ⟨0, by simp; omega, rfl⟩⟩
  obtain ⟨y, e⟩ := u _ h0
  refine ⟨(p.2 : ℂ) / 2 + y, ?_⟩
  have e1 : tw (nu x ((p.2 : ℂ) / 2)) (tw (nu x (((0 : ℕ) : ℂ) - (p.2 : ℂ) / 2)) p.1) = p.1 := by
    rw [tw_tw, ← nu_add]; simp [nu_zero, tw_one]
  rw [← e1, e, twist_charClass, ← nu_add]
theorem PO_twM_eq_zero_of_ne_nu (hχ : ∀ z, χ ≠ nu x z) (hM : ∀ p ∈ M, ∃ y, p.1 = ch (nu x y)) (hN : ∀ p ∈ N, ∃ y, p.1 = ch (nu x y))
    (s : ℂ) : SegmentPoleCount (twM χ M) N s = 0 := by
  simp only [SegmentPoleCount, twM, Multiset.map_map, Function.comp]
  refine Multiset.sum_eq_zero fun _ m => ?_
  obtain ⟨p, mp, rfl⟩ := Multiset.mem_map.1 m
  refine Multiset.sum_eq_zero fun _ m' => ?_
  obtain ⟨q, mq, rfl⟩ := Multiset.mem_map.1 m'
  refine Finset.sum_eq_zero fun i _ => twistDualCount_eq_zero_iff.2 fun c hc d hd e => ?_
  obtain ⟨y, ey⟩ := hM p mp
  obtain ⟨y', ey'⟩ := hN q mq
  rw [Multiset.mem_singleton] at hc hd
  subst hc hd
  rw [ey, ey', twist_charClass, twist_charClass, classDual_character] at e
  have e2 := charClass_injective e
  have hn : ∀ a b c : ℂ, nu x (-a + -b + -c) = (nu x a)⁻¹ * (nu x b)⁻¹ * (nu x c)⁻¹ := fun a b c => by
    rw [nu_add, nu_add, nu_neg, nu_neg, nu_neg]
  refine hχ (-(s + (((p.2 : ℂ) + (q.2 : ℂ)) / 2 - (i : ℂ))) + -y' + -y) ?_
  rw [hn, ← e2]
  ext u
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
  group
end loc
section top
variable {K : CharactersWithLocalConditions.Fld} [NumberField K]
theorem top_one [Fact CharCusp] (I : In) (hG : UnitaryCuspSmallCentres) (τ τ' σ : CF K) (uτ : τ.f.Unitary) (uτ' : τ'.f.Unitary)
    (uσ : σ.f.Unitary) (hW : IsWeakTensorProduct₂ {τ} {τ'} {σ}) (w : Pl K) (P : ParCl w (τ.f.loc w) (τ'.f.loc w) (σ.f.loc w)) (s : ℂ) :
    localFactorPoleOrder₂ (ψv w) (localComponentClass σ.f w) (ch 1) s = localFactorPoleOrder₂ (ψv w) (localComponentClass τ.f w) (localComponentClass τ'.f w) s := by
  have := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
  obtain ⟨G, pσ, kσ⟩ := gl I σ w
  obtain ⟨-, pτ, kτ⟩ := gl I τ w
  obtain ⟨-, pτ', kτ'⟩ := gl I τ' w
  have gσ := I.glob K σ.rk σ.f w σ.2
  have gτ := I.glob K τ.rk τ.f w τ.2
  have gτ' := I.glob K τ'.rk τ'.f w τ'.2
  obtain ⟨β, β', a, a', b, b', D⟩ := AutomorphicTensorProduct.iwahori_segment_parahoric_holds K w τ.rk τ'.rk (τ.f.loc w) (τ'.f.loc w) τ.2 τ'.2 gτ.1 gτ'.1 gτ.2.1 gτ'.2.1
    P.1 P.2.1
  obtain ⟨β'', H, f''⟩ := P.2.2.2 β β' a a' b b'
  have g1 := BaseChangeAndInduction.good_chr (x := ptV K w) (χ := 1) continuous_one
  have w1 : Generic (LocalCoefficients.chr (ptV K w) 1) (ψv w) := LocalCoefficients.PrincipalSeriesSegments.gen_seg G (LocalCoefficients.PrincipalSeriesSegments.seg_chr continuous_one Lc.RIso.refl)
  obtain ⟨r, l, sl⟩ := AutomorphicTensorProduct.exists_segments_of_generic σ.2 gσ.1 gσ.2.1
  obtain ⟨r', l', sl'⟩ := AutomorphicTensorProduct.exists_segments_of_generic (v := w) one_pos g1 w1
  have f1 : Fixes (LocalCoefficients.chr (ptV K w) 1) (Iw w 1) := ⟨(1 : ℂ), one_ne_zero (α := ℂ), fun j _ => by
    rw [LocalCoefficients.PrincipalSeriesSegments.chr_pi]; simp; rfl⟩
  have Dσ := AutomorphicTensorProduct.degL σ.2 one_pos gσ.1 g1 sl sl' P.2.2.1 f1
  have le := AutomorphicTensorProduct.padic_group_auxiliary_property K w σ.rk _ _ (σ.f.loc w) β'' σ.2 gσ.1 gσ.2.1 H f'' Dσ
  have lfτ := AutomorphicTensorProduct.isLFactor_lPolynomial G pτ pτ' kτ kτ'
  have lfσ := AutomorphicTensorProduct.isLFactor_lPolynomial (ρ' := LocalCoefficients.chr (ptV K w) 1) G pσ cuspidal_trivial_character.pos kσ (cuspidal_trivial_character.gp G)
  have dτ := D _ lfτ
  have dσ := Dσ _ lfσ
  have i1 : ∀ s, localFactorPoleOrder₂ (ψv w) (localComponentClass σ.f w) (ch 1) s ≤ localFactorPoleOrder₂ (ψv w) (localComponentClass τ.f w) (localComponentClass τ'.f w) s := fun s => by
    simpa [tw_one] using pole_order_le_of_tensor_ae I hG τ τ' σ uτ uτ' uσ hW w 1 continuous_one s
  exact mult_eq_of_deg (lp_one G pσ cuspidal_trivial_character.pos kσ (cuspidal_trivial_character.gp G)) (lp_one G pτ pτ' kτ kτ') i1
    (by rw [dτ]; exact le.trans dσ.ge) s
theorem unr_of_fix (I : In) (π : CF K) (w : Pl K) (f : Fixes (π.f.loc w) (Iw w π.rk)) : UnrS (supp (localComponentClass π.f w)) :=
  (I.glob K π.rk π.f w π.2).2.2.2.2.2.2.2.2.2.2.2.1.2 f
theorem top_all [Fact CharCusp] (I : In) (hG : UnitaryCuspSmallCentres) (τ τ' σ : CF K) (uτ : τ.f.Unitary) (uτ' : τ'.f.Unitary)
    (uσ : σ.f.Unitary) (hW : IsWeakTensorProduct₂ {τ} {τ'} {σ}) (w : Pl K) (P : ParCl w (τ.f.loc w) (τ'.f.loc w) (σ.f.loc w))
    (χ : Chr (ptV K w)) (hχ : Continuous χ) (s : ℂ) :
    localFactorPoleOrder₂ (ψv w) (tw χ (localComponentClass σ.f w)) (ch 1) s = localFactorPoleOrder₂ (ψv w) (tw χ (localComponentClass τ.f w)) (localComponentClass τ'.f w) s := by
  obtain ⟨G, pσ, kσ⟩ := gl I σ w
  obtain ⟨-, pτ, kτ⟩ := gl I τ w
  obtain ⟨-, pτ', kτ'⟩ := gl I τ' w
  by_cases hz : ∃ z, χ = nu _ z
  · obtain ⟨z, rfl⟩ := hz
    rw [oL_tw_nu_eq_shift G pσ cuspidal_trivial_character.pos kσ (cuspidal_trivial_character.gp G), oL_tw_nu_eq_shift G pτ pτ' kτ kτ']
    exact top_one I hG τ τ' σ uτ uτ' uσ hW w P (s + z)
  · push Not at hz
    obtain ⟨Mσ, hMσ⟩ := AutomorphicTensorProduct.exists_isUnlinkedSegmentProduct G pσ kσ
    obtain ⟨Mτ, hMτ⟩ := AutomorphicTensorProduct.exists_isUnlinkedSegmentProduct G pτ kτ
    obtain ⟨Mτ', hMτ'⟩ := AutomorphicTensorProduct.exists_isUnlinkedSegmentProduct G pτ' kτ'
    have one_unr : ∀ p ∈ ({(ch 1, 0)} : Multiset (Cl (ptV K w) × ℕ)), ∃ y, p.1 = ch (nu _ y) := fun p m => by
      rw [Multiset.mem_singleton.1 m]; exact ⟨0, by rw [nu_zero]⟩
    rw [oL_eq_PO_of_segments G ((rank_class_twist hχ _).symm ▸ pσ) cuspidal_trivial_character.pos (kσ.tw hχ) (cuspidal_trivial_character.gp G) (hMσ.tw pσ hχ) isUnlinkedSegmentProduct_ch_one,
      oL_eq_PO_of_segments G ((rank_class_twist hχ _).symm ▸ pτ) pτ' (kτ.tw hχ) kτ' (hMτ.tw pτ hχ) hMτ']
    have e1 : SegmentPoleCount (twM χ Mσ) {(ch 1, 0)} s = 0 :=
      PO_twM_eq_zero_of_ne_nu hz (centre_unr hMσ (unr_of_fix I σ w P.2.2.1)) one_unr s
    have e2 : SegmentPoleCount (twM χ Mτ) Mτ' s = 0 :=
      PO_twM_eq_zero_of_ne_nu hz (centre_unr hMτ (unr_of_fix I τ w P.1)) (centre_unr hMτ' (unr_of_fix I τ' w P.2.1)) s
    exact e1.trans e2.symm
end top
end AutomorphicTensorProduct.TowerSupportLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.TowerSupportLifts
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx unramifiedTwistClass unramifiedTwistClass_add unramifiedTwistClass_zero nx_twc_eq_add)
variable {x y : Pt}
structure SupportLiftData (B : Cl x → Multiset (Cl y)) (cn : Chr x → Chr y) (ξ : Chr x) (d : ℕ) : Prop where
  cuspCondition₂ : ∀ a, Cu a → AllCuspidal (B a)
  btw : ∀ a (χ : Chr x), Cu a → Continuous χ → B (tw χ a) = (B a).map (tw (cn χ))
  innerEqCardTwists : ∀ a b, Cu a → Cu b → ip (B a) (B b) = ((Finset.range d).filter fun j => a = tw (ξ ^ j) b).card
  bunit : ∀ a, Cu a → (∀ u, ‖(cc a u : ℂ)‖ = 1) → ∀ b ∈ B a, ∀ u, ‖(cc b u : ℂ)‖ = 1
  lift_thetaConj : ∀ a, Cu a → B (mirrorClass a) = (B a).map mirrorClass
  lift_trivialChar : B (ch 1) = {ch 1}
  comparison_identity : ∀ z, cn (nu x z) = nu y z
  cmul : ∀ χ χ' : Chr x, cn (χ * χ') = cn χ * cn χ'
  ccont : ∀ χ : Chr x, Continuous χ → Continuous (cn χ)
  ξc : Continuous ξ
variable {B : Cl x → Multiset (Cl y)} {cn : Chr x → Chr y} {ξ : Chr x} {d : ℕ}
def liftM (B : Cl x → Multiset (Cl y)) (M : Multiset (Cl x × ℕ)) : Multiset (Cl y × ℕ) :=
  M.bind fun p => (B p.1).map fun c => (c, p.2)
theorem ex_zero_iff {a : Cl x} : Ex a 0 ↔ ∀ u, ‖(cc a u : ℂ)‖ = 1 := by simp [Ex]
theorem SupportLiftData.exponent_eq_of_supportLiftData (h : SupportLiftData B cn ξ d) {a : Cl x} (ha : Cu a) : ∀ b ∈ B a, nx b = nx a := by
  intro b hb
  set t := nx a
  have c0 : Cu (unramifiedTwistClass a (-t)) := by rw [← AutomorphicTensorProduct.tw_re]; exact ha.tw (nu_cont _)
  have n0 : nx (unramifiedTwistClass a (-t)) = 0 := by rw [nx_twc_eq_add ha.pos]; ring
  have u0 : ∀ u, ‖(cc (unramifiedTwistClass a (-t)) u : ℂ)‖ = 1 := ex_zero_iff.1 (n0 ▸ AutomorphicTensorProduct.hasCentralExponent_of_cuspidal c0)
  have ea : a = tw (nu x t) (unramifiedTwistClass a (-t)) := by rw [AutomorphicTensorProduct.tw_re, unramifiedTwistClass_add]; simp [unramifiedTwistClass_zero]
  rw [ea, h.btw _ _ c0 (nu_cont _), h.comparison_identity] at hb
  obtain ⟨b0, m0, rfl⟩ := Multiset.mem_map.1 hb
  have cb : Cu b0 := h.cuspCondition₂ _ c0 b0 m0
  have nb : nx b0 = 0 := (ex_zero_iff.2 (h.bunit _ c0 u0 b0 m0)).nx cb.pos
  rw [AutomorphicTensorProduct.tw_re, nx_twc_eq_add cb.pos, nb, zero_add]
theorem SupportLiftData.sm (h : SupportLiftData B cn ξ d) {M : Multiset (Cl x × ℕ)} (hM : Sm M) : Sm (liftM B M) := by
  rw [AutomorphicTensorProduct.small_iff_abs_exponent_lt_half] at hM ⊢
  intro q hq
  obtain ⟨p, mp, hq⟩ := Multiset.mem_bind.1 hq
  obtain ⟨c, mc, rfl⟩ := Multiset.mem_map.1 hq
  exact ⟨h.cuspCondition₂ _ (hM p mp).1 c mc, by rw [h.exponent_eq_of_supportLiftData (hM p mp).1 c mc]; exact (hM p mp).2⟩
theorem SupportLiftData.str_bind (h : SupportLiftData B cn ξ d) {p : Cl x × ℕ} (hp : Cu p.1) :
    (str p).bind B = (B p.1).bind fun c => str (c, p.2) := by
  simp only [str, Multiset.bind_map]
  rw [Multiset.bind_congr fun i _ => h.btw _ _ hp (nu_cont _)]
  simp only [h.comparison_identity]
  exact Multiset.bind_map_comm _ _
theorem SupportLiftData.isUnlinkedSegmentProduct_lift (h : SupportLiftData B cn ξ d) {ψ' : AddChar y.K Circle} (G' : GoodPsi y ψ') {a : Cl x} {M : Multiset (Cl x × ℕ)}
    (hM : IsUnlinkedSegmentProduct a M) (sm : Sm M) {a' : Cl y} (w' : IsGenericClass ψ' a') (e : supp a' = (supp a).bind B) : IsUnlinkedSegmentProduct a' (liftM B M) := by
  refine (AutomorphicTensorProduct.isUnlinkedSegmentProduct_iff_supp_eq G').2 ⟨w', (h.sm sm).cu, (h.sm sm).unl, ?_⟩
  rw [e, hM.supp, Multiset.bind_assoc, liftM, Multiset.bind_assoc]
  refine Multiset.bind_congr fun p mp => ?_
  rw [h.str_bind ((AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.1 sm) p mp).1, Multiset.bind_map]
def po1 (q q' : Cl y × ℕ) (s : ℂ) : ℕ :=
  ∑ i ∈ Finset.range (min q.2 q'.2 + 1), FF {q.1} {q'.1} (s + ((q.2 + q'.2 : ℂ) / 2 - i))
theorem PO_eq_sum_sum_po1 (X Y : Multiset (Cl y × ℕ)) (s : ℂ) : SegmentPoleCount X Y s = (X.map fun q => (Y.map fun q' => po1 q q' s).sum).sum := rfl
theorem finset_sum_multiset_sum_comm {ι α : Type*} (t : Finset ι) (M : Multiset α) (f : ι → α → ℕ) :
    ∑ j ∈ t, (M.map (f j)).sum = (M.map fun a => ∑ j ∈ t, f j a).sum := by
  simp only [Finset.sum_eq_multiset_sum]
  exact Multiset.sum_map_sum_map _ _
theorem PO_bind_bind_eq_sum_sum {α β : Type*} (M : Multiset α) (N : Multiset β) (f : α → Multiset (Cl y × ℕ)) (g : β → Multiset (Cl y × ℕ))
    (s : ℂ) : SegmentPoleCount (M.bind f) (N.bind g) s = (M.map fun p => (N.map fun p' => SegmentPoleCount (f p) (g p') s).sum).sum := by
  simp only [PO_eq_sum_sum_po1, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
  exact Multiset.sum_map_sum_map _ _
theorem FF_singleton_eq_sum_right (c : Cl y) (T : Multiset (Cl y)) (u : ℂ) : FF {c} T u = (T.map fun c' => FF {c} {c'} u).sum := by
  induction T using Multiset.induction with
  | empty => simp
  | cons c' T ih => rw [← Multiset.singleton_add, twistDualCount_add_right, ih]; simp
theorem PO_map_const_length_eq_sum_FF (S T : Multiset (Cl y)) (k k' : ℕ) (s : ℂ) :
    SegmentPoleCount (S.map fun c => (c, k)) (T.map fun c => (c, k')) s =
      ∑ i ∈ Finset.range (min k k' + 1), FF S T (s + ((k + k' : ℂ) / 2 - i)) := by
  simp only [SegmentPoleCount, Multiset.map_map, Function.comp]
  have e : ∀ u, FF S T u = (S.map fun c => (T.map fun c' => FF {c} {c'} u).sum).sum := fun u => by
    rw [poleCount_eq_sum_singleton]; exact congrArg _ (Multiset.map_congr rfl fun c _ => FF_singleton_eq_sum_right c T u)
  simp only [e]
  rw [finset_sum_multiset_sum_comm]
  refine congrArg _ (Multiset.map_congr rfl fun c _ => ?_)
  rw [finset_sum_multiset_sum_comm]
theorem SupportLiftData.ff (h : SupportLiftData B cn ξ d) {a b : Cl x} (ha : Cu a) (hb : Cu b) {χ : Chr x} (hχ : Continuous χ) (t : ℂ) :
    FF ((B a).map (tw (cn χ))) (B b) t = ∑ j ∈ Finset.range d, FF {tw (χ * ξ ^ j) a} {b} t := by
  have c1 : Continuous (nu x t * χ) := (nu_cont t).mul hχ
  have e1 : ((B a).map (tw (cn χ))).map (tw (nu y t)) = B (tw (nu x t * χ) a) := by
    rw [h.btw _ _ ha c1, h.cmul, h.comparison_identity, Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => by simp only [Function.comp, tw_tw]
  rw [FF, e1, ← h.lift_thetaConj _ hb, classScalarProduct_comm, h.innerEqCardTwists _ _ hb.dualClass_supercuspidal (ha.tw c1), Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [twistDualCount_singleton, tw_tw, tw_tw]
  have e2 : ξ ^ j * (nu x t * χ) = nu x t * (χ * ξ ^ j) := by
    rw [mul_comm (ξ ^ j)]; exact mul_assoc (nu x t) χ (ξ ^ j)
  rw [e2]
  exact if_congr eq_comm rfl rfl
theorem SupportLiftData.po (h : SupportLiftData B cn ξ d) {M N : Multiset (Cl x × ℕ)} (hM : CuspidalMultisegment M) (hN : CuspidalMultisegment N) {χ : Chr x} (hχ : Continuous χ)
    (s : ℂ) : SegmentPoleCount (twM (cn χ) (liftM B M)) (liftM B N) s = ∑ j ∈ Finset.range d, SegmentPoleCount (twM (χ * ξ ^ j) M) N s := by
  have e1 : twM (cn χ) (liftM B M) = M.bind fun p => ((B p.1).map (tw (cn χ))).map fun c => (c, p.2) := by
    simp only [twM, liftM, Multiset.map_bind, Multiset.map_map, Function.comp]
  rw [e1, liftM, PO_bind_bind_eq_sum_sum]
  simp only [PO_map_const_length_eq_sum_FF]
  simp only [PO_eq_sum_sum_po1, twM, Multiset.map_map, Function.comp, po1]
  rw [finset_sum_multiset_sum_comm]
  refine congrArg _ (Multiset.map_congr rfl fun p mp => ?_)
  rw [finset_sum_multiset_sum_comm]
  refine congrArg _ (Multiset.map_congr rfl fun p' mp' => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h.ff (hM p mp) (hN p' mp') hχ _
end AutomorphicTensorProduct.TowerSupportLifts
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct.TowerSupportLifts
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {x y : Pt} {B : Cl x → Multiset (Cl y)} {cn : Chr x → Chr y} {ξ : Chr x} {d : ℕ}
theorem liftM_one (h : SupportLiftData B cn ξ d) : liftM B {((ch 1 : Cl x), 0)} = {(ch 1, 0)} := by
  simp [liftM, h.lift_trivialChar]
theorem SupportLiftData.poleOrder_lift_eq_sum_twists (h : SupportLiftData B cn ξ d) {ψ : AddChar x.K Circle} {ψ' : AddChar y.K Circle} (G : GoodPsi x ψ) (G' : GoodPsi y ψ')
    {a b : Cl x} {a' b' : Cl y} {M N : Multiset (Cl x × ℕ)} (ha : 0 < dm a) (hb : 0 < dm b) (ka : IsGenericClass ψ a) (kb : IsGenericClass ψ b)
    (ha' : 0 < dm a') (hb' : 0 < dm b') (ka' : IsGenericClass ψ' a') (kb' : IsGenericClass ψ' b') (hM : IsUnlinkedSegmentProduct a M) (hN : IsUnlinkedSegmentProduct b N)
    (sM : Sm M) (sN : Sm N) (hM' : IsUnlinkedSegmentProduct a' (liftM B M)) (hN' : IsUnlinkedSegmentProduct b' (liftM B N)) {χ : Chr x} (hχ : Continuous χ)
    (s : ℂ) : localFactorPoleOrder₂ ψ' (tw (cn χ) a') b' s = ∑ j ∈ Finset.range d, localFactorPoleOrder₂ ψ (tw (χ * ξ ^ j) a) b s := by
  have c' := h.ccont χ hχ
  rw [oL_eq_PO_of_segments (M := twM (cn χ) (liftM B M)) G' ((rank_class_twist c' _).symm ▸ ha') hb' (ka'.tw c') kb' (hM'.tw ha' c') hN',
    h.po sM.cu sN.cu hχ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have cj : Continuous (χ * ξ ^ j) := hχ.mul (h.ξc.pow j)
  exact (oL_eq_PO_of_segments (M := twM (χ * ξ ^ j) M) G ((rank_class_twist cj _).symm ▸ ha) hb (ka.tw cj) kb (hM.tw ha cj) hN s).symm
theorem SupportLiftData.desc (h : SupportLiftData B cn ξ d) (d0 : 0 < d) {ψ : AddChar x.K Circle} {ψ' : AddChar y.K Circle} (G : GoodPsi x ψ)
    (G' : GoodPsi y ψ') {a c b : Cl x} {a' c' b' : Cl y}
    (ha : 0 < dm a) (hc : 0 < dm c) (hb : 0 < dm b) (ka : IsGenericClass ψ a) (kc : IsGenericClass ψ c) (kb : IsGenericClass ψ b)
    (ha' : 0 < dm a') (hc' : 0 < dm c') (hb' : 0 < dm b') (ka' : IsGenericClass ψ' a') (kc' : IsGenericClass ψ' c') (kb' : IsGenericClass ψ' b')
    (sa : ∃ M, IsUnlinkedSegmentProduct a M ∧ Sm M) (sc : ∃ M, IsUnlinkedSegmentProduct c M ∧ Sm M) (sb : ∃ M, IsUnlinkedSegmentProduct b M ∧ Sm M)
    (ea : supp a' = (supp a).bind B) (ec : supp c' = (supp c).bind B) (eb : supp b' = (supp b).bind B)
    (ineq : ∀ χ : Chr x, Continuous χ → ∀ s, localFactorPoleOrder₂ ψ (tw χ a) (ch 1) s ≤ localFactorPoleOrder₂ ψ (tw χ c) b s)
    (up : ∀ χ : Chr x, Continuous χ → ∀ s, localFactorPoleOrder₂ ψ' (tw (cn χ) a') (ch 1) s = localFactorPoleOrder₂ ψ' (tw (cn χ) c') b' s)
    {χ : Chr x} (hχ : Continuous χ) (s : ℂ) : localFactorPoleOrder₂ ψ (tw χ a) (ch 1) s = localFactorPoleOrder₂ ψ (tw χ c) b s := by
  obtain ⟨Ma, hMa, sMa⟩ := sa
  obtain ⟨Mc, hMc, sMc⟩ := sc
  obtain ⟨Mb, hMb, sMb⟩ := sb
  have s1 : Sm ({((ch 1 : Cl x), 0)} : Multiset (Cl x × ℕ)) := by
    rw [AutomorphicTensorProduct.small_iff_abs_exponent_lt_half]; intro p m; rw [Multiset.mem_singleton.1 m]
    exact ⟨cuspidal_trivial_character, by rw [(ex_zero_iff.2 fun u => by simp [centralChar_charClass (x := x) (χ := 1) continuous_one]).nx cuspidal_trivial_character.pos]; norm_num⟩
  have e1 := h.poleOrder_lift_eq_sum_twists G G' ha cuspidal_trivial_character.pos ka (cuspidal_trivial_character.gp G) ha' cuspidal_trivial_character.pos ka' (cuspidal_trivial_character.gp G') hMa isUnlinkedSegmentProduct_ch_one sMa s1
    (h.isUnlinkedSegmentProduct_lift G' hMa sMa ka' ea) (by rw [liftM_one h]; exact isUnlinkedSegmentProduct_ch_one) hχ s
  have e2 := h.poleOrder_lift_eq_sum_twists G G' hc hb kc kb hc' hb' kc' kb' hMc hMb sMc sMb (h.isUnlinkedSegmentProduct_lift G' hMc sMc kc' ec) (h.isUnlinkedSegmentProduct_lift G' hMb sMb kb' eb) hχ s
  have le : ∀ j ∈ Finset.range d, localFactorPoleOrder₂ ψ (tw (χ * ξ ^ j) a) (ch 1) s ≤ localFactorPoleOrder₂ ψ (tw (χ * ξ ^ j) c) b s :=
    fun j _ => ineq _ (hχ.mul (h.ξc.pow j)) s
  have eq := (Finset.sum_eq_sum_iff_of_le le).1 (by rw [← e1, ← e2]; exact up χ hχ s) 0 (Finset.mem_range.2 d0)
  have e0 : χ * ξ ^ 0 = χ := by ext u; simp
  rwa [e0] at eq
end AutomorphicTensorProduct.TowerSupportLifts
end
end
