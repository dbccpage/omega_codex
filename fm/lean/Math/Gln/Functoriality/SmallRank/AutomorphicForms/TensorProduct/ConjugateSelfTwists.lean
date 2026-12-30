import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Cuspidality
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.SplitPlaceIsometry
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.OneStepRelation
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.WildSupportCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.SplitStep
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.TwistsAndDuals
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass ind_cl class_eq_of_iso)
open AutomorphicRepresentationsGL.ZelevinskyClassification (iso_of)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm gm_det)
theorem pull_tw' {x y : Pt} (c : y.K ≃+* x.K) (χ : Chr x) (a : Cl x) :
    pull c.toRingHom (tw χ a) = tw (χ.comp (Units.map c.toRingHom.toMonoidHom)) (pull c.toRingHom a) := by
  induction a using ind_cl with | h n ρ =>
  rw [tw_cl, pull_cl, pull_cl, tw_cl]
  refine class_eq_of_iso (iso_of fun g => ?_)
  show ((χ (GeneralLinearGroup.det (gm c g)) : ℂˣ) : ℂ) • ρ.π (gm c g) =
    ((χ (Units.map c.toRingHom.toMonoidHom (GeneralLinearGroup.det g)) : ℂˣ) : ℂ) • ρ.π (gm c g)
  rw [show GeneralLinearGroup.det (gm c g) = Units.map c.toRingHom.toMonoidHom (GeneralLinearGroup.det g) from
    Units.ext (gm_det g)]
theorem isometry_completion_of_automorphism {k : Fld} [NumberField k] (f : k →+* k) {v w : Pl k} (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv v) {e : (ptV k v).K ≃+* (ptV k w).K}
    (he : IsSplitCompletionIso f v w e) : IsNormPreservingLocalIso (c := e) := by
  obtain ⟨m, hm⟩ := exists_norm_map_eq_pow f e.toRingHom he
  obtain ⟨y, hy⟩ := e.surjective (SymplecticTransfer.unif w).val
  have hy0 : y ≠ 0 := fun h0 => (SymplecticTransfer.unif w).ne_zero (by rw [← hy, h0, map_zero])
  obtain ⟨j, hj⟩ : ∃ j : ℤ, Valued.v y = WithZero.exp j :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hy0)).symm⟩
  have e1 : ‖y‖ = SymplecticTransfer.qv v ^ j := SymplecticTransfer.norm_of_val _ hj
  have e2 : ‖e y‖ = ‖y‖ ^ m := hm y
  rw [hy, SymplecticTransfer.norm_unif, e1, hq, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg_one] at e2
  have e3 := (zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne').1 e2
  have hm1 : m = 1 := by
    have : (m : ℤ) ∣ 1 := ⟨-j, by linarith⟩
    have := Int.natAbs_dvd_natAbs.2 this
    simpa using this
  exact ⟨fun a => (hm a).trans (by rw [hm1, pow_one]), hq.symm⟩
theorem tw_inv_eq_self_of_tw_thc_eq {x : Pt} (ψ : Chr x) (b : Cl x) (h : tw ψ (mirrorClass b) = mirrorClass b) : tw ψ⁻¹ b = b := classDual_injective (by
  have e0 : (ψ⁻¹)⁻¹ = ψ := inv_inv ψ
  rw [classDual_twist, e0, h])
theorem inv1 {G : Type*} [CommGroup G] {a : G} (h : a⁻¹ = 1) : a = 1 := inv_eq_one.1 h
theorem selfTwistConjugatePlace_of_inputs (I : In) : SelfTwistConjugatePlace := fun k _ _ n τ w hn e h => by
  obtain ⟨a, ma, η, kη, ta, n1⟩ := not_noSelfTwist h
  obtain rfl := Multiset.mem_singleton.1 ma
  obtain ⟨⟨f, hf⟩, hcj⟩ := (I.glob k n τ w hn).2.2.2.2.2.2.2.2.1 (IsCMField.complexConj k).toRingEquiv
  have e1 : localComponentClass (τ.cj (IsCMField.complexConj k).toRingEquiv) (cv w) = pull f.toRingHom (localComponentClass τ w) := hcj _ f hf
  rw [e, localComponent_dual] at e1
  have tp : IsNormPreservingLocalIso (c := f) := isometry_completion_of_automorphism _ (qv_conjPlace_eq w).symm hf
  have kη' : Continuous (η.comp (Units.map f.toRingHom.toMonoidHom)) :=
    kη.comp (Continuous.units_map _ tp.cont)
  have t1 : tw (η.comp (Units.map f.toRingHom.toMonoidHom)) (mirrorClass (localComponentClass τ (cv w))) = mirrorClass (localComponentClass τ (cv w)) := by
    rw [e1, ← pull_tw', ta]
  have t2 := tw_inv_eq_self_of_tw_thc_eq _ _ t1
  intro hn'
  have t3 := hn' _ (Multiset.mem_singleton_self _) _ (TensorLocalData.cont_inv' kη') t2
  refine n1 (MonoidHom.ext fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, Units.map f.toRingHom.toMonoidHom y = x :=
    ⟨Units.map f.symm.toRingHom.toMonoidHom x, Units.ext (f.apply_symm_apply _)⟩
  have := DFunLike.congr_fun (inv1 (G := Chr (ptV k (cv w))) t3) y
  exact this
theorem conjugate_selfTwist_rank_of_hypotheses (I : In) : RkT := rkT I
theorem cuspt (I : In) (F : Fl) : TensorCuspidalityTwoPrimes := cuspT I F
theorem conj_place_selfTwist (I : In) : SelfTwistConjugatePlace := selfTwistConjugatePlace_of_inputs I
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
section loc
variable {x : Pt}
theorem re_eq_zero_of_nu_pow_eq_one {t : ℂ} {n : ℕ} (hn : n ≠ 0) (h : nu x t ^ n = 1) : t.re = 0 := by
  obtain ⟨π, hπ⟩ := E.F.ex_pi x.v
  have e1 : ‖(nu x t π : ℂ)‖ = ‖(π : x.K)‖ ^ t.re := norm_nu t π
  have e2 : ‖(π : x.K)‖ = SymplecticTransfer.qv x.v ^ (-E.F.od π) := SymplecticTransfer.norm_of_val x.v (E.F.valued_eq_exp_neg_ord₂ _)
  rw [hπ] at e2
  have q1 : 1 < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ _
  have r0 : 0 < ‖(π : x.K)‖ := by rw [e2]; positivity
  have r1 : ‖(π : x.K)‖ < 1 := by
    rw [e2, zpow_neg, zpow_one]; exact inv_lt_one_of_one_lt₀ q1
  have e3 : ((nu x t π : ℂˣ) : ℂ) ^ n = 1 := by
    have := congrArg (fun f : Chr x => ((f π : ℂˣ) : ℂ)) h
    simpa using this
  have e4 : ‖((nu x t π : ℂˣ) : ℂ)‖ = 1 := by
    have := congrArg (fun z : ℂ => ‖z‖) e3
    simp only [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 this
  rw [e1] at e4
  have e5 := congrArg Real.log e4
  rw [Real.log_rpow r0, Real.log_one] at e5
  exact (mul_eq_zero.1 e5).resolve_right (Real.log_ne_zero_of_pos_of_ne_one r0 r1.ne)
theorem card_le_one_of_shifted_chars_le {T : Multiset (Cl x)} {Z M : Multiset ℂ} (hZ : Z ≠ 0)
    (hT : ∀ z, T.count (ch (nu x z)⁻¹) = (Z.map (nu x)).count (nu x z))
    (hM : (M.bind fun t => Z.map fun z => ch (nu x (t - z))) ≤ T) : M.card ≤ 1 ∧ ∀ t ∈ M, t.re = 0 := by
  let D : Multiset (Chr x) := M.bind fun t => Z.map fun z => nu x (t - z)
  have e1 : D.map ch = M.bind fun t => Z.map fun z => ch (nu x (t - z)) := by
    simp [D, Multiset.map_bind, Multiset.map_map]
  have le : D ≤ (Z.map (nu x)).map (·⁻¹) := Multiset.le_iff_count.2 fun e => by
    by_cases m : e ∈ D
    · obtain ⟨t, -, m⟩ := Multiset.mem_bind.1 m
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
      have c1 : D.count (nu x (t - z)) = (D.map ch).count (ch (nu x (t - z))) := (Multiset.count_map_eq_count' _ _ charClass_injective _).symm
      have e2 : nu x (t - z) = (nu x (z - t))⁻¹ := by rw [← nu_neg]; congr 1; ring
      rw [c1, e1]
      refine (Multiset.count_le_of_le _ hM).trans ?_
      rw [e2, hT]
      exact (Multiset.count_map_eq_count' (fun y : Chr x => y⁻¹) _ (fun a b h => MonoidHom.ext fun u => by
        have := DFunLike.congr_fun h u
        simpa using this) _).ge
    · simp [Multiset.count_eq_zero_of_notMem m]
  have cD : D.card = M.card * Z.card := by
    simp [D, Multiset.card_bind, Multiset.map_const', Multiset.sum_replicate]
  have cE : ((Z.map (nu x)).map (·⁻¹)).card = Z.card := by simp
  have cz : 0 < Z.card := Multiset.card_pos.2 hZ
  have c1 : M.card ≤ 1 := by
    have := Multiset.card_le_card le
    rw [cD, cE] at this
    by_contra h
    push Not at h
    nlinarith
  refine ⟨c1, fun t ht => ?_⟩
  have c2 : M.card = 1 := le_antisymm c1 (Multiset.card_pos_iff_exists_mem.2 ⟨t, ht⟩)
  have eD : D = (Z.map (nu x)).map (·⁻¹) := Multiset.eq_of_le_of_card_le le (by rw [cD, cE, c2, one_mul])
  obtain ⟨t', rfl⟩ := Multiset.card_eq_one.1 c2
  obtain rfl := Multiset.mem_singleton.1 ht
  have p := congrArg Multiset.prod eD
  have e3 : D = Z.map fun z => nu x t * (nu x z)⁻¹ := by
    simp only [D, Multiset.singleton_bind]
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [sub_eq_add_neg, nu_add, nu_neg]
  rw [e3, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_map] at p
  have : nu x t ^ Z.card = 1 := mul_eq_right.1 p
  exact re_eq_zero_of_nu_pow_eq_one cz.ne' this
theorem FF_map_thc_tw_singleton_eq_count (S : Multiset (Cl x)) (a : Cl x) (χ : Chr x) : FF ((S.map mirrorClass).map (tw χ)) {a} 0 = S.count (tw χ a) := by
  have h := LocalBaseChange₃.map_classDual_twist_inv_classDual χ⁻¹ S
  have e0 : (χ⁻¹)⁻¹ = χ := by ext u; simp
  have e1 : χ⁻¹ * χ = 1 := by ext u; simp
  rw [e0] at h
  rw [rankinSelbergPoleOrder_zero, ← scalarProduct_map_classDual, h]
  simp only [Multiset.map_singleton, mirrorClass_mirrorClass]
  rw [classScalarProduct_comm]
  have e : ip {a} (S.map (tw χ⁻¹)) = (S.map (tw χ⁻¹)).count a := by simp [ip]
  have e2 : tw χ⁻¹ (tw χ a) = a := by rw [tw_tw, e1, tw_one]
  rw [e]
  conv_lhs => rw [← e2]
  rw [Multiset.count_map_eq_count' _ _ (tw_inj _)]
end loc
section
variable {K : Fld} [NumberField K]
theorem isobaricSupport_absTwist (B : Isob K) (w : Pl K) (y : ℝ) : isobaricSupport (twA y B) w = (isobaricSupport B w).map (tw (nu _ y)) := by
  simp only [isobaricSupport, twA, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π _ => ?_
  show supp (localComponentClass (π.f.twAbs y) w) = _
  rw [localComponent_twAbs, supp_tw (nu_cont _) (by rw [rank_localComponent]; exact π.2)]
theorem supI_U (π : CF K) (w : Pl K) : isobaricSupport {π} w = (isobaricSupport {U π} w).map (tw (nu _ (yy π))) := by
  have e : localComponentClass π.f w = tw (nu _ (yy π)) (localComponentClass (uu π) w) := by
    have := localComponent_twAbs (uu π) w (yy π)
    rwa [← f_eq π] at this
  rw [support_singleton_eq_local_support, support_singleton_eq_local_support, e, supp_tw (nu_cont _) (by rw [rank_localComponent]; exact π.2)]
  rfl
theorem count_inv_char_isobaricSupport_eq_count_twist (I : In) {ρ Q : CF K} {Bm : Isob K} (uρ : ρ.f.Unitary) (uQ : Q.f.Unitary) (W : IsWeakTensorProduct₂ (dualI {ρ}) {Q} Bm) {w : Pl K}
    (cu : Cu (localComponentClass Q.f w)) {χ : Chr (ptV K w)} (kχ : Continuous χ) :
    (isobaricSupport Bm w).count (ch χ⁻¹) = (isobaricSupport {ρ} w).count (tw χ (localComponentClass Q.f w)) := by
  obtain ⟨c, hc⟩ := I.weakProductFinitePlacesNonunitary₂ K (dualI {ρ}) {Q} Bm (unitary_dual (unit_one.2 uρ)) (unit_one.2 uQ) W
  have key := I.chSupp (ptV K w) (ψv w) (isobaricSupport Bm w) (isobaricSupport (dualI {ρ}) w) (isobaricSupport {Q} w) (c w) (psi_good w) (cus_supI_isobaric _ _)
    (cus_supI_isobaric _ _) (cus_supI_isobaric _ _) (hc w).1 (fun χ kχ => by simpa only [isobaricTwistedLocalGamma, isobaricSupport_one] using (hc w).2 χ kχ) χ kχ
  rw [key, LocalBaseChange₃.isobaricSupport_isobaricDual_eq_map I.glob, support_singleton_eq_local_support Q, cu.supp, FF_map_thc_tw_singleton_eq_count]
theorem count_twist_of_noUnramifiedSelfTwist {w : Pl K} {a : Cl (ptV K w)} (st : NoUnramifiedSelfTwist a) (Z : Multiset ℂ) (z : ℂ) :
    (Z.map fun z => tw (nu _ z) a).count (tw (nu _ z) a) = (Z.map (nu (ptV K w))).count (nu _ z) := by
  rw [Multiset.count_map, Multiset.count_map]
  refine congrArg _ (Multiset.filter_congr fun z' _ => ⟨fun e => ?_, fun e => by rw [e]⟩)
  have e1 : tw (nu _ (z - z')) a = a := by
    have := congrArg (tw (nu _ (-z'))) e
    rwa [tw_tw, tw_tw, ← nu_add, ← nu_add, neg_add_cancel, nu_zero, tw_one, add_comm, ← sub_eq_add_neg] at this
  have e2 := st _ e1
  rw [sub_eq_add_neg, nu_add, nu_neg] at e2
  exact mul_inv_eq_one.1 e2
theorem count_unramifiedChar_isobaricSupport (I : In) {A : Isob K} {Q : CF K} (uQ : Q.f.Unitary) (Bm : CF K → Isob K) (hB : ∀ π ∈ A, IsWeakTensorProduct₂ (dualI {U π}) {Q} (Bm π))
    {w : Pl K} (cu : Cu (localComponentClass Q.f w)) (st : NoUnramifiedSelfTwist (localComponentClass Q.f w)) {Z : Multiset ℂ}
    (hA : isobaricSupport A w = Z.map fun z => tw (nu _ z) (localComponentClass Q.f w)) (z : ℂ) :
    (isobaricSupport (A.bind fun π => twA (-(yy π)) (Bm π)) w).count (ch (nu _ z)⁻¹) = (Z.map (nu (ptV K w))).count (nu _ z) := by
  have step : ∀ π ∈ A, (isobaricSupport (twA (-(yy π)) (Bm π)) w).count (ch (nu _ z)⁻¹) = (isobaricSupport {π} w).count (tw (nu _ z) (localComponentClass Q.f w)) := fun π m => by
    have e1 : ch (nu (ptV K w) z)⁻¹ = tw (nu _ ((-(yy π) : ℝ) : ℂ)) (ch (nu _ (z - yy π))⁻¹) := by
      rw [twist_charClass, ← nu_neg, ← nu_neg, ← nu_add]; congr 2; push_cast; ring
    have e2 : tw (nu (ptV K w) z) (localComponentClass Q.f w) = tw (nu _ (yy π)) (tw (nu _ (z - yy π)) (localComponentClass Q.f w)) := by
      rw [tw_tw, ← nu_add]; congr 2; ring
    rw [isobaricSupport_absTwist, e1, Multiset.count_map_eq_count' _ _ (tw_inj _), count_inv_char_isobaricSupport_eq_count_twist I (unitaryNormalisation_unitary π) uQ (hB π m) cu (nu_cont _),
      supI_U π w, e2, Multiset.count_map_eq_count' _ _ (tw_inj _)]
  have e0 : isobaricSupport (A.bind fun π => twA (-(yy π)) (Bm π)) w = A.bind fun π => isobaricSupport (twA (-(yy π)) (Bm π)) w := by
    simp only [isobaricSupport, Multiset.bind_assoc]
  have e3 : isobaricSupport A w = A.bind fun π => isobaricSupport {π} w := by
    simp only [isobaricSupport, Multiset.singleton_bind]
  rw [e0, Multiset.count_bind, Multiset.map_congr rfl step, ← Multiset.count_bind, ← e3, hA, count_twist_of_noUnramifiedSelfTwist st]
theorem isobaricSupport_eq_of_pole (I : In) {x m : CF K} {w : Pl K} {Z : Multiset ℂ} (hx : isobaricSupport {x} w = Z.map fun z => ch (nu _ z)) (c : ℝ)
    (h : od (uu m) x.f ((c : ℂ) + ((yy m : ℝ) : ℂ)) ≠ 0) :
    c + yy m = 1 ∧ isobaricSupport {m} w = Z.map fun z => ch (nu _ ((yy m : ℂ) - z)) := by
  have h' : ((c : ℂ) + ((yy m : ℝ) : ℂ)).re = 1 ∧ RankinSelbergTheory.Du (uu m) x.f ((c : ℂ) + ((yy m : ℝ) : ℂ)).im := by
    by_contra hc
    exact h (if_neg hc)
  obtain ⟨h1, h2⟩ := h'
  have him : ((c : ℂ) + ((yy m : ℝ) : ℂ)).im = 0 := by simp
  rw [him] at h2
  have e : dualI {U m} = {x} := (BaseChangeAndInduction.UnitarityOfLifts.dual_shift_zero_iff_isobaricDual_eq (U m) x).1 h2
  have e1 : (isobaricSupport {U m} w).map mirrorClass = isobaricSupport {x} w := by rw [← LocalBaseChange₃.isobaricSupport_isobaricDual_eq_map I.glob, e]
  have e2 : isobaricSupport {U m} w = (isobaricSupport {x} w).map mirrorClass := by
    rw [← e1, Multiset.map_map]
    simp [mirrorClass_mirrorClass]
  refine ⟨by simpa using h1, ?_⟩
  rw [supI_U, e2, hx, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]
  rw [classDual_character, twist_charClass, sub_eq_add_neg, nu_add, nu_neg]
theorem od_cusp_le_one {n m : ℕ} (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) (c : ℂ) : od π π' c ≤ 1 := by
  unfold od; split_ifs <;> omega
theorem sum_map_eq_card_filter_of_le_one {α : Type} (B : Multiset α) (f : α → ℕ) (hf : ∀ a, f a ≤ 1) : (B.map f).sum = (B.filter fun a => f a ≠ 0).card := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    by_cases h : f a = 0
    · simp [Multiset.filter_cons_of_neg, h, ih]
    · have : f a = 1 := by have := hf a; omega
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons_of_pos (p := fun a => f a ≠ 0) B h, Multiset.card_cons, this]; omega
end
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
variable {K : Fld} [NumberField K]
set_option maxHeartbeats 1000000 in
theorem unitary_and_card_le_one_of_count (I : In) (A B : Isob K) (x : CF K) (ux : x.f.Unitary) {w : Pl K} {Z : Multiset ℂ} (hZ : Z ≠ 0)
    (hx : isobaricSupport {x} w = Z.map fun z => ch (nu _ z))
    (hEq : ∀ᶠ v in cofinite, eulerPolynomial₂ (tens (satI A v) ((satI A v).map (starRingEnd ℂ))) = eulerPolynomial₂ (tens (satI B v) (sat (x.f.loc v))))
    (hC : ∀ᶠ v in cofinite, ‖(satI A v).prod‖ = 1)
    (hT : ∀ z, (isobaricSupport B w).count (ch (nu _ z)⁻¹) = (Z.map (nu (ptV K w))).count (nu _ z)) : Unit A ∧ A.card ≤ 1 := by
  have hG := I.glob
  have hE := I.exp
  by_cases hA : A = 0
  · subst hA
    exact ⟨fun π m => by simp at m, by simp⟩
  have gS : ∀ᶠ w in cofinite, ∀ π ∈ A, ((uu π).loc w).Sph := by
    have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  obtain ⟨w0, hw0, hw0'⟩ := (gS.and hC).exists
  have hsum := BaseChangeAndInduction.UnitarityOfLifts.sum_y hG hE A w0 hw0 hw0'
  obtain ⟨π₀, m₀⟩ := Multiset.exists_mem_of_ne_zero hA
  let i0 : A.toEnumFinset := ⟨(π₀, 0), BaseChangeAndInduction.UnitarityOfLifts.mem_enum A π₀ m₀⟩
  obtain ⟨is, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : A.toEnumFinset => yy i.1.1) ⟨i0, Finset.mem_univ _⟩
  have hy : ∀ i : A.toEnumFinset, yy is.1.1 ≤ yy i.1.1 := fun i => hmin i (Finset.mem_univ _)
  have hyA : ∀ π ∈ A, yy is.1.1 ≤ yy π := fun π m => hy ⟨(π, 0), BaseChangeAndInduction.UnitarityOfLifts.mem_enum A π m⟩
  have rkp : ∀ i : A.toEnumFinset, (0 : ℝ) < i.1.1.rk := fun i => by exact_mod_cast i.1.1.2
  have hneg : yy is.1.1 ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < ∑ i : A.toEnumFinset, yy i.1.1 * i.1.1.rk :=
      Finset.sum_pos (fun i _ => mul_pos (hc.trans_le (hy i)) (rkp i)) ⟨i0, Finset.mem_univ _⟩
    linarith
  let c : ℝ := 1 - 2 * yy is.1.1
  have PM := od_dual_le_sum_od I A B x ux hEq c fun π m π' m' => by
    have := hyA π m
    have := hyA π' m'
    simp only [c]; linarith
  let f : CF K → ℕ := fun m => od (uu m) x.f ((c : ℂ) + ((yy m : ℝ) : ℂ))
  have hf : ∀ a, f a ≤ 1 := fun a => od_cusp_le_one _ _ _
  have eM : ∑ m : B.toEnumFinset, od (uu m.1.1) x.f ((c : ℂ) + ((yy m.1.1 : ℝ) : ℂ)) = (B.filter fun m => f m ≠ 0).card :=
    (BaseChangeAndInduction.UnitarityOfLifts.enum_sum B f).trans (sum_map_eq_card_filter_of_le_one B f hf)
  rw [eM] at PM
  have Plow : ∑ i : A.toEnumFinset, (if yy i.1.1 = yy is.1.1 then 1 else 0) ≤
      ∑ p : A.toEnumFinset × A.toEnumFinset, od (uu p.1.1.1) (uu p.2.1.1).dual ((c : ℂ) + ((yy p.1.1.1 + yy p.2.1.1 : ℝ) : ℂ)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · have e : ((c : ℂ) + ((yy i.1.1 + yy i.1.1 : ℝ) : ℂ)) = ((1 : ℝ) : ℂ) := by
        rw [h]; simp only [c]; push_cast; ring
      refine le_trans ?_ (Finset.single_le_sum (f := fun j : A.toEnumFinset => od (uu i.1.1) (uu j.1.1).dual
        ((c : ℂ) + ((yy i.1.1 + yy j.1.1 : ℝ) : ℂ))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      simp only [e, BaseChangeAndInduction.UnitarityOfLifts.od_uu_dual_one_eq_one]; exact le_rfl
    · exact Nat.zero_le _
  let Bf := B.filter fun m => f m ≠ 0
  let Mm : Multiset ℂ := Bf.map fun m => ((yy m : ℝ) : ℂ)
  have mf : ∀ m ∈ Bf, f m ≠ 0 := fun m h => (Multiset.mem_filter.1 h).2
  have hM : (Mm.bind fun t => Z.map fun z => ch (nu _ (t - z))) ≤ isobaricSupport B w := by
    have e1 : (Mm.bind fun t => Z.map fun z => ch (nu (ptV K w) (t - z))) = isobaricSupport Bf w := by
      rw [Multiset.bind_map, isobaricSupport]
      refine Multiset.bind_congr fun m h => ?_
      rw [← support_singleton_eq_local_support, (isobaricSupport_eq_of_pole I hx c (mf m h)).2]
    have e2 : isobaricSupport Bf w + isobaricSupport (B.filter fun m => ¬ f m ≠ 0) w = isobaricSupport B w := by
      conv_rhs => rw [← Multiset.filter_add_not (fun m => f m ≠ 0) B]
      exact (Multiset.add_bind _ _ _).symm
    rw [e1, ← e2]
    exact Multiset.le_add_right _ _
  obtain ⟨c1, c2⟩ := card_le_one_of_shifted_chars_le hZ hT hM
  have cM : Mm.card = Bf.card := Multiset.card_map _ _
  have p1 : 1 ≤ ∑ i : A.toEnumFinset, (if yy i.1.1 = yy is.1.1 then 1 else 0) :=
    le_trans (by simp) (Finset.single_le_sum (f := fun i : A.toEnumFinset => if yy i.1.1 = yy is.1.1 then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ is))
  have b1 : 1 ≤ Bf.card := p1.trans (Plow.trans PM)
  obtain ⟨m, hm⟩ := Multiset.card_pos_iff_exists_mem.1 b1
  have y0 : yy m = 0 := by
    have := c2 _ (Multiset.mem_map_of_mem _ hm)
    simpa using this
  have cm := (isobaricSupport_eq_of_pole I hx c (mf m hm)).1
  have ym : yy is.1.1 = 0 := by
    simp only [c] at cm
    linarith
  have ally : ∀ i : A.toEnumFinset, yy i.1.1 = 0 := fun i => by
    have nn : ∀ i : A.toEnumFinset, 0 ≤ yy i.1.1 * i.1.1.rk := fun i => mul_nonneg (ym ▸ hy i) (rkp i).le
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => nn i).1 hsum i (Finset.mem_univ _)
    exact (mul_eq_zero.1 hz).resolve_right (rkp i).ne'
  refine ⟨fun π hπ => ?_, ?_⟩
  · have h0 : yy π = 0 := ally ⟨(π, 0), BaseChangeAndInduction.UnitarityOfLifts.mem_enum A π hπ⟩
    rw [f_eq π, h0, Complex.ofReal_zero, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]; exact unitaryNormalisation_unitary π
  · have e : ∑ i : A.toEnumFinset, (if yy i.1.1 = yy is.1.1 then 1 else 0) = A.card := by
      rw [Finset.sum_congr rfl fun i _ => if_pos (by rw [ally i, ym])]
      simp [Multiset.card_toEnumFinset]
    have := Plow.trans PM
    rw [e] at this
    have c3 : Bf.card ≤ 1 := cM ▸ c1
    exact this.trans c3
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
theorem map_tens_of_map_mul (φ : ℂ → ℂ) (h : ∀ a b, φ (a * b) = φ a * φ b) (s t : Multiset ℂ) :
    (tens s t).map φ = tens (s.map φ) (t.map φ) := by
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, h]
theorem tens_assoc₂ (s t r : Multiset ℂ) : tens (tens s t) r = tens s (tens t r) := by
  simp only [tens, Multiset.bind_assoc, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, mul_assoc]
theorem tens_prod (s t : Multiset ℂ) : (tens s t).prod = s.prod ^ t.card * t.prod ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [tens]
  | cons a s ih =>
    have e : tens (a ::ₘ s) t = t.map (a * ·) + tens s t := by simp [tens]
    rw [e, Multiset.prod_add, ih, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id',
      Multiset.prod_cons, Multiset.card_cons, mul_pow, pow_succ]
    ring
variable {K : Fld} [NumberField K]
theorem isobaricSatake_absTwist_eq_tens (I : In) {π Q : CF K} {Bm : Isob K} {v : Pl K} (hs : ((uu π).loc v).Sph) (hW : satI Bm v = tens (satI (dualI {U π}) v) (satI {Q} v))
    (s1 : SphI Bm v) (s2 : SphI (twA (-(yy π)) Bm) v) :
    satI (twA (-(yy π)) Bm) v = tens ((sat (π.f.loc v)).map (·⁻¹)) (sat (Q.f.loc v)) := by
  have hq := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
  have h0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (show SymplecticTransfer.qv v ≠ 0 by linarith)
  have e1 : satI (dualI {U π}) v = (sat ((uu π).loc v)).map (·⁻¹) := by
    have := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp (uu π) π.2 (unitaryNormalisation_unitary π) v hs).2
    have e0 : dualI {U π} = {cf (uu π).dual π.2} := rfl
    rw [e0, isobaric_satake_singleton]; exact this
  have e2 : ((SymplecticTransfer.qv v : ℂ) ^ (-(((-(yy π) : ℝ)) : ℂ))) = ((SymplecticTransfer.qv v : ℂ) ^ (-((yy π : ℝ) : ℂ)))⁻¹ := by
    rw [← Complex.cpow_neg]; congr 1; push_cast; ring
  rw [isobaricSatake_absTwist I _ s1 s2, hW, e1, isobaric_satake_singleton, (BaseChangeAndInduction.UnitarityOfLifts.satake_eq_map_unitaryNormalisation I.glob I.exp π v hs).2, e2]
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => ?_
  rw [mul_inv]; ring
theorem unitary_and_card_le_one_of_noUnramifiedSelfTwist (I : In) {x Q : CF K} {A : Isob K} (ux : x.f.Unitary) (uQ : Q.f.Unitary) (W : IsWeakTensorProduct₂ {x} {Q} A) {w : Pl K}
    (hB : ∀ π ∈ A, ∃ B, IsWeakTensorProduct₂ (dualI {U π}) {Q} B) {Z : Multiset ℂ} (hZ : Z ≠ 0) (hx : isobaricSupport {x} w = Z.map fun z => ch (nu _ z))
    (cu : Cu (localComponentClass Q.f w)) (st : NoUnramifiedSelfTwist (localComponentClass Q.f w)) (hA : isobaricSupport A w = Z.map fun z => tw (nu _ z) (localComponentClass Q.f w)) :
    Unit A ∧ A.card ≤ 1 := by
  have hG := I.glob
  have hE := I.exp
  have ex : ∀ π, ∃ B, π ∈ A → IsWeakTensorProduct₂ (dualI {U π}) {Q} B := fun π => by
    by_cases m : π ∈ A
    · exact (hB π m).imp fun _ h _ => h
    · exact ⟨0, fun h => (m h).elim⟩
  choose Bm hBm using ex
  let B : Isob K := A.bind fun π => twA (-(yy π)) (Bm π)
  have hT := count_unramifiedChar_isobaricSupport I uQ Bm (fun π m => hBm π m) cu st hA
  have ev : ∀ᶠ v in cofinite, ∀ π ∈ A, ((uu π).loc v).Sph ∧ satI (Bm π) v = tens (satI (dualI {U π}) v) (satI {Q} v) ∧
      SphI (Bm π) v ∧ SphI (twA (-(yy π)) (Bm π)) v := by
    have := (Filter.eventually_all_finset A.toFinset).2 fun π hπ =>
      (BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (U π)).and ((hBm π (Multiset.mem_toFinset.1 hπ)).and ((sph_ev I (Bm π)).and (sph_ev I (twA (-(yy π)) (Bm π)))))
    exact this.mono fun v hv π hπ => hv π (Multiset.mem_toFinset.2 hπ)
  have sx := BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG x
  have sQ := BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG Q
  have key : ∀ v, (∀ π ∈ A, ((uu π).loc v).Sph ∧ satI (Bm π) v = tens (satI (dualI {U π}) v) (satI {Q} v) ∧
      SphI (Bm π) v ∧ SphI (twA (-(yy π)) (Bm π)) v) → satI B v = tens ((satI A v).map (·⁻¹)) (sat (Q.f.loc v)) := fun v h => by
    have e : satI B v = A.bind fun π => tens ((sat (π.f.loc v)).map (·⁻¹)) (sat (Q.f.loc v)) := by
      rw [isobaricSatake_bind]
      exact Multiset.bind_congr fun π m => isobaricSatake_absTwist_eq_tens I (h π m).1 (h π m).2.1 (h π m).2.2.1 (h π m).2.2.2
    rw [e]
    simp only [tens, satI, Multiset.map_bind, Multiset.bind_assoc]
  refine unitary_and_card_le_one_of_count I A B x ux hZ hx ?_ ?_ hT
  · filter_upwards [ev, sx, sQ, W] with v hv hsx hsQ hW
    rw [isobaric_satake_singleton, isobaric_satake_singleton] at hW
    have c1 := BaseChangeAndInduction.UnitarityOfLifts.sat_conj hE x.f x.2 ux v hsx
    have c2 := BaseChangeAndInduction.UnitarityOfLifts.sat_conj hE Q.f Q.2 uQ v hsQ
    have e1 : (satI A v).map (starRingEnd ℂ) = (satI A v).map (·⁻¹) := by
      rw [hW, map_tens_of_map_mul _ (map_mul _), map_tens_of_map_mul (·⁻¹) mul_inv, c1, c2]
    rw [e1, key v hv, tens_assoc₂, b7_tens_comm (sat (Q.f.loc v)), ← hW, b7_tens_comm]
  · filter_upwards [sx, sQ, W] with v hsx hsQ hW
    rw [isobaric_satake_singleton, isobaric_satake_singleton] at hW
    rw [hW, tens_prod, norm_mul, norm_pow, norm_pow, BaseChangeAndInduction.UnitarityOfLifts.norm_prod_sat hG hE x.f x.2 ux v hsx,
      BaseChangeAndInduction.UnitarityOfLifts.norm_prod_sat hG hE Q.f Q.2 uQ v hsQ]
    simp
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso)
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy xu U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem absTwist_unitaryPart (π : CF k) : twF (yy π) (U π) = π := by
  show cf ((uu π).twAbs (yy π : ℝ)) π.2 = π
  rw [← f_eq π]; rfl
theorem U_twF (y : ℝ) (ξ : CF k) (u : ξ.f.Unitary) : U (twF y ξ) = ξ := by
  have : Nonempty (Pl k) := inferInstance
  let w₀ : Pl k := Classical.arbitrary _
  let r : ℝ := y + xu (twF y ξ)
  have e : uu (twF y ξ) = ξ.f.twAbs (r : ℂ) := by
    show (ξ.f.twAbs (y : ℂ)).twAbs (xu (twF y ξ) : ℂ) = _
    rw [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_tw]; simp only [r]; push_cast; rfl
  have p : 0 < dm (localComponentClass ξ.f w₀) := by rw [rank_localComponent]; exact ξ.2
  have e1 := cc_unit (unitaryNormalisation_unitary (twF y ξ)) w₀
  have e2 := ex_tw_nu p (cc_unit u w₀) r
  have e3 : localComponentClass (uu (twF y ξ)) w₀ = tw (nu _ (r : ℂ)) (localComponentClass ξ.f w₀) := by rw [e]; exact localComponent_twAbs _ _ _
  rw [e3] at e1
  have r0 : r = 0 := by
    have := ex_uniq (by rwa [rank_class_twist (nu_cont _)]) e1 e2
    linarith
  show cf (uu (twF y ξ)) ξ.2 = ξ
  rw [e, r0, Complex.ofReal_zero, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]; rfl
def sumTwistedBaseChange (Bρ : CF k → Isob k') (A : Isob k) : Isob k' := A.bind fun ρ => twA (yy ρ) (Bρ ρ)
theorem wbc_sumTwistedBaseChange (I : In) (h : k ≤ k') {Bρ : CF k → Isob k'} (hw : ∀ ρ, WBC h {U ρ} (Bρ ρ)) (A : Isob k) : WBC h A (sumTwistedBaseChange Bρ A) := by
  have H : ∀ ρ ∈ A.toFinset, ∀ᶠ w in cofinite, satI (twA (yy ρ) (Bρ ρ)) w = (satI {ρ} (und h w)).map (· ^ fd h w) := fun ρ _ => by
    have := isobaricSatake_absTwist_of_isWeakBaseChange I h (U ρ) (yy ρ) (hw ρ)
    rwa [absTwist_unitaryPart] at this
  filter_upwards [(Filter.eventually_all_finset _).2 H] with w hw
  rw [sumTwistedBaseChange, isobaricSatake_bind, satI, Multiset.map_bind]
  refine Multiset.bind_congr fun ρ m => ?_
  have := hw ρ (Multiset.mem_toFinset.2 m)
  rwa [isobaric_satake_singleton] at this
theorem isobaricSupport_sumTwistedBaseChange {w : Pl k'} {v : Pl k} {c : (ptV k' w).K ≃+* (ptV k v).K} (hc : IsNormPreservingLocalIso c) {Bρ : CF k → Isob k'} {A : Isob k}
    (hs : ∀ ρ ∈ A, isobaricSupport (Bρ ρ) w = (isobaricSupport {U ρ} v).map (pull c.toRingHom)) : isobaricSupport (sumTwistedBaseChange Bρ A) w = (isobaricSupport A v).map (pull c.toRingHom) := by
  have e0 : isobaricSupport (sumTwistedBaseChange Bρ A) w = A.bind fun ρ => isobaricSupport (twA (yy ρ) (Bρ ρ)) w := by
    simp only [sumTwistedBaseChange, isobaricSupport, Multiset.bind_assoc]
  have e3 : isobaricSupport A v = A.bind fun π => isobaricSupport {π} v := by
    simp only [isobaricSupport, Multiset.singleton_bind]
  rw [e0, e3, Multiset.map_bind]
  refine Multiset.bind_congr fun ρ m => ?_
  rw [isobaricSupport_absTwist, hs ρ m, supI_U ρ v, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => (pull_twist_nu hc _ a).symm
theorem exists_of_mem_sumTwistedBaseChange {Bρ : CF k → Isob k'} {A : Isob k} {π : CF k'} (h : π ∈ sumTwistedBaseChange Bρ A) : ∃ ρ ∈ A, ∃ ξ ∈ Bρ ρ, π = twF (yy ρ) ξ := by
  obtain ⟨ρ, m, h⟩ := Multiset.mem_bind.1 h
  obtain ⟨ξ, mξ, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨ρ, m, ξ, mξ, rfl⟩
theorem card_le_sum_map_of_one_le {α : Type} (A : Multiset α) (g : α → ℕ) (h : ∀ a ∈ A, 1 ≤ g a) : A.card ≤ (A.map g).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    have := ih fun b m => h b (Multiset.mem_cons_of_mem m)
    have := h a (Multiset.mem_cons_self _ _)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega
theorem unitary_and_card_le_one_of_sumTwistedBaseChange {Bρ : CF k → Isob k'} {A : Isob k} (hne : ∀ ρ, Bρ ρ ≠ 0) (uB : ∀ ρ, Unit (Bρ ρ)) (w₀ : Pl k') (U1 : Unit (sumTwistedBaseChange Bρ A))
    (c1 : (sumTwistedBaseChange Bρ A).card ≤ 1) : Unit A ∧ A.card ≤ 1 := by
  refine ⟨fun ρ m => ?_, ?_⟩
  · obtain ⟨ξ, mξ⟩ := Multiset.exists_mem_of_ne_zero (hne ρ)
    have u1 := U1 (twF (yy ρ) ξ) (Multiset.mem_bind.2 ⟨ρ, m, Multiset.mem_map_of_mem _ mξ⟩)
    have p : 0 < dm (localComponentClass ξ.f w₀) := by rw [rank_localComponent]; exact ξ.2
    have e1 := cc_unit u1 w₀
    have e2 := ex_tw_nu p (cc_unit (uB ρ ξ mξ) w₀) (yy ρ)
    have e3 : localComponentClass (twF (yy ρ) ξ).f w₀ = tw (nu _ ((yy ρ : ℝ) : ℂ)) (localComponentClass ξ.f w₀) := localComponent_twAbs _ _ _
    rw [e3] at e1
    have y0 : yy ρ = 0 := by
      have := ex_uniq (by rwa [rank_class_twist (nu_cont _)]) e1 e2
      linarith
    rw [f_eq ρ, y0, Complex.ofReal_zero, AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]; exact unitaryNormalisation_unitary ρ
  · refine le_trans ?_ c1
    rw [sumTwistedBaseChange, Multiset.card_bind]
    refine card_le_sum_map_of_one_le _ _ fun ρ _ => ?_
    have e : (twA (yy ρ) (Bρ ρ)).card = (Bρ ρ).card := Multiset.card_map _ _
    show 1 ≤ (twA (yy ρ) (Bρ ρ)).card
    rw [e]; exact Multiset.card_pos.2 (hne ρ)
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso)
theorem allUnitaryChars_map_pull {x y : Pt} {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) {S : Multiset (Cl x)} (hS : AllUnitaryChars S) : AllUnitaryChars (S.map (pull c.toRingHom)) := fun d m => by
  obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨χ, k, n, rfl⟩ := hS a ma
  exact ⟨cU c χ, k.comp (units_map_cont h), fun u => n _, pull_character_class χ⟩
theorem exists_split_place_pull (I : In) (F : Fl) {k k₁ : Fld} [NumberField k] [NumberField k₁] [IsCMField k] [IsCMField k₁] {s σ ξ}
    (C : CycExt k k₁ 2 s σ ξ) (hk : IsUnramifiedCMField k) (ok : Ok C.le) {u : Pl k} {N : ℕ} {a} (hN : N.Prime) (h2 : N ≠ 2) (ai : AIt u N a)
    (hu : SplitIn C.le u) : ∃ (w₁ : Pl k₁) (e : (ptV k u).K ≃+* (ptV k₁ w₁).K), und C.le w₁ = u ∧ IsSplitCompletionIso (incl C.le) u w₁ e ∧
      AIt w₁ N (pull e.symm.toRingHom a) := by
  obtain ⟨cu, dma, M, i1, i2, s₀, σ₀, η, C₀, w₀, π₀, A₀, ok₀, hov, hη, uπ₀, cπ₀, uA₀, wA₀, pA₀⟩ := ai
  have hw₀ : und C₀.le w₀ = u := mem_placesOver₅.1 (hov ▸ Finset.mem_singleton_self w₀)
  have p2 := Nat.prime_two
  have P := F.places
  obtain ⟨i3, i4, t, t₁, τ, τ₁, D, D₁, obj581, okD₁, -⟩ := F.comp k M k₁ N 2 s₀ σ₀ η s σ ξ C₀ C hN p2 h2 hk ok₀ ok
  obtain ⟨w₂, hw₂⟩ := exists_placeUnder_eq D₁.le w₀
  have hw₁ : und C.le (und D.le w₂) = u := by
    rw [← placeUnder_trans C.le D.le w₂, show und (C.le.trans D.le) w₂ = und (C₀.le.trans D₁.le) w₂ from rfl, placeUnder_trans C₀.le D₁.le w₂, hw₂, hw₀]
  have lξ : lch ξ u = 1 := (splitIn_iff P C p2 u).1 hu
  have ns₀ : ¬ SplitIn C₀.le u := (not_splitIn_iff_placesOver_eq_singleton P C₀ hN u).2 ⟨w₀, hov⟩
  have nsD : ¬ SplitIn D.le (und D.le w₂) := fun sp => by
    have e1 := (splitIn_iff P D hN _).1 sp
    rw [localCharacter_nmH_eq_characterCompNorm hw₁] at e1
    obtain ⟨i, hi⟩ := (characterCompNorm_eq_one_iff P C p2 hw₁ (continuous_heckeChar_localChar η u)).1 e1
    have e : (1 : Chr (ptV k u)) ^ i = 1 := by ext b; simp
    rw [lξ, e] at hi
    exact ns₀ ((splitIn_iff P C₀ hN u).2 hi)
  obtain ⟨w₃, h3⟩ := (not_splitIn_iff_placesOver_eq_singleton P D hN _).1 nsD
  have e₃ : w₂ = w₃ := by
    have : w₂ ∈ ov D.le (und D.le w₂) := mem_placesOver₅.2 rfl
    rwa [h3, Finset.mem_singleton] at this
  subst e₃
  have spD₁ : SplitIn D₁.le w₀ := (splitIn_iff P D₁ p2 w₀).2 (by rw [localCharacter_nmH_eq_characterCompNorm hw₀, lξ]; exact characterCompNorm_one ..)
  obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn P C p2 hw₁ hu
  obtain ⟨e₂, he₂⟩ := exists_isSplitCompletionIso_of_splitIn P D₁ p2 hw₂ spD₁
  have tp := TP_of_split_place P C p2 hw₁ hu he
  have tp₂ := TP_of_split_place P D₁ p2 hw₂ spD₁ he₂
  obtain ⟨T₁, uT₁, wT₁, xT₁⟩ := I.bc k k₁ 2 s σ ξ C p2 hk ok.1 {π₀} (unit_one.2 uπ₀)
  have s₁ : isobaricSupport T₁ (und D.le w₂) = {pull e.symm.toRingHom a} := by
    rw [xT₁ u _ e he, support_singleton_eq_local_support, cπ₀, cu.supp, Multiset.map_singleton]
  obtain ⟨π₂, rfl, cπ₂⟩ := one_of_sup I (cuspidal_pull_class tp.symm cu) s₁
  have uπ₂ := unit_one.1 uT₁
  obtain ⟨A₂, uA₂, wA₂, -⟩ := I.bc k₁ _ N t τ _ D hN ok.1 obj581.1 {π₂} uT₁
  obtain ⟨A₃, uA₃, wA₃, xA₃⟩ := I.bc M _ 2 t₁ τ₁ _ D₁ p2 ok₀.1 okD₁.1 A₀ uA₀
  have W2 := ((I.wops k k₁ C.le {π₀} 0 {π₂} 0).2 wT₁).2.2.2.2.2 _ D.le A₂ wA₂
  have W3 := ((I.wops k M C₀.le {π₀} 0 A₀ 0).2 wA₀).2.2.2.2.2 _ D₁.le A₃ wA₃
  have e23 : A₂ = A₃ := I.smo _ A₂ A₃ uA₂ uA₃ (by
    filter_upwards [W2, W3] with v a b
    exact a.trans b.symm)
  have pA₂ : AllUnitaryChars (isobaricSupport A₂ w₂) := by
    rw [e23, xA₃ w₀ w₂ e₂ he₂]; exact allUnitaryChars_map_pull tp₂.symm pA₀
  have hunr : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le η).Unr (und D.le w₂) := fun x hx => by
    have := characterCompNorm_of_unramified hw₁ (χ := lch η u) hη x hx
    rwa [← localCharacter_nmH_eq_characterCompNorm hw₁] at this
  exact ⟨_, e, hw₁, he, cuspidal_pull_class tp.symm cu, (rank_pull_class tp.symm a).trans dma, _, i3, i4, t, τ, _, D, w₂, π₂, A₂, obj581, h3, hunr, uπ₂, cπ₂,
    uA₂, wA₂, pA₂⟩
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
theorem nu_eq_one_of_order_eq_zero {x : Pt} (z : ℂ) {b : x.Kˣ} (h : WeilDeligneTheory.F.od b = 0) : nu x z b = 1 := E.normQuasicharacter_eq_one_of_valued_eq_one z (WeilDeligneTheory.F.completion_ord_eq_iff.1 h)
theorem exists_quadratic_step_twist_ne (I : In) (F : Fl) (q2 : QuadraticExtensionWithCharacter) {k : Fld} [NumberField k] [IsCMField k] (hk : IsUnramifiedCMField k) (x : CF k) (Bd Us : Finset (Pl k))
    (hx : ∀ v ∉ Bd, (x.f.loc v).Sph) : ∃ (k₁ : Fld) (_ : NumberField k₁) (_ : IsCMField k₁) (s σ ξ : _) (C : CycExt k k₁ 2 s σ ξ),
      Ok C.le ∧ twI ξ {x} ≠ {x} ∧ (∀ v ∈ Bd, SplitIn C.le v ∧ ∀ w, und C.le w = v → Split w) ∧ ∀ v ∈ Us, SplitIn C.le v := by
  have sf := (F.split k k k le_rfl le_rfl).2.2.2.2
  have inf := sf.2.1
  obtain ⟨t, ht, hn⟩ := inf.exists_notMem_finset ((Bd ∪ Us) ∪ (Bd ∪ Us).image cv)
  have h1 : t ∉ Bd ∪ Us := fun m => hn (Finset.mem_union_left _ m)
  have h2 : cv t ∉ Bd ∪ Us := fun m => hn (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, m, (sf.1 t).1⟩))
  obtain ⟨η, kη, e2, u₀, o₀, n₀⟩ := exists_ramified_quadratic_character (ptV k t)
  obtain ⟨k₁, i1, i2, s, σ, ξ, C, ok, hξ, hB, hU⟩ := q2 k Bd Us t η hk ht h1 h2 kη e2
  refine ⟨k₁, i1, i2, s, σ, ξ, C, ok, fun e => ?_, hB, hU⟩
  have e1 : cf (x.f.tw ξ) x.2 = x := Multiset.singleton_inj.1 e
  have e3 : tw η (localComponentClass x.f t) = localComponentClass x.f t := by
    have := localComponent_twist x.f t ξ
    rw [show lch ξ t = η from hξ] at this
    rw [← this]
    exact congrArg (fun π : CF k => localComponentClass π.f t) e1
  obtain ⟨-, Z, -, hZ⟩ := (I.glob k _ x.f t x.2).2.2.2.2.2.2.2.2.2.1 (hx t fun m => h1 (Finset.mem_union_left _ m))
  have p : 0 < dm (localComponentClass x.f t) := by rw [rank_localComponent]; exact x.2
  have e4 := supp_tw kη p
  rw [e3, hZ] at e4
  have ne : Z ≠ 0 := fun z0 => by
    rw [z0] at hZ
    exact TensorLocalData.supp_ne p (by simpa using hZ)
  obtain ⟨z, mz⟩ := Multiset.exists_mem_of_ne_zero ne
  have m1 : ch (nu (ptV k t) z) ∈ (Z.map fun z => ch (nu (ptV k t) z)) := Multiset.mem_map_of_mem _ mz
  rw [e4] at m1
  obtain ⟨_, m2, e5⟩ := Multiset.mem_map.1 m1
  obtain ⟨z', -, rfl⟩ := Multiset.mem_map.1 m2
  rw [twist_charClass] at e5
  have e6 := charClass_injective e5
  have e7 := DFunLike.congr_fun e6 u₀
  rw [MonoidHom.mul_apply, nu_eq_one_of_order_eq_zero _ o₀, nu_eq_one_of_order_eq_zero _ o₀, mul_one] at e7
  exact n₀ e7
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
set_option maxHeartbeats 1000000 in
theorem cuspQ_of_tenQ_of_quad2 (I : In) (F : Fl) (tq : TensorPrimeRankInducedType) (q2 : QuadraticExtensionWithCharacter) : TensorCuspidalOfNoSelfTwist := by
  intro k _ _ u u' N a x Q A z hBase hN h2 su ai ux uQ cQ sx cu st hA W
  have hk : IsUnramifiedCMField k := hBase.1
  have hG := I.glob
  have p2 := Nat.prime_two
  have P := F.places
  have gA : ∀ᶠ w in cofinite, ∀ π ∈ A, ((uu π).loc w).Sph := by
    have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have fin := Filter.eventually_cofinite.1 ((BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG x).and ((BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG Q).and gA))
  let Bd : Finset (Pl k) := fin.toFinset
  have hBd : ∀ v ∉ Bd, (x.f.loc v).Sph ∧ (Q.f.loc v).Sph ∧ ∀ π ∈ A, ((uu π).loc v).Sph := fun v hv => by
    by_contra h
    exact hv (fin.mem_toFinset.2 h)
  obtain ⟨k₁, _, _, s, σ, ξ, C, ok, nfix, hB, hU⟩ := exists_quadratic_step_twist_ne I F q2 hk x Bd {u, u'} fun v hv => (hBd v hv).1
  have hM := ok.1
  have tw₁ : Tower ∅ k k₁ := Tower.step k k k₁ 2 s σ ξ C (Tower.refl k) p2 hM fun v =>
    (ok.2 v).elim Or.inl fun h => Or.inr (Or.inr ⟨h, by simp⟩)
  have hBase₁ : Base k₁ := (F.tower ∅ k k₁ tw₁).2.2.2.2 hBase
  have hb : ∀ A : Isob k, Unit A → ∃ A', Unit A' ∧ WBC C.le A A' ∧ IsExactAtSplitPlaces C.le A A' := fun A uA => I.bc k k₁ 2 s σ ξ C p2 hk hM A uA
  choose Bρ uB wB xB using fun ρ : CF k => hb {U ρ} (unit_one.2 (unitaryNormalisation_unitary ρ))
  obtain ⟨X', uX', wX', xX'⟩ := hb {x} (unit_one.2 ux)
  have c1 : X'.card = 1 := ((I.desc k k₁ 2 s σ ξ C p2 hk hM).1 x X' (unit_one.2 ux) uX' wX').1 nfix
  obtain ⟨x₁, rfl⟩ := Multiset.card_eq_one.1 c1
  have ux₁ : x₁.f.Unitary := unit_one.1 uX'
  have spu : SplitIn C.le u := hU u (by simp)
  have spu' : SplitIn C.le u' := hU u' (by simp)
  obtain ⟨w₁, e₁, hw₁, he₁, ai₁⟩ := exists_split_place_pull I F C hk ok hN h2 ai spu
  have tp₁ := TP_of_split_place P C p2 hw₁ spu he₁
  have cua := ai₁.1
  obtain ⟨T, uT, wT, xT⟩ := hb {Q} (unit_one.2 uQ)
  have cuz := ai.1.tw (nu_cont (x := ptV k u) z)
  have sT : isobaricSupport T w₁ = {tw (nu _ z) (pull e₁.symm.toRingHom a)} := by
    rw [xT u w₁ e₁ he₁, support_singleton_eq_local_support, cQ, cuz.supp, Multiset.map_singleton, pull_twist_nu tp₁.symm]
  obtain ⟨Q₁, rfl, cQ₁⟩ := one_of_sup I (cua.tw (nu_cont _)) sT
  have uQ₁ : Q₁.f.Unitary := unit_one.1 uT
  obtain ⟨w, hw⟩ := exists_placeUnder_eq C.le u'
  obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn P C p2 hw spu'
  have tp := (TP_of_split_place P C p2 hw spu' he).symm
  have cu₁ : Cu (pull e.symm.toRingHom (localComponentClass Q.f u')) := cuspidal_pull_class tp cu
  have sQ₁ : isobaricSupport {Q₁} w = {pull e.symm.toRingHom (localComponentClass Q.f u')} := by
    rw [xT u' w e he, support_singleton_eq_local_support, cu.supp, Multiset.map_singleton]
  obtain ⟨Q₂, e₂, cQ₂⟩ := one_of_sup I cu₁ sQ₁
  obtain rfl := Multiset.singleton_inj.1 e₂
  obtain ⟨-, Z, -, hZ⟩ := (hG k _ x.f u' x.2).2.2.2.2.2.2.2.2.2.1 sx
  have px : 0 < dm (localComponentClass x.f u') := by rw [rank_localComponent]; exact x.2
  have Z0 : Z ≠ 0 := fun z0 => by
    rw [z0] at hZ
    exact TensorLocalData.supp_ne px (by simpa using hZ)
  have hx₁ : isobaricSupport {x₁} w = Z.map fun z => ch (nu _ z) := by
    rw [xX' u' w e he, support_singleton_eq_local_support, hZ, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [pull_character_class, nu_pull tp]
  have hA' : isobaricSupport A u' = Z.map fun z => tw (nu _ z) (localComponentClass Q.f u') := by
    rw [hA, support_singleton_eq_local_support, hZ, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [centralChar_charClass (nu_cont _)]
  have hA₁ : isobaricSupport (sumTwistedBaseChange Bρ A) w = Z.map fun z => tw (nu _ z) (localComponentClass Q₁.f w) := by
    rw [isobaricSupport_sumTwistedBaseChange tp fun ρ _ => xB ρ u' w e he, hA', Multiset.map_map, cQ₂]
    exact Multiset.map_congr rfl fun z _ => pull_twist_nu tp z _
  have st₁ : NoUnramifiedSelfTwist (localComponentClass Q₁.f w) := fun y hy => by
    rw [cQ₂, ← pull_twist_nu tp] at hy
    have h1 := st y (pull_inj e.symm hy)
    refine MonoidHom.ext fun b => ?_
    rw [← nu_map_of_isometry tp y b, h1]; rfl
  have W₁ : IsWeakTensorProduct₂ {x₁} {Q₁} (sumTwistedBaseChange Bρ A) := wten_of_weak_base_change C.le W wX' wT (wbc_sumTwistedBaseChange I C.le wB A)
  have hB₁ : ∀ π ∈ sumTwistedBaseChange Bρ A, ∃ B, IsWeakTensorProduct₂ (dualI {U π}) {Q₁} B := fun π m => by
    obtain ⟨ρ, mρ, ξ', mξ, rfl⟩ := exists_of_mem_sumTwistedBaseChange m
    have uξ := uB ρ ξ' mξ
    rw [U_twF _ _ uξ]
    refine tq k₁ w₁ N _ (dualI {ξ'}) Q₁ z hBase₁ hN ?_ ai₁ (unitary_dual (unit_one.2 uξ)) uQ₁ cQ₁ fun v => ?_
    · exact (F.split k k₁ k₁ C.le le_rfl).2.2.2.2.2.2 w₁ (hw₁ ▸ su)
    · by_cases sv : Split v
      · exact .inl sv
      · refine .inr ?_
        have nb : und C.le v ∉ Bd := fun mb => sv ((hB _ mb).2 v rfl)
        have g := hBd _ nb
        have a1 := ((((I.locS k k₁ 2 s σ ξ C p2 hk hM {U ρ} (Bρ ρ) (unit_one.2 (unitaryNormalisation_unitary ρ)) (uB ρ)).2 (wB ρ)).2 v).1
          (isobaric_spherical_singleton_iff.2 (g.2.2 ρ mρ))).1
        have a2 := ((((I.locS k k₁ 2 s σ ξ C p2 hk hM {Q} {Q₁} (unit_one.2 uQ) uT).2 wT).2 v).1 (isobaric_spherical_singleton_iff.2 g.2.1)).1
        refine ⟨?_, isobaric_spherical_singleton_iff.1 a2⟩
        exact isobaric_spherical_singleton_iff.2 (BaseChangeAndInduction.UnitarityOfLifts.sat_dual hG I.exp ξ'.f ξ'.2 uξ v (a1 ξ' mξ)).1
  obtain ⟨uA₁, cA₁⟩ := unitary_and_card_le_one_of_noUnramifiedSelfTwist I ux₁ uQ₁ W₁ hB₁ Z0 hx₁ (cQ₂ ▸ cu₁) st₁ hA₁
  have hne : ∀ ρ, Bρ ρ ≠ 0 := fun ρ z0 => by
    have := ((I.wops k k₁ C.le {U ρ} 0 (Bρ ρ) 0).2 (wB ρ)).2.1
    rw [z0] at this
    have r0 : rank (0 : Isob k₁) = 0 := by simp [rank]
    rw [r0, rank_one] at this
    exact ρ.2.ne this
  obtain ⟨uA, cA⟩ := unitary_and_card_le_one_of_sumTwistedBaseChange hne uB w uA₁ cA₁
  have rA : rank A = x.rk * Q.rk := by rw [rkT I k _ _ _ W, rank_one, rank_one]
  have nz : A ≠ 0 := fun z0 => by
    have r0 : rank (0 : Isob k) = 0 := by simp [rank]
    rw [z0, r0] at rA
    exact (Nat.mul_pos x.2 Q.2).ne rA
  have c2 : A.card = 1 := le_antisymm cA (Multiset.card_pos.2 nz)
  obtain ⟨σ₀, rfl⟩ := Multiset.card_eq_one.1 c2
  exact ⟨σ₀, unit_one.1 uA, rfl⟩
end AutomorphicTensorProduct
end
end
