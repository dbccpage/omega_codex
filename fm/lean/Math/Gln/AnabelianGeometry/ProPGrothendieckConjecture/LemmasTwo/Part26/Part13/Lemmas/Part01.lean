import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.AuxiliaryLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary comapRingAut)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_character_eq_of_pow_index_eq_one {P K : Type} [Group P] [Field K] (χ : P →* K) (h : χ.ker.index ≠ 0) {x : K} (o : x ^ χ.ker.index = 1) : ∃ d, χ d = x := by
  have e : χ.ker.index = Nat.card χ.toHomUnits.range := by rw [← Subgroup.index_ker]; congr 1; ext; simp
  have := Nat.finite_of_card_ne_zero (e ▸ h)
  have := NeZero.mk h
  obtain ⟨⟨_, d, rfl⟩, g⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := χ.toHomUnits.range)
  obtain ⟨i, -, q⟩ := (show IsPrimitiveRoot (χ d) χ.ker.index by rw [e, ← g, ← Subgroup.orderOf_coe, ← orderOf_units]; exact .orderOf _).eq_pow_of_pow_eq_one o
  exact ⟨d ^ i, (map_pow ..).trans q⟩
section
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p} {κ : Qb p} {a : ℕ}
variable (ζ κ a) in
def CharacterValueCondition (w : AbsoluteValue X.T.KK ℝ) {O : Subgroup X.P} (e : O →* Multiplicative ℤ_[p]) (μ z : X.T.KK) : Prop := IsLeadApproximation X.T w X.D ζ e μ ‖κ‖ ∧ w μ ≤ ‖κ‖ ∧ w (μ ^ p ^ a - z) < ‖κ‖ ^ p ^ a
theorem characterValueCondition_sum (sm : H.InertiaFieldSmooth) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (k0 : κ ≠ 0) {w : AbsoluteValue X.T.KK ℝ} (g : ∃ y, LiesOverDiscBoundary p w y) {O : OpenSubgroup X.P} {e : O.toSubgroup →* Multiplicative ℤ_[p]} (c : Continuous e) {I : Type} [Fintype I] {μ x : I → X.T.KK}
    (h : ∀ i, w (μ i) ≤ ‖κ‖ ∧ w (μ i ^ p ^ a - x i) < ‖κ‖ ^ p ^ a) (k : ∀ᶠ m in atTop, ∃ y : I → X.T.KK, (∀ i, w (p ^ m * X.D (y i) / y i - μ i) < ‖κ‖) ∧ Km X.T ζ e m (∏ i, y i)) : CharacterValueCondition ζ κ a w e (∑ i, μ i) (∑ i, x i) := by
  classical
  obtain ⟨_, g⟩ := g
  have na := g.1.1
  have k1 := norm_pos_iff.2 k0
  obtain ⟨Y, ι, _, _, -, lw⟩ := T1.H.exists_local_inertia_pullbackTower O sm z g
  obtain ⟨s, s1⟩ := T1.H.exists_smooth_fixedField_of_isOpen lw (O := ⊤) isOpen_univ
  refine ⟨⟨c, (k.and (T1.H.eventually_val_prime_pow_mul_lt g.1 (X.D s) k1)).mono fun m ⟨⟨y, y1, y2⟩, ev⟩ y' k' => ?_⟩, Finset.induction_on (Finset.univ : Finset I) ⟨by simp, by simp [hp.out.ne_zero, k1]⟩ fun i t o q => ?_⟩
  · obtain ⟨b, rfl⟩ : ∃ b, y' = b * ∏ i, y i := ⟨_, (div_mul_cancel₀ _ y2.1).symm⟩
    have b0 := left_ne_zero_of_mul k'.1
    have db := (s1.2.2.2.2 b (subset_adjoin _ _ fun d _ => mul_right_cancel₀ y2.1 (smul_right_injective _ (pow_ne_zero _ ((z m).1.ne_zero (pow_ne_zero _ hp.out.ne_zero))) (by
      have := k'.2 (ι d); rwa [map_mul, y2.2, mul_smul_comm] at this)))).2
    rw [mul_div_assoc, logDeriv_mul_prod_eq_add_sum _ _ (fun i => Finset.prod_ne_zero_iff.1 y2.1 i (Finset.mem_univ _)) b0, mul_add, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (na _ _).trans_lt (max_lt (lt_of_le_of_lt ?_ ev) (Finset.sum_induction _ (w · < _) (fun _ _ u v => (na _ _).trans_lt (max_lt u v)) (by simpa using k0) fun i _ => mul_div_assoc _ _ (y i) ▸ y1 i))
    rw [map_mul, map_mul, map_div₀]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (w.pos b0)).2 db) (w.nonneg _)
  have l : ∀ x, w x ≤ ‖κ‖ → w (κ⁻¹ • x) ≤ 1 := fun x u => by rwa [abv_smul_eq_norm_mul_of_Nv g.1, norm_inv, inv_mul_le_one₀ k1]
  have := (T.L.absoluteValue_add_pow_sub_le_prime hp.out na (l _ (h i).1) (l _ q.1) a).trans_lt (T1.H.val_prime_pos_and_lt_one g.1).2
  rw [← smul_add, smul_pow, smul_pow, smul_pow, ← smul_sub, ← smul_sub, abv_smul_eq_norm_mul_of_Nv g.1, norm_pow, norm_inv, inv_pow, inv_mul_lt_one₀ (pow_pos k1 _)] at this
  rw [Finset.sum_insert o, Finset.sum_insert o]
  refine ⟨(na _ _).trans (max_le (h i).1 q.1), lt_of_eq_of_lt (congrArg w (by ring)) ((na _ _).trans_lt (max_lt this ((na _ _).trans_lt (max_lt (h i).2 q.2))))⟩
end
set_option maxHeartbeats 800000 in
theorem aux_statement_of_stableComplement (sm : H.InertiaFieldSmooth) (tu : SizesAndRootsOfUnity) (pg : T1.G.TamePartOfMap) (cm : T1.G.ComplementsStatement₂) : AV := by
  classical
  intro p hp X ζ z N₀ θ c md th z1 J S U N χ y A s κ a _ jI ⟨ts, kN, fq, oS, oN⟩ tz uχ pν vy hy hs ⟨μ₀, ⟨O, e, nO, oU, ⟨_, ce, _⟩, ld⟩, lp⟩ ⟨κ', ω, w1, w2, w3⟩
  simp only [one_mul, Function.comp_apply] at ld
  have ν0 : χ.ker.index ≠ 0 := fun o => pν (o ▸ dvd_zero _)
  have χ1 : ∀ d, χ d ^ χ.ker.index = 1 := fun d => (map_pow ..).symm.trans (χ.ker.pow_index_mem d)
  have n1 : ∀ {x : Qb p}, x ^ χ.ker.index = 1 → ‖x‖ = 1 := fun o => (pow_eq_one_iff_of_nonneg (norm_nonneg _) ν0).1 (by rw [← norm_pow, o, norm_one])
  have k0 : κ ≠ 0 := fun o => by simp [o, n1 w2.pow_eq_one] at w3
  have jχ : J ≤ χ.ker := fun d o => eq_one_of_pow_eq_one_of_norm_sub_one_lt₂ pν (χ1 d) (by have := jI o y vy.le; rwa [hy, show χ d • y - y = (χ d - 1) • y by rw [sub_smul, one_smul], abv_smul_eq_norm_mul_of_Nv tower_value_normalized, vy, mul_one] at this)
  let V : OpenNormalSubgroup X.P := ⟨⟨χ.ker, Subgroup.isOpen_mono uχ U.isOpen⟩, inferInstanceAs χ.ker.Normal⟩
  have cχ : ∀ d, χ (c d) = χ d := fun d => by rw [← inv_mul_cancel_right (c d) d, map_mul, show χ _ = 1 from (tu p X ζ z N₀ θ c md th z1).2.1 V d pν, one_mul]
  have mf := fun (H : Subgroup X.P) => tower_mem_fixedField_iff X.T H
  have := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ d ∈ S, CharacterValueCondition ζ κ a (cv X d) e μ (κ ^ p ^ a • y) := by
    have : ∀ q : X.P ⧸ U.toSubgroup, ∃ j, ∀ d ∈ S, q = (d⁻¹ :) → s j ∈ S ∧ d * (s j)⁻¹ ∈ U := fun q => (em (∃ d ∈ S, q = (d⁻¹ :))).elim (fun ⟨d, o, u⟩ => (hs d o).imp fun j v d' _ u' =>
      ⟨by simpa using mul_mem (inv_mem (ts.2.2.2.1 v)) o, by simpa using mul_mem (QuotientGroup.eq.1 (u'.symm.trans u)) v⟩) fun n => (hs 1 (one_mem _)).imp fun _ _ d o u => (n ⟨d, o, u⟩).elim
    choose j hj using this
    obtain ⟨m, l⟩ := (eventually_all.2 fun q => (ld (j q)).2.2).exists
    obtain ⟨Y, q⟩ := T1.H.exists_kummer_root_of_isPrimitiveRoot z ce m
    refine ⟨p ^ m * X.D Y / Y, fun d o => ?_⟩
    obtain ⟨h1, h2⟩ := hj _ d o rfl
    obtain ⟨i, i1, i2⟩ := oN.2 _ h2
    replace l := l (d⁻¹ :) Y q
    generalize j _ = j at h1 h2 i2 l
    have iS : i * s j ∈ S := mul_mem (ts.2.2.2.1 (by simpa [mul_assoc] using mul_mem (inv_mem (oN.1 i2)) h2)) h1
    have t : ∀ x ∈ fx (Qb p) X.T.af N, cv X d x = cv X (s j) x := fun x u => by
      rw [conjValuation_apply, conjValuation_apply, ← Z.mem_De_of_mem_In X (jI i1) (X.T.af (s j) x), ← towerAction_mul_apply, ← congrArg (X.T.af (i * s j)) ((mf N x).1 u _ ((kN _ i2).2 _ (inv_mem iS))), ← towerAction_mul_apply]; congr 3; group
    have na := (exists_element_for_conjugate_value (s j)).elim fun _ g => g.1.1
    have f := D.fx_antitone_subgroup nO (pow_mul_logDeriv_mem_fixedField q)
    obtain ⟨b1, b2⟩ := nonarch_le_and_pow_sub_pow_lt na (ld j).1 l (p ^ a)
    exact ⟨⟨ce, (mk_nr na (ld j).2 (((cv X (s j)).map_sub _ _).trans_lt l)).2.mono fun _ u Y q => (t _ (sub_mem (D.fx_antitone_subgroup nO (pow_mul_logDeriv_mem_fixedField q)) f)).trans_lt (u Y q)⟩, (t _ f).trans_le b1,
      (t _ (sub_mem (pow_mem f _) (smul_mem _ ((mf N y).2 fun d o => by rw [hy, show χ d = 1 from uχ (oN.1 o), one_smul])))).trans_lt (sub_add_sub_cancel _ (μ₀ ^ p ^ a) (κ ^ p ^ a • y) ▸ (na _ _).trans_lt (max_lt b2 (lp j)))⟩
  obtain ⟨W, o1, _, o2, o3⟩ := T1.G.exists_stable_open_normal_subgroup_subset ts.1 O.isOpen O.one_mem
  let O' : OpenSubgroup X.P := ⟨N ⊔ W, Subgroup.isOpen_mono le_sup_right o1⟩
  have kO : StabilisesSubgroupJointly c S.toSubgroup O'.toSubgroup := fun d o => by
    obtain ⟨n, u, w, v, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 o
    exact ⟨map_mul c n w ▸ Subgroup.mul_mem_sup (kN n u).1 (o2 w v), fun t r => conj_mul (a := n) (c := w) (b := t) ▸ Subgroup.mul_mem_sup ((kN n u).2 t r) (Subgroup.Normal.conj_mem ‹_› w v t)⟩
  have oO : O'.toSubgroup ≤ O := sup_le nO o3
  obtain ⟨S', l1, g₁, g1, e1, e2, t1⟩ := cm p X c S U ts O' (oO.trans oU) (T1.G.isOpenNormalOfPrimePowerIndex_subgroupOf₂ U.isClosed O'.isOpen (fun d o => ⟨(kO d o).1, fun t r => (kO d o).2 t (ts.2.2.2.1 r)⟩) (fq.2.1.trans le_sup_left)) kO
  have sp : ∀ u, ∃ b ∈ U, ∃ t ∈ S', ∃ i ∈ J, u = b * t * i := fun u => by
    obtain ⟨i, i1, i2⟩ := oS.2 u trivial
    obtain ⟨b, b1, t, t2, q⟩ := (T1.G.coe_sup_eq_mul_of_conj_mem fun d o t r => (ts.2.2.1 d o).2 t (l1 r)).le (((sup_comm _ _).trans e2).ge i2)
    exact ⟨b, b1, t, t2, i, i1, by rw [show b * t = _ from q, inv_mul_cancel_right]⟩
  obtain ⟨g₀, g0⟩ := exists_character_eq_of_pow_index_eq_one χ ν0 (x := (ω ^ p ^ a)⁻¹) (by rw [inv_pow, pow_right_comm, w2.pow_eq_one, one_pow, inv_one])
  obtain ⟨b, b1, g₂, g2, i, i1, rfl⟩ := sp g₀
  rw [map_mul, map_mul, show χ b = 1 from uχ b1, show χ i = 1 from jχ i1, one_mul, mul_one] at g0
  obtain ⟨g₃, pq, g3, g4⟩ := pg p X _ g₂ t1.1
  have cc : ∀ g d : X.P, χ ((MulAut.conj g * c) d) = χ d := fun g d => by
    rw [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, cχ, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  replace g3 := (g3 _ S'.isClosed).2 t1.2.1 g2
  replace g4 : χ _ = 1 := g4 V.toOpenSubgroup ⟨t1.1, fun _ _ => ⟨trivial, fun _ _ => trivial⟩, fun d o => ⟨(cc _ d).trans o, fun t _ => V.isNormal'.conj_mem d o t⟩, le_top, by rwa [Subgroup.relIndex_top_right]⟩
  rw [← mul_assoc, ← map_mul] at pq
  have gS : g₃ * g₁ ∈ S := mul_mem (l1 g3) (ts.2.2.2.1 g1)
  have gχ : χ (g₃ * g₁) = (ω ^ p ^ a)⁻¹ := by rw [map_mul, show χ g₁ = 1 from uχ g1, mul_one, ← g0, ← inv_mul_cancel_right g₃ g₂, map_mul, g4, one_mul]
  let H := S' ⊓ V.toOpenSubgroup
  have kH : ∀ d ∈ H.toSubgroup, (MulAut.conj (g₃ * g₁) * c) d ∈ H.toSubgroup := fun d o => ⟨by rw [map_mul, mul_assoc]; exact S'.toSubgroup.mul_mem (mul_mem g3 (t1.2.1 d o.1).1) (inv_mem g3), (cc _ d).trans o.2⟩
  have nH : N ≤ H := fun d o => ⟨t1.2.2.2.1 (Subgroup.mem_sup_left o), uχ (oN.1 o)⟩
  generalize g₃ * g₁ = g at pq gS gχ kH
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.1 H.isClosed.isCompact
  let C := O'.toSubgroup.subgroupOf H.toSubgroup
  have oC : IsOpen (C : Set H.toSubgroup) := O'.isOpen.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen C oC
  have := Fintype.ofFinite (_ ⧸ C)
  let ι : C →* O.toSubgroup := (H.toSubgroup.subtype.comp C.subtype).codRestrict _ fun d => oO d.2
  obtain ⟨E, cE, hE⟩ := T.K.exists_continuous_transfer_prod C oC (e.comp ι) (ce.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) Quotient.out ((congrArg Function.Bijective (funext QuotientGroup.out_eq')).mpr Function.bijective_id)
  have a1 : ∀ d ∈ S, CharacterValueCondition ζ κ a (cv X d) E (∑ q : _ ⧸ C, X.T.af q.out μ) (∑ _ : _ ⧸ C, κ ^ p ^ a • y) := fun d o => by
    have k := fun q : _ ⧸ C => hμ _ (mul_mem o (l1 q.out.2.1))
    refine characterValueCondition_sum sm z k0 (exists_element_for_conjugate_value d) cE (fun q => by simpa only [conjValuation_apply, towerAction_mul_apply, map_sub, map_pow, towerAction_smul, hy q.out, show χ q.out = 1 from q.out.2.2, one_smul] using (k q).2) ((eventually_all.2 fun q => (k q).1.2).mono fun m l => ?_)
    obtain ⟨Y, q⟩ := T1.H.exists_kummer_root_of_isPrimitiveRoot z ce m
    refine ⟨fun i => X.T.af i.out Y, fun i => by have := l i Y q; rwa [conjValuation_apply, towerAction_mul_apply, map_sub (X.T.af i.out), towerAction_pow_mul_logDeriv] at this, Finset.prod_ne_zero_iff.2 fun _ _ => (map_ne_zero _).2 q.1, fun u => ?_⟩
    obtain ⟨π, x, h1, h2⟩ := hE u
    rw [map_prod, h2, pow_appr_prod_eq_prod_pow_appr (z m).1.pow_eq_one]
    refine .trans (Finset.prod_congr rfl fun i _ => ?_) ((Finset.prod_smul ..).trans (congrArg _ (Equiv.prod_comp π _)))
    rw [← towerAction_smul, MonoidHom.comp_apply, ← q.2, ← towerAction_mul_apply, ← towerAction_mul_apply]; exact congrArg (fun t : H.toSubgroup => X.T.af t Y) (h1 i)
  have pR : ¬ p ∣ Fintype.card (_ ⧸ C) := fun o => t1.2.2.2.2 (by
    rw [← Subgroup.relIndex_mul_relIndex O'.toSubgroup H.toSubgroup S'.toSubgroup (fun d o => ⟨t1.2.2.2.1 o, uχ (oU (oO o))⟩) fun _ o => o.1]; exact (Fintype.card_eq_nat_card ▸ o).mul_right _)
  rw [Finset.sum_const, Finset.card_univ] at a1
  generalize Fintype.card (_ ⧸ C) = R at a1 pR
  let c' : Monoid.End H.toSubgroup := ((MulAut.conj g * c).toMonoidHom.comp H.toSubgroup.subtype).codRestrict _ fun d => kH d d.2
  have c1 : Continuous c' := (pq.1.comp continuous_subtype_val).subtype_mk _
  have ci : ∀ i : ℕ, Continuous (c' ^ i :) := fun i => i.rec continuous_id fun _ b => b.comp c1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = X.T.af g * θ := ⟨_, rfl⟩
  have tc : ∀ d x, θ (X.T.af d x) = X.T.af (c d) (θ x) := fun d => DFunLike.congr_fun (th.1.2.2.1 d)
  have f0 : ∀ x, Φ x = X.T.af g (θ x) := fun x => hΦ ▸ rfl
  have f1 : ∀ d x, cv X d x = cv X (c d * g⁻¹) (Φ x) := fun d x => by rw [conjValuation_apply, conjValuation_apply, f0, ← towerAction_mul_apply, inv_mul_cancel_right, ← tc, Th_value_map_eq th]
  have y0 : y ≠ 0 := fun o => by simp [o] at vy
  have ts' : ∀ {u u' : Qb p}, θ (algebraMap _ _ u) = algebraMap _ _ u' → ∀ (n : ℕ) x, θ (u ^ n • x) = u' ^ n • θ x := fun o n x => by rw [Algebra.smul_def, map_mul, map_pow, map_pow, o, Algebra.smul_def, map_pow]
  have f2 : ∀ d, cv X d (κ ^ p ^ a • y - Φ (κ ^ p ^ a • y)) < ‖κ‖ ^ p ^ a := fun d => by
    have t : ∀ d, X.T.af d (θ y) = χ d • θ y := c.surjective.forall.2 fun d => by
      obtain ⟨u, o⟩ := Md_map_constant_eq_constant md th.1.1 (χ d)
      have := (th.2 (algebraMap _ _ (χ d))).1 (X.gd.2.1 _ ▸ (n1 (χ1 d)).le)
      have d0 : χ d ≠ 0 := fun q => by simpa [q] using n1 (χ1 d)
      rw [o, ← map_sub, X.gd.2.1] at this
      rw [← tc, hy, cχ, Algebra.smul_def, map_mul, o, ← Algebra.smul_def, show u = χ d from (div_eq_one_iff_eq d0).1 (eq_one_of_pow_eq_one_of_norm_sub_one_lt₂ pν (by
        rw [div_pow, χ1, div_one]; exact (algebraMap _ X.T.KK).injective (by rw [map_pow, ← o, ← map_pow, ← map_pow, χ1, map_one, map_one])) (by rwa [div_sub_one d0, norm_div, n1 (χ1 d), div_one]))]
    have ω1 := n1 w2.pow_eq_one
    have ω0 : ω ≠ 0 := w2.ne_zero ν0
    rw [conjValuation_apply, f0, ts' w1, map_sub, towerAction_smul, towerAction_smul, towerAction_smul, t, towerAction_smul, t, hy, gχ, show _ - _ = (κ ^ p ^ a * χ d) • -((θ y - y) + ((ω ^ p ^ a)⁻¹ * ((κ' / κ) ^ p ^ a - ω ^ p ^ a)) • θ y) by rw [div_pow]; match_scalars <;> field_simp <;> ring,
      abv_smul_eq_norm_mul_of_Nv tower_value_normalized, norm_mul, n1 (χ1 d), mul_one, norm_pow, X.v.map_neg]
    exact mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.2 k0) _) ((X.gd.1 _ _).trans_lt (max_lt ((th.2 y).1 vy.le) (by
      rw [abv_smul_eq_norm_mul_of_Nv tower_value_normalized, Th_value_map_eq th, vy, mul_one, norm_mul, norm_inv, norm_pow, ω1, one_pow, inv_one, one_mul]; exact norm_pow_sub_pow_lt_one₆ ω1.le w3 _)))
  have vn : ∀ {w : AbsoluteValue X.T.KK ℝ}, NormalizedValueCondition p w → ∀ (n : ℕ) x, w (n • x) ≤ w x := fun o n x => by
    rw [← Nat.cast_smul_eq_nsmul (Qb p), abv_smul_eq_norm_mul_of_Nv o]; exact mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) (IsUltrametricDist.norm_natCast_le_one _ n)
  have a2 : ∀ i : ℕ, ∃ μ, ∀ d ∈ S, CharacterValueCondition ζ κ a (cv X d) (E.comp (c' ^ i :)) μ (R • κ ^ p ^ a • y) := fun i => i.rec ⟨_, a1⟩ fun i ⟨μ, o⟩ => ⟨Φ.symm μ, fun d u => by
    obtain ⟨o1, o2, o3⟩ := o _ (mul_mem (ts.2.1 d u).1 (inv_mem gS))
    obtain ⟨_, nv, -⟩ := exists_element_for_conjugate_value (c d * g⁻¹)
    refine ⟨⟨cE.comp (ci _), o1.2.mono fun m l Y q => ?_⟩, by rwa [f1, Φ.apply_symm_apply], ?_⟩
    · rw [f1, map_sub, Φ.apply_symm_apply, map_div₀, map_mul, map_pow, map_natCast, f0 (X.D Y), ← derivation_comm_ringAut_of_fix_coordinate (Md_map_constant_eq_constant md th.1.1) (th.1.1 _ md.1), ← T1.H.derivation_action_comm₂, ← f0]
      refine l _ ⟨(map_ne_zero _).2 q.1, fun t => ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t', c' t' = t := ((MulAut.conj g * c).surjective t.1).elim fun x r => ⟨⟨x, (T1.G.cm_iff pq H kH x).1 (r ▸ t.2)⟩, Subtype.ext r⟩
      have := congrArg Φ (q.2 t)
      rw [f0, f0, tc, ts' (tz m), towerAction_smul, ← towerAction_mul_apply, ← inv_mul_cancel_right (g * c t) g, towerAction_mul_apply, ← f0] at this
      exact this
    rw [f1, map_sub, map_pow, Φ.apply_symm_apply, map_nsmul, ← sub_add_sub_cancel _ (R • κ ^ p ^ a • y), ← smul_sub]
    exact (nv.1 _ _).trans_lt (max_lt o3 ((vn nv _ _).trans_lt (f2 _)))⟩
  choose μ' a2 using a2
  obtain ⟨_, _, sf⟩ := X.sq.2 H p hp.out
  have cp : ∀ (n : ℕ) d, ((c' ^ n) d).1 = ((MulAut.conj g * c) ^ n) d := fun n => n.rec (fun _ => rfl) fun n o d => by rw [pow_succ, pow_succ]; exact o _
  obtain ⟨M, pM, hM⟩ := B.exists_coprime_pow_fixes_padicInt_characters sf c' c1 fun W u => by
    obtain ⟨W', b, f⟩ := (mem_nhds_subtype _ _ _).1 u
    obtain ⟨Q, q⟩ := exists_openNormalSubgroup_of_eventually_nhds_one₄ (R := (· ∈ W')) b
    refine (pq.2 Q.toOpenSubgroup).imp fun m v => ⟨v.1, fun n d => f (q _ (Q.isNormal'.mem_comm (show ((c' ^ (m * n)) d).1 * d.1⁻¹ ∈ Q.toSubgroup from cp _ d ▸ n.rec (by simp) fun n o => ?_)))⟩
    rw [Nat.mul_succ, add_comm, pow_add]; simpa using mul_mem (v.2 (((MulAut.conj g * c) ^ (m * n)) d)) o
  obtain ⟨n, -, hn⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((Nat.coprime_comm.1 (hp.out.coprime_iff_not_dvd.2 fun o => (hp.out.dvd_mul.1 o).elim pM pR))) hp.out.one_lt
  let G : H.toSubgroup →* Multiplicative ℤ_[p] := ∏ i : Fin M × Fin n, E.comp (c' ^ i.1.1 :)
  have hG (d) : G d = ∏ i : Fin M × Fin n, E ((c' ^ i.1.1) d) := MonoidHom.finsetProd_apply ..
  have cG : Continuous G := (continuous_finsetProd _ fun i _ => cE.comp (ci _)).congr fun d => (hG d).symm
  have v1 : cv X 1 = X.v := AbsoluteValue.ext fun x => by rw [conjValuation_apply, map_one]; rfl
  replace a2 := fun i => v1 ▸ a2 i 1 (one_mem _)
  obtain ⟨r1, -, r2⟩ := characterValueCondition_sum sm z k0 mk_g1 cG (fun i : Fin M × Fin n => (a2 i.1).2) ((eventually_all.2 fun i : Fin M × Fin n => (a2 i.1).1.2).mono fun m l => by
    choose Y q using fun i : Fin M × Fin n => T1.H.exists_kummer_root_of_isPrimitiveRoot z (a2 i.1).1.1 m
    exact ⟨Y, fun i => l i _ (q i), Finset.prod_ne_zero_iff.2 fun i _ => (q i).1, fun u => by
      rw [map_prod, hG, pow_appr_prod_eq_prod_pow_appr (z m).1.pow_eq_one, ← Finset.prod_smul]; exact Finset.prod_congr rfl fun i _ => (q i).2 u⟩)
  obtain ⟨F, hF⟩ : ∃ F : X.P → ℤ_[p], ∀ d : H.toSubgroup, (G d).toAdd = F d := ⟨Function.extend Subtype.val (fun d => (G d).toAdd) 0, fun d => (Subtype.val_injective.extend_apply _ _ d).symm⟩
  refine ⟨g, H, F, _, pq, nH, ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp cG).congr hF), fun d o => ⟨kH d o, (hF (c' ⟨d, o⟩)).symm.trans (.trans (congrArg _ ?_) (hF ⟨d, o⟩)), fun b u => by
    rw [← hF ⟨d, o⟩, ← hF ⟨b, u⟩, ← toAdd_mul, ← map_mul, hF]; rfl⟩⟩, ⟨G, hF, r1⟩, ?_, fun τ k _ nτ => ⟨fun _ o => o.1.2, fun u o => ?_⟩⟩
  · simp only [hG, Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun _ _ => mul_right_cancel (b := E ⟨d, o⟩) ?_
    rw [Fin.prod_univ_eq_prod_range fun i => E ((c' ^ i) (c' ⟨d, o⟩)), Fin.prod_univ_eq_prod_range fun i => E ((c' ^ i) ⟨d, o⟩)]
    exact (Finset.prod_range_succ' (fun i => E ((c' ^ i) ⟨d, o⟩)) M).symm.trans ((Finset.prod_range_succ _ _).trans (congrArg _ (hM E cE _)))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_smul, mul_right_comm, ← Nat.div_add_mod' (M * R * n) p, hn, succ_nsmul, ← smul_smul] at r2
    refine lt_of_eq_of_lt (congrArg X.v (by ring)) ((X.gd.1 _ _).trans_lt (max_lt r2 ((vn tower_value_normalized (M * R * n / p) (p • κ ^ p ^ a • y)).trans_lt ?_)))
    rw [nsmul_eq_mul, map_mul, abv_smul_eq_norm_mul_of_Nv tower_value_normalized, vy, mul_one, norm_pow]
    exact mul_lt_of_lt_one_left (pow_pos (norm_pos_iff.2 k0) _) (T1.H.val_prime_pos_and_lt_one tower_value_normalized).2
  obtain ⟨b, b1, t, t2, i, i1, rfl⟩ := sp u
  obtain ⟨α, β, q⟩ := T1.G.exists_eq_pow_zpow_mul_pow_zpow_of_not_dvd t1.2.2.2.2 k t
  have x1 := zpow_mem (pow_mem t2 (p ^ k)) α
  obtain ⟨j, j1, j2⟩ := oN.2 _ (mul_mem ((ts.2.2.1 b b1).2 _ (inv_mem (l1 x1))) (oU (oO (zpow_mem (T1.G.pow_relIndex_mem_of_kp t1.2.2.1 t2) β))))
  have r : ∀ x y : X.P, t = x * y → x * (x⁻¹ * b * x⁻¹⁻¹ * y * j⁻¹) = b * t * i * (j * i)⁻¹ := fun x y e => by rw [e]; group
  replace r := r _ _ q
  refine ⟨j * i, mul_mem j1 i1, ⟨?_, χ.ker.mul_mem o (inv_mem (jχ (mul_mem j1 i1)))⟩, ?_⟩
  exacts [r ▸ S'.toSubgroup.mul_mem x1 (nH j2).1, r ▸ (LevelSubgroupAt τ k).mul_mem (zpow_mem (pow_prime_pow_mem_levelSubgroup τ k t) α) (ker_le_levelSubgroup k (nτ j2))]
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
