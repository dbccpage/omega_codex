import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.SczechRelation
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.Unfolding
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.WeightLimit
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
local notation:10000 n "!" => Nat.factorial n
open ArtinSoluble.L.Op (IsThetaAdmissible IsForm frac)
open ArtinSoluble.L.Op.Ker (kr sqf isForm_squareForm herm_squareForm)
open ArtinSoluble.Z.K.Katz (bx pe padicEmb_eq_padicEmbHom padicEmbHom_algebraMap)
open ArtinSoluble.C.Zeta (UnitsAt hecke)
open ArtinSoluble.C.Zeta.MixedLevelCochains (Setup IsFund GlobalUnits)
open ArtinSoluble.C.Zeta.Flip (transform)
open ArtinSoluble.C.Zeta.MixedLevelCochains (DividesAt)
variable {E : Type} [Field E] [NumberField E] {U : Set (Unit → Af E)}
  {p a b c : ℕ} [hp : Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {μ : Set (Af E) → Witt p} {m : Set (Unit → Af E) → Witt p}

variable (X) in
def ann (a b c : ℕ) : Set (Unit → Af E) := box X.conn (a : Unit → Af E) (p : E) ∩ (box X.connᶜ 0 (b : E) \ box X.connᶜ 0 (c : E))

theorem not_dvd_digit (h : a ∈ Finset.Ico 1 p) : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.1 h).1 (Finset.mem_Ico.1 h).2

theorem exists_ω (X : CMTypeData E p) (s) : ∃ ω, ‖X.Ω s / X.ι ω‖ = 1 := by
  have d : DenseRange X.ι := (X.j.surjective.range_comp ((↑) : PadicAlgCl p → ℂ_[p])).symm.subst (motive := Dense) UniformSpace.Completion.denseRange_coe
  refine (d.exists_dist_lt (X.Ω s) (norm_pos_iff.2 (X.Ω_ne_zero s))).imp fun ω h => ?_
  rw [dist_eq_norm'] at h
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rw [sub_add_cancel, max_eq_right h.le] at this
  simp [this, X.Ω_ne_zero]

theorem not_dvd_succ : ¬ p ∣ 1 + p := by simp [hp.1.ne_one]

variable (q : IsQuad X χ)
include q

theorem mem_ann {y} : y ∈ ann X a b c ↔ ‖pe X (sg X) (y ()) - a‖ ≤ ‖(p : ℂ_[p])‖ ∧
    (∀ w ∉ X.conn, val w (y ()) ≤ w.valuation E b) ∧ ¬ ∀ w ∉ X.conn, val w (y ()) ≤ w.valuation E c := by
  refine and_congr ?_ (by simp only [Set.mem_diff, mem_box, Unique.forall_iff]; simp)
  simpa [mem_box, conn_eq q.rank, val_nat, Unique.forall_iff] using (norm_pe_le_iff_val_le X (y () - a) p).symm

theorem norm_ann (n : ¬ p ∣ a) {y} (h : y ∈ ann X a b c) : ‖pe X (sg X) (y ())‖ = 1 := norm_near ((mem_ann q).1 h).1 (ArtinSoluble.C.Zeta.MixedLevelCochains.norm_coprime n)

theorem test_ann (n : ¬ p ∣ a) [NeZero b] [NeZero c] : IsTest (punct X.conn) (ann X a b c) := by
  have cl : IsClopen (ann X a b c) := (isClopen_box _ _ (NeZero.ne _)).inter ((isClopen_box _ _ (NeZero.ne _)).diff (isClopen_box _ _ (NeZero.ne _)))
  refine ⟨(isCompact_box 0 1).of_isClosed_subset cl.1 fun y h => mem_box_one.2 fun _ w => ?_, cl.2, fun y h => punct_unit.2 ⟨fun e => ?_, fun e => ?_⟩⟩
  · by_cases m : w ∈ X.conn
    · rw [show w = pr X from (conn_eq q.rank).subset m, ← (val (pr X)).map_one, ← norm_pe_le_iff_val_le, norm_ann q n h]; simp
    · exact (((mem_ann q).1 h).2.1 w m).trans (ArtinSoluble.C.Zeta.HeckeSeries₂.val_nat w b)
  · simpa [pe_idem_conn_eq_one q, norm_ann q n h] using congrArg (‖pe X (sg X) ·‖) e
  · exact ((mem_ann q).1 h).2.2 fun w m => by rw [val_eq, show ev w (y ()) = 0 by simpa [ev_idem, m] using congrArg (ev w) e]; simp

variable (h : IsKatz X μ) (hm : IsPow X.conn μ m)
include h hm

theorem pow_act (γ : GL Unit E) (t : IsTest (punct X.conn) U) : χ γ.det * m (act X.conn γ '' U) = m U := by
  have e {U} (t : IsTest (punct X.conn) U) : m U = eis X std 1 U := by
    have t : IsTest (Set.univ.pi fun _ => punct X.conn) U := t.mono fun y h _ _ => punct_unit.1 h
    rw [← pow_moment q h hm t, ← integ_one hm.dist t]; congr 2; ext; simp [poly]
  refine Subtype.ext ?_
  have ne : sg X (γ.val () ()) ≠ 0 := by simpa using γ.det_ne_zero
  rw [Subring.coe_mul, e t, e (U := act X.conn γ '' U) (t.image (actHomeomorph _ γ) fun _ => (act_mem_punct _ γ _).2),
    eis_act q γ (H' := fun i => (((Complex.normSq (sg X (γ.val () ())))⁻¹ : ℝ) : ℂ) • std i) (fun i z w => ?_) 1 U, _root_.map_one]
  · simp only [eis, theta, ArtinSoluble.L.Op.gauss_scale std fun _ : Unit => inv_pos.2 (Complex.normSq_pos.2 ne)]
  have := (map_ne_zero (starRingEnd ℂ)).2 ne
  simp [herm, std, mulVec, dotProduct, ← Complex.mul_conj]; field_simp

theorem ann_act (n : ¬ p ∣ a) [NeZero b] [NeZero c] : m (ann X a b c) = a * m (ann X 1 (a * b) (a * c)) := by
  have a0 : a ≠ 0 := fun e => n (e ▸ dvd_zero _)
  have one := ArtinSoluble.C.Zeta.MixedLevelCochains.norm_coprime n
  obtain ⟨γ, e, e'⟩ : ∃ γ : GL Unit E, γ.val () () = a ∧ γ⁻¹.val () () = (a : E)⁻¹ := ⟨.scalar _ (.mk0 a (by simpa)), rfl, rfl⟩
  rw [← pow_act q h hm γ (test_ann q n)]
  refine congrArg₂ _ (Subtype.ext (by rw [eps_eq q, finitePlace_mk_prime q.rank q.split]; simp [e, one])) (congrArg m (Set.ext ((actHomeo X.conn γ).surjective.forall.2 fun y => ?_)))
  have x : pe X (sg X) (act X.conn γ y ()) = (a : ℂ_[p])⁻¹ * pe X (sg X) (y ()) := by
    simpa [pe_idem_conn_eq_one q, pair, -coe_units_inv, e', padicEmbHom_algebraMap] using congrArg (pe X (sg X)) (act_x X.conn γ y ())
  have l (b : ℕ) : (∀ w ∉ X.conn, val w (act X.conn γ y ()) ≤ w.valuation E (a * b : ℕ)) ↔ ∀ w ∉ X.conn, val w (y ()) ≤ w.valuation E b := forall₂_congr fun w m => by
    rw [val_eq, show ev w (act X.conn γ y ()) = ev w (a * y ()) by simpa [ev_idem, m, pair, e] using congrArg (ev w) (act_l X.conn γ y ()), ← val_eq,
      Nat.cast_mul, _root_.map_mul, _root_.map_mul, val_nat]
    exact mul_le_mul_iff_right₀ (by simpa [zero_lt_iff])
  rw [coe_actHomeo, (act_injective _ _).mem_set_image, mem_ann q, mem_ann q, l, l, x, Nat.cast_one, inv_mul_eq_div, div_sub_one (by simpa), norm_div, one, div_one]

theorem ann_add (b c) [NeZero b] [NeZero c] : m (ann X 1 1 (b * c)) = m (ann X 1 1 b) + m (ann X 1 b (b * c)) := by
  have s {a b : ℕ} (h : a ∣ b) : box X.connᶜ (0 : Unit → Af E) (b : E) ⊆ box X.connᶜ 0 (a : E) := fun y k i w m => (k i w m).trans (ArtinSoluble.C.Zeta.HeckeSeries₂.val_dvd w h)
  rw [← hm.dist.mono (fun y h _ _ => punct_unit.1 h) _ _ (test_ann q hp.1.not_dvd_one) (test_ann q hp.1.not_dvd_one) (Set.disjoint_left.2 fun y h k => h.2.2 k.2.1)]
  simp only [ann, ← Set.inter_union_distrib_left, Set.diff_union_diff_cancel (s (one_dvd b)) (s (dvd_mul_right b c))]

theorem ann_near (n : ¬ p ∣ a) : ‖integ m ((ann X a 1 (1 + p)).indicator fun y => (pe X (sg X) (y ()))⁻¹) - m (ann X 1 1 (1 + p))‖ ≤ ‖(p : ℂ_[p])‖ := by
  have : NeZero a := ⟨fun e => n (e ▸ dvd_zero _)⟩
  have ne (y) (h : y ∈ ann X a 1 (1 + p)) := norm_ne_zero_iff.1 ((norm_ann q n h).trans_ne one_ne_zero)
  refine near_trans (meas_near (a := (a : ℂ_[p])⁻¹) (isDist_integ m) (test_ann q n) (.inv₀ (by fun_prop) ne) (norm_nonneg _) fun y h => ?_) ?_
  · rw [Pi.inv_apply, inv_sub_inv (ne y h) (NeZero.ne _), norm_div, norm_sub_rev]
    simpa [norm_ann q n h, ArtinSoluble.C.Zeta.MixedLevelCochains.norm_coprime n] using ((mem_ann q).1 h).1
  have e := ann_act q h hm (b := 1) (c := a) not_dvd_succ
  rw [show ann X (1 + p) 1 a = ann X 1 1 a from Set.ext fun y => by
    simp only [mem_ann q]; exact and_congr_left' ⟨fun h => near_trans h (by simp), fun h => near_trans h (by simp)⟩] at e
  have e1 := ann_add q h hm a (1 + p)
  have e2 := ann_add q h hm (1 + p) a
  simp only [mul_one, mul_comm _ a, Nat.cast_add, Nat.cast_one] at e e2
  rw [integ_one hm.dist ((test_ann q n).mono fun y h _ _ => punct_unit.1 h), ann_act q h hm n, mul_one,
    show m (ann X 1 a (a * (1 + p))) = m (ann X 1 1 (1 + p)) - p * m (ann X 1 (1 + p) (a * (1 + p))) by linear_combination e2 - e1 - e]
  simpa [NeZero.ne a] using mul_le_of_le_one_right (norm_nonneg (p : ℂ_[p])) (ArtinSoluble.Z.K.Witt.norm_le _)

open Classical ArtinSoluble.C.Zeta in
theorem class_number : ∃ u : ℤˣ, integ m ((⋃ a ∈ Finset.Ico 1 p, ann X a 1 (1 + p)).indicator fun y => (pe X (sg X) (y ()))⁻¹) =
    (u : ℤ) * ((1 - (p : ℂ_[p])⁻¹) * ArtinSoluble.P.padicLogarithm (1 + p : ℂ_[p])) := by
  have hV (v : ArtinSoluble.Z.K.Pl E) : v ∈ X.conn ↔ v.under (𝓞 E) ∈ X.conn := Iff.rfl
  obtain ⟨S⟩ := exists_setup (K := E) (r := 0) q hV (Module.finrank_self E)
  have σ (i) : S.σ i = sg X := RingHom.ext (σ_alg S q i)
  have unit (x : E) : (∀ v ∈ X.conn, v.valuation E x = 1) ↔ ‖X.ι (sg X x)‖ = 1 := by
    simpa [le_antisymm_iff, DividesAt, forall_and] using and_congr (dvd_conn_iff_norm_le q (c := 1) (x := x)) (dvd_conn_iff_norm_le q (c := x) (x := 1))
  obtain ⟨u, hu⟩ := MixedLevelCochains.exists_fund X.conn S.rank
  choose ω hω using exists_ω X
  obtain ⟨_, L⟩ := MixedLevelCochains.level 0 hω 1 one_ne_zero
  obtain ⟨F, L⟩ := L S u hu
  let B (b : ℕ) (z : E × UnitsAt X.conn) : ℂ := if DividesAt X.connᶜ (b : E) z.1 then 1 else 0
  have tB (N) (b : ℕ) [NeZero b] : ArtinSoluble.C.Zeta.IsTest X.conn ∅ N (B b) := ⟨b, NeZero.pos b, fun x y n => by
    simpa only [Near, DividesAt, sub_zero, Nat.cast_one] using ((DividesAt.nat b).trans (ite_ne_right_iff.1 n).1).dividesAt_mul_left (.nat b), fun x x' _ _ n _ =>
      if_congr (forall₂_congr fun v m => ⟨fun k => by simpa using Valuation.map_sub_le _ k (n v m), fun k => by simpa using Valuation.map_add_le _ k (n v m)⟩) rfl rfl,
    fun _ _ _ _ => rfl⟩
  have tφ (N) : ArtinSoluble.C.Zeta.IsTest X.conn ∅ N (B 1 - B (1 + p)) := ((MixedLevelCochains.periodicBoundedSupport_of_isTest (tB N 1)).map₂ (MixedLevelCochains.periodicBoundedSupport_of_isTest (tB N (1 + p))) (· - ·) (sub_self _)).isTest le_rfl
  have inv : IsInv (B 1 - B (1 + p)) := ⟨tφ 0, fun g h => funext fun z => by simp [B, ArtinSoluble.C.Zeta.pull, DividesAt, h _ trivial]⟩
  have t : Kron.IsTest (punct X.conn) (⋃ a ∈ Finset.Ico 1 p, ann X a 1 (1 + p)) := .biUnion fun a m => test_ann q (not_dvd_digit m)
  have lim := tendsto_moment (isDist_integ m) t (g := fun y => pe X (sg X) (y ())) (by fun_prop) fun y h =>
    have ⟨a, m, h⟩ := Set.mem_iUnion₂.1 h; norm_ann q (not_dvd_digit m) h
  have dual : (Module.Basis.singleton Unit E).traceDual = .singleton Unit E := DFunLike.ext' (Module.Basis.traceDual_eq_iff.2 (by simp))
  have mem (x l : E) : pt X.conn ((Module.Basis.singleton Unit E).traceDual.equivFun x, (Module.Basis.singleton Unit E).equivFun l) ∈
      ⋃ a ∈ Finset.Ico 1 p, ann X a 1 (1 + p) ↔ ‖X.ι (sg X x)‖ = 1 ∧ DividesAt X.connᶜ (1 : ℕ) l ∧ ¬ DividesAt X.connᶜ (1 + p : ℕ) l := by
    have ex (t : Rat E Unit) : pe X (sg X) (pt X.conn t ()) = X.ι (sg X (t.1 ())) := by simpa [pe_idem_conn_eq_one q, padicEmbHom_algebraMap] using congrArg (pe X (sg X)) (pt_x X.conn t ())
    have el (t : Rat E Unit) (b) : (∀ w ∉ X.conn, val w (pt X.conn t ()) ≤ w.valuation E b) ↔ DividesAt X.connᶜ b (t.2 ()) := forall₂_congr fun w m => by
      rw [← val_alg (t.2 ())]; simp [-val_alg, val_eq, pt, ev_idem, m]
    simp only [dual, Set.mem_iUnion₂, mem_ann q, ex, el, Module.Basis.equivFun_apply, Module.Basis.singleton_repr, exists_and_right]
    refine and_congr_left' ⟨fun ⟨a, m, h⟩ => norm_near h (MixedLevelCochains.norm_coprime (not_dvd_digit m)), fun h => ?_⟩
    obtain ⟨a, lt, k⟩ := exists_digit q (x := x) ((dvd_conn_iff_norm_le q).2 (by simp [h]))
    exact ⟨a, Finset.mem_Ico.2 ⟨Nat.pos_of_ne_zero fun e => by simpa [e, h] using k.trans_lt norm_p_lt, lt⟩, k⟩
  generalize ⋃ a ∈ Finset.Ico 1 p, ann X a 1 (1 + p) = U at *
  have rd : Reads X (.singleton Unit E) U (B 1 - B (1 + p)) := ⟨fun x l h => (unit x).2 ((mem x l).1 h).1, fun z => by
    have := (DividesAt.dvd (V := X.connᶜ) (one_dvd (1 + p))).trans (y := z.1)
    simp only [Set.indicator_apply, mem, map_inv₀, norm_inv, (unit _).1 z.2.2, inv_one, true_and, B, Pi.sub_apply, Pi.one_apply]
    clear * - this; split_ifs <;> simp_all⟩
  obtain ⟨C, sq, H⟩ := theta_cube S (.singleton Unit E) q hV hu finOneEquiv
  obtain ⟨C, rfl⟩ : ∃ u : ℤˣ, C = (u : ℤ) := by
    obtain rfl | rfl : C = 1 ∨ C = -1 := by simpa [Algebra.discr] using sq
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  obtain ⟨s, cobd⟩ := L.cobd
  have g0 : ((1 + p : ℕ) : E) ≠ 0 := NeZero.ne _
  obtain ⟨g, hg⟩ : ∃ g : UnitsAt X.conn, (g.1 : E) = (1 + p : ℕ) := ⟨⟨.mk0 _ g0, (unit _).2 (by simpa using MixedLevelCochains.norm_coprime (not_dvd_succ (p := p)))⟩, rfl⟩
  replace cobd := cobd (fun _ => g) _ 1 (MixedLevelCochains.test_map (tB 1 (1 + p)) X.ι X.ι.map_zero) (by simp [B])
  have : ArtinSoluble.C.Zeta.pull g (fun z => X.ι (B (1 + p) z)) - (fun z => X.ι (B (1 + p) z)) = X.ι ∘ (B 1 - B (1 + p)) := funext fun z => by
    simp only [ArtinSoluble.C.Zeta.pull, Pi.sub_apply, Function.comp_apply, _root_.map_sub, B, hg, Nat.cast_one, ← MixedLevelCochains.dividesAt_mul_left_iff (c := 1) g0, mul_one]
  rw [Fin.sum_univ_one, this, Subsingleton.elim (_ ∘ Fin.succAbove 0) u, Fin.val_zero, pow_zero, one_mul] at cobd
  refine ⟨C * s, (tendsto_nhds_unique_of_eventuallyEq lim ((L.tendsto hω (tφ 1) (by simp [B]) inv.2).const_mul ((C : ℤ) * Units.torsionOrder E : ℂ_[p])) ?_).trans ?_⟩
  · filter_upwards [eventually_weight E] with j ⟨w, w2, dv, e⟩
    have H := H w w2 dv U _ t.univ rd inv
    have M := pow_moment q h hm (t.mono fun y h _ _ => punct_unit.1 h) (nm S (.singleton Unit E) ^ w)
    rw [show poly X (nm S (.singleton Unit E) ^ w) = fun y => om X ^ w * pe X (sg X) (y ()) ^ w by ext; simp [poly, nm, dual, mul_pow], meas_mul,
      show std = fun _ => sumOfSquaresForm S (.singleton Unit E) 1 by ext; simp [std, sumOfSquaresForm, sqf, vecMulVec_apply], eis] at M
    rw [Fintype.sum_subsingleton _ 1] at H
    simp only [Fin.prod_univ_zero, _root_.map_one, Units.val_one, Int.cast_one, one_mul] at H
    have := omega_ne_zero₃ X
    rw [e, Nat.add_sub_cancel, ← mul_right_inj' (pow_ne_zero w this), M, H, Setup.val, Fin.prod_univ_one, res_eq S q, ← om]
    simp only [_root_.map_mul, _root_.map_intCast, _root_.map_natCast, Fintype.card_unit, pow_succ, pow_zero]; field_simp
  · have : (Units.torsionOrder E : ℂ_[p]) ≠ 0 := NeZero.ne _
    rw [cobd]; simp [Setup.reg, vol_conn q, hg]; field_simp

omit hm in
theorem hasResidue : HasResidue X.conn μ p := by
  obtain ⟨m, hm⟩ : ∃ m : Set (Unit → Af E) → _, IsPow X.conn μ m := (IsDist.exists_pi fun _ => (isSczech q h).dist).imp fun _ h => ⟨h.1, h.2⟩
  obtain ⟨u, e⟩ := class_number q h hm
  have eq {U} (t : IsTest (punct X.conn) U) : m U = μ {y | (fun _ => y) ∈ U} := by
    have t := t.image (Homeomorph.funUnique Unit (Af E)) (O' := punct X.conn) fun _ => punct_unit.1
    rw [Homeomorph.image_eq_preimage_symm] at t
    refine (congrArg m ?_).trans ((hm.pi _ fun _ => t).trans (Fintype.prod_unique _))
    exact Set.ext fun y => ⟨fun h _ _ => h, fun h => h () trivial⟩
  rw [dist_biUnion (meas_dist _ _) _ _ (fun a m => test_ann q (not_dvd_digit m)) fun a ha b hb ne => Set.disjoint_left.2 fun y h k => ne ?_] at e
  swap
  · refine Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (Padic.norm_intCast_lt_one_iff.1 ?_)) (Finset.mem_Ico.1 ha).2 (Finset.mem_Ico.1 hb).2
    rw [← norm_algebraMap' ℂ_[p], _root_.map_intCast]
    simpa using (near_trans ((norm_sub_rev _ _).trans_le ((mem_ann q).1 k).1) ((mem_ann q).1 h).1).trans_lt norm_p_lt
  have le := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun a m => ann_near q h hm (not_dvd_digit m)
  have lg := norm_padicLog_div_sub_one_le X.odd
  have p0 := NeZero.ne (p : ℂ_[p])
  rw [Finset.sum_sub_distrib, e, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_pred hp.1.pos,
    show ∀ u L x : ℂ_[p], u * ((1 - (p : ℂ_[p])⁻¹) * L) - (p - 1) * x = (1 - p) * (x - u * (L / p)) from fun _ _ _ => by field_simp; ring,
    norm_mul, norm_near (a := 1 - p) (by simp) norm_one, one_mul, eq (test_ann q hp.1.not_dvd_one), ann] at le
  push_cast at le
  refine ⟨u, ArtinSoluble.Z.WittSubring.dvd_iff.2 ((near_trans (c := (u : ℤ)) le ?_).trans_lt norm_p_lt)⟩
  rw [← mul_sub_one]
  exact (norm_mul_le_of_le (IsUltrametricDist.norm_intCast_le_one _ _) lg).trans (one_mul _).le

end ArtinAllFields.Kron.KroneckerKatzMeasure
