import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.HyperplaneChart
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.EndCoordinates
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Combinatorics
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {χ : (Af K)ˣ →* Rˣ} {a m : LeviBlockGroup n (Af K)} {b : Bool} {B B' : Set Bool} {w : Fin n → Af K} {g : GA K (n + 1)} {T T' : Set (Fin (n + 1))} {s t : List (AmalgamVertex n K)}
  {x y : AmalgamVertex n K} {H : Hyp n R X S} {F : GA K n × (Fin n → Af K) → H.W}

theorem HasBigCellCoordinates.dom (h : HasBigCellCoordinates S g w m) (X : Side p K) (b F) : EndAndLeviPositions.Dom X S n (X.pos (AmalgamFibre.lift b F) g) (X.pos F m.1) := by
  obtain ⟨y, h⟩ := h
  refine EndAndLeviPositions.dom_of_jump n.le_succ le_rfl fun v hv i l _ _ ⟨z, k, ne, up⟩ => ⟨fun j => z j.castSucc, ?_, ne, fun j u => up _ u⟩
  have e : m.1.val.map (ev v) *ᵥ (fun j => z j.castSucc) = fun j => (g.val.map (ev v) *ᵥ z) j.castSucc := by
    have := congrArg (evG v) h
    rw [evalGL_part, evalGL_part, if_pos hv, if_pos hv] at this
    rw [← val_evalGL, ← val_evalGL, this]
    funext j
    simp [mulVec, dotProduct, mul_apply, Fin.sum_univ_castSucc, up (.last n) l]
  rw [EndAndLeviPositions.mem_localSubspaceInFrame, EndAndLeviPositions.loc_eq, EndAndLeviPositions.mem_baseChange_iff₂] at k ⊢
  rw [e]
  generalize g.val.map (ev v) *ᵥ z = u at k
  intro φ
  have k := k φ
  split_ifs at k ⊢
  · rw [EndAndLeviPositions.mem_ann] at k ⊢
    exact fun f i => by simpa [dotProduct, Fin.sum_univ_castSucc] using k (Fin.snoc f 0) (by simpa [mem_lift])
  · exact k.1

theorem HasBigCellCoordinates.std (c : HasBigCellCoordinates S g w m) (h : H.Ok χ) (al : X.Allows (X.allow S (step n H.𝓘 B)) (endSub n K b) g) :
    b ∈ B ∧ IsStd S (X.pos (endSub n K b) g) (endType n b) := by
  have : NeZero n := ⟨h.pos⟩
  obtain e | e | ⟨⟨T, -, t⟩, st⟩ := al
  iterate 2
    have u := SetLike.ext_iff.1 e (Fin.snoc 1 0)
    have v := SetLike.ext_iff.1 e (Fin.snoc 0 1)
    cases b <;> simp [mem_endSub, funext_iff, Fin.forall_fin_succ'] at u v
  have dm := c.dom X b (if b then ⊤ else ⊥)
  rw [lift_end] at dm
  obtain ⟨T', t', e, k⟩ := dm.type h.lev le_rfl n.le_succ t
  have key {I : Finset ℕ} (i : I ⊆ .range n ∧ I.card = Module.finrank K (if b then ⊤ else ⊥ : CoordSubspace K n)) : I = if b then .range n else ∅ := by
    cases b
    · exact Finset.card_eq_zero.1 (i.2.trans (finrank_bot K _))
    · exact Finset.eq_of_subset_of_card_le i.1 (by simp [i.2.trans (finrank_top K (Fin n → K))])
  obtain rfl := key (EndAndLeviPositions.type_subset h.lev t')
  have k := k fun v _ => key ⟨EndAndLeviPositions.pos_subset _ _ _ _, EndAndLeviPositions.card_pos ..⟩
  obtain i | ⟨c, i, rfl⟩ := st T k
  · rw [Set.mem_setOf, ← e] at i
    cases b
    exacts [(h.proper.1 i).elim, (h.proper.2 (by simpa using i)).elim]
  obtain rfl : b = c := by have e' := e.symm; cases b <;> cases c <;> simp [endType, h.pos] at e e' ⊢
  exact ⟨i, k⟩

theorem co_cell : HasBigCellCoordinates S (X.cell b w m) (pe X b w) m := by
  have : X.nat (rad b w) = rad false (pe X b w) * rad true (pe X (!b) w) := by
    simp only [pe, AddMonoidHom.smul_apply, ← part_rad, nat_rad]
    cases b
    exacts [part_commute _ _ disjoint_compl_right _ _, rfl]
  simpa [Side.cell] using HasBigCellCoordinates.mul (S := S) (x := X.nat (rad b w)) (w := pe X b w) (m := 1) (g := levi m) (y := 0) (m' := m) ⟨_, by rw [this, map_one, mul_one]⟩ (by simp)

theorem chart_cell (hw : wild p K ⊆ S) (i : F ∈ tens a H) : chart X S χ a F (X.cell b w m) =
    if w ∈ latticeOffS S (ad b a) ∧ a.2⁻¹ * m.2 ∈ lat p 1 S then (fac X S χ m : R) • F (m.1, pe X b w) else 0 := by
  have e : part Sᶜ (X.nat (rad b w)) = part Sᶜ (rad b w) := ga_ext fun v => by
    by_cases h : v ∈ S
    · simp [h]
    · simp [h, mt (side_le X hw ·) h]
  have l : (levi a)⁻¹ * X.cell b w m ∈ lat p _ S ↔ (levi a)⁻¹ * (rad b w * levi m) ∈ lat p _ S := by simp only [Lat.mem, Side.cell, map_mul, e]
  have f := (mem_tens.1 i).2 (pe X b w)
  simp only [chart_eq hw i co_cell, l, par_mem_lat hw]
  by_cases k : a.1⁻¹ * m.1 ∈ lat p n S
  · have := f.1.2.1 _ (Lat.mem.1 k) (mix S (m.1, a.1))
    rw [show mix S (m.1, a.1) * part Sᶜ (part Sᶜ (a.1⁻¹ * m.1)) = m.1 from ga_ext fun v => by by_cases j : v ∈ S <;> simp [j]] at this
    simp only [k, true_and, this]
  · simp [k, show F (m.1, _) = 0 from f.2 _ k]

theorem chart_end (h : H.Ok χ) (e : AtEnd b s) {u} (al : g ∈ X.alive (X.allow S (step n H.𝓘 B)) (s.map (AmalgamVertex.high u))) (z : chart X S χ a F g ≠ 0) :
    b ∈ B ∧ IsStd S (X.pos (endSub n K b) g) (endType n b) :=
  let ⟨_, _, _, c, _⟩ := chart_ne z
  c.std h (al _ (shares_high e))

theorem chart_null (h : H.Ok χ) (o : Ok X S a T s) (i : x ∈ s) (z : F ∈ (H.mir χ a T).null s) :
    (chart X S χ a fun z => F (z.1, Kron.pt X.P x.t + z.2)) ∈ (H.high χ B).null (s.map (AmalgamVertex.high x.t)) := by
  refine mem_vanish.2 fun g al => by_contra fun ne => ?_
  obtain ⟨-, w, m, c, k⟩ := chart_ne ne
  refine k (z _ ⟨fun G sh => ?_, fun b e => ⟨x, i, ?_⟩⟩)
  · obtain ⟨b, l⟩ : ∃ b : Bool, ∀ y ∈ s, if b then Module.finrank K G ≤ y.k else y.k ≤ Module.finrank K G := by
      by_cases! l : ∀ y ∈ s, Module.finrank K G ≤ y.k
      · exact ⟨true, l⟩
      · obtain ⟨y, j, l⟩ := l
        exact ⟨false, fun z k => ((o z k).2.2 y j).1.trans l⟩
    exact (c.dom X b G).down h.lev (al _ (List.forall_mem_map.2 fun y j => ⟨b, G, .inr (.inr (sh _ (List.mem_map_of_mem j))), rfl, l y j⟩))
  obtain ⟨w₁, -, m₁, y, u, -, rfl⟩ := (X.isStd_iff_cell h.lev b g).1 (chart_end h e al ne).2
  rw [mul_assoc] at c
  have := congrArg (idem (sd X !b) • ·) (c.unique (co_cell.mul (y := y) (m' := 1) (by simp [part_part]))).1
  cases b <;> simpa [pe, sd, smul_smul, idem_mul, Set.inter_eq_left.2 (side_le X h.lev.wild), Set.diff_eq_compl_inter, Set.inter_left_comm _ S] using this

variable (H χ a T B) in
structure Tgt (Ψ : OrdinaryCoefficientSystem (n + 1) K R H.W) : Prop where
  ok : H.Ok χ
  valid : Ψ.Valid
  sub : ∀ s u, Ok X S a T s → ∀ F ∈ tens a H, chart X S χ a F ∈ Ψ.sub (s.map (AmalgamVertex.high u))
  act : Ψ.act = (· • ·) := by rfl
  ρ : Ψ.ρ = (H.high χ B).ρ := by rfl
  null : Ψ.null = (H.high χ B).null := by rfl

theorem tgt_high (h : H.Ok χ) : Tgt χ a B T H (H.high χ B) := { ok := h, valid := BorelIwasawa.valid_sys X, sub := fun _ _ _ _ => chart_mem h }

theorem tgt_rel (h : H.Ok χ) (no : b ∉ B') :
    Tgt χ a B {endPos n b} H (X.rel (coef S (cong p K _) (X.ind S H.π χ)) (X.allow S (step n H.𝓘 B')) (X.allow S (step n H.𝓘 B))) :=
  { ok := h, valid := BorelIwasawa.valid_rel X, sub := fun _ _ o _ i => ⟨chart_mem h i, fun _ al => by_contra fun z => no (chart_end h (atEnd_of o) al z).1⟩ }

variable {Ψ Ψ' : OrdinaryCoefficientSystem (n + 1) K R H.W}

@[simp] theorem highCo_zero : highCo X S χ a Ψ.of s 0 = 0 := by cases s <;> simp [highCo]

namespace Tgt
variable (k : Tgt χ a B T H Ψ)
include k

theorem highCo_eq (o : Ok X S a T s) (i : x ∈ s) (l : t ⊆ s) (f : F ∈ tens a H) :
    highCo X S χ a Ψ.of t F = Ψ.of (t.map (AmalgamVertex.high x.t)) (chart X S χ a fun z => F (z.1, Kron.pt X.P x.t + z.2)) := by
  obtain _ | ⟨y, t⟩ := t
  · simp [highCo]
  have j : y ∈ s := l (by simp)
  have hw := k.ok.lev.wild
  rw [highCo]
  generalize y :: t = t at l
  by_cases! e : ∀ b, ¬ AtEnd b s
  · have := ((o x i).2.2 y j).2
    rw [Prod.ext (this.1.resolve_right (e _)) (this.2.resolve_right (e _))]
  obtain ⟨b, e⟩ := e
  have mx := k.sub t x.t (admissible_mono l o) _ (tens_shift f (Kron.pt X.P x.t))
  have my := k.sub t y.t (admissible_mono l o) _ (tens_shift f (Kron.pt X.P y.t))
  have int : dg (sg b (cmp b y.t - cmp b x.t)) ∈ latticeOffS S (ad b a) := by
    have := sub_mem ((isInt_iff hw).1 (o y j).2.1 b) ((isInt_iff hw).1 (o x i).2.1 b)
    rw [← map_sub] at this
    cases b <;> simpa only [sign_true_eq_neg, sign_false_eq_self, map_neg, neg_mem_iff] using this
  have pu := pe_dg_sg_eq_pt_inj (X := X) (b := b) (u := cmp b y.t - cmp b x.t)
  rw [← sub_eq_inj o e j i] at pu
  have mv : (t.map (AmalgamVertex.high y.t)).map (Ψ.act (rad b (sg b (cmp b y.t - cmp b x.t)))) = t.map (AmalgamVertex.high x.t) := by
    rw [List.map_map, k.act]; exact List.map_congr_left fun z m => high_base o e i j (l m)
  generalize sg b (cmp b y.t - cmp b x.t) = u at *
  have my' := k.valid.sub_act (rad b u) _ _ my
  rw [← k.valid.of_act (rad b u) my]
  rw [mv] at my' ⊢
  refine sub_eq_zero.1 ((((Sys.isCo_of Ψ).lin _).lm.map_sub ⟨_, my'⟩ ⟨_, mx⟩).symm.trans (Sys.of_null ?_))
  simp only [Submodule.coe_sub, k.null, k.ρ]
  refine mem_vanish.2 fun g al => sub_eq_zero.2 ?_
  rw [Side.sys_ρ]
  by_cases st : IsStd S (X.pos (endSub n K b) g) (endType n b)
  · obtain ⟨w, -, m, y', v, hv, rfl⟩ := (X.isStd_iff_cell k.ok.lev b g).1 st
    have : (X.emb (rad b u))⁻¹ * X.cell b w m = X.cell b (-dg u + w) m := by simp [Side.cell, rad_add, rad_neg, emb_rad, algebraMap_comp_eq_dg, mul_assoc]
    simp only [← mul_assoc, chart_cong hw (tens_shift f _) hv, chart_rad hw (tens_shift f _), this, chart_cell hw (tens_shift f _),
      add_mem_cancel_left (neg_mem int), map_add, map_neg, pu, Kron.pt_sub, neg_sub, ← add_assoc, add_sub_cancel]
  · refine Eq.trans (b := 0) (by_contra fun z => st ?_) (.symm (by_contra fun z => st (chart_end k.ok (atEnd_mono l e) al z).2))
    rw [← mv, k.act] at al
    have := (chart_end k.ok (atEnd_mono l e) (BorelIwasawa.inv_mul_mem_support_of_smul X al) z).2
    rwa [← X.pos_move (rad b u), mul_inv_cancel_left, show CoordSubspace.move _ _ = _ from rad_mem_par b u] at this

theorem isCo : (H.mir χ a T).IsCo (highCo X S χ a Ψ.of) where
  nil _ := rfl
  lin s := .of_comb fun r F i G j => by
    by_cases o : Ok X S a T s <;> simp only [Hyp.mir_sub, o, if_true, if_false, Submodule.mem_bot] at i j
    swap; simp [i, j]
    obtain _ | ⟨x, s⟩ := s
    · simp [highCo]
    simp only [highCo]
    rw [← ((Sys.isCo_of Ψ).lin _).comb r (k.sub _ _ o _ (tens_shift i _)) (k.sub _ _ o _ (tens_shift j _)), ← chart_comb]; rfl
  null s F i z := by
    obtain rfl | ⟨o, i⟩ := mem_sub.1 i
    · simp
    obtain _ | ⟨x, s⟩ := s
    exacts [rfl, Sys.of_null (k.null ▸ chart_null k.ok o (by simp) z)]
  inv g s F i₀ _ := by
    obtain rfl | ⟨o, i⟩ := mem_sub.1 i₀
    · rw [(mir_system_valid.lin g).map_zero, highCo_zero, highCo_zero]
    obtain _ | ⟨x, s⟩ := s
    · rfl
    refine .trans (congrArg₂ Ψ.of ?_ (funext fun z => ?_)) (k.valid.of_act (levi g.1.m) (k.sub _ x.t o _ (tens_shift i (Kron.pt X.P x.t))))
    · change ((x :: s).map (AmalgamVertex.move g)).map _ = _
      rw [k.act, List.map_map, List.map_map]; exact List.map_congr_left fun _ _ => high_move _
    have hw := k.ok.lev.wild
    have fx := (grp_iff.1 g.2).2
    have left {z w m} (l : LeviBlockGroup n (Af K)) (c : HasBigCellCoordinates S z w m) : HasBigCellCoordinates S (levi l * z) ((ad false l).val *ᵥ w) (l * m) := c.imp fun y c => by
      rw [map_mul, c, ← map_mul, map_mul levi]; simp only [← mul_assoc, Blk.levi_rad l]
    have el : X.emb (levi g.1.m) = levi (embL X g.1.m) := emb_levi ..
    obtain ⟨z, rfl⟩ := mul_left_surjective (X.emb (levi g.1.m)) z
    simp only [k.ρ, Side.sys_ρ, inv_mul_cancel_left]
    by_cases! c : ∀ w m, ¬ HasBigCellCoordinates S z w m
    · refine Eq.trans (b := 0) ?_ (.symm ?_) <;> by_contra ne <;> obtain ⟨-, w, m, j, -⟩ := chart_ne ne
      · have := left (embL X g.1.m)⁻¹ j
        rw [map_inv, el, inv_mul_cancel_left] at this
        exact c _ _ this
      · exact c _ _ j
    obtain ⟨w, m, c⟩ := c
    have c' := left (embL X g.1.m) c
    rw [← el, ← emb_ad, ← act_eq, ← onW_eq_ad_false] at c'
    rw [chart_eq hw (tens_shift i _) c, chart_eq hw (tens_shift (tens_act g i) _) c']
    refine if_congr (fixes_mul (fixes_levi fx.1 fx.2)) ?_ rfl
    have e1 : Kron.pt X.P (x.move g).t + Kron.act X.P (onW g.1.m) w = g.1.mv X (Kron.pt X.P x.t + w) := by
      simp [Aff.mv, Kron.pt_add, Kron.act_add, Kron.act_pt, onRat_apply, add_assoc]
    have e2 : fac X S χ (embL X g.1.m) * wt X S χ g.1.m = 1 := by
      rw [wt, ← Units.val_mul, ← Units.val_mul, Units.val_eq_one]
      apply Additive.ofMul.injective
      simp [fac_apply, X.cls_emb, onW_eq_ad_false, Blk.det_ad, eps_part (side_le X hw), -ofMul_eq_zero]; abel
    have e3 := ((mem_tens.1 i).2 (Kron.pt X.P x.t + w)).1.2.1 _ (Lat.mem.1 fx.1) ((X.emb g.1.m.1)⁻¹ * mix S ((embL X g.1.m * m).1, a.1))
    simp only [Hyp.mir_ρ, Hyp.mir_act, e1, inv_mv] at e3 ⊢
    rw [smul_smul, map_mul, Units.val_mul, mul_right_comm, e2, one_mul, ← e3]
    congr 3; exact ga_ext fun v => by by_cases j : v ∈ S <;> simp [j, mul_assoc, -evalGL_emb]

theorem mirrorChainMap_of (o : Ok X S a T s) (i : x ∈ s) (f : F ∈ tens a H) :
    H.mirrorChainMap χ a T Ψ (Sys.of _ s F) = Ψ.of (s.map (AmalgamVertex.high x.t)) (chart X S χ a fun z => F (z.1, Kron.pt X.P x.t + z.2)) :=
  (k.isCo.desc_of (mem_sub.2 (.inr ⟨o, f⟩))).trans (k.highCo_eq o i (List.Subset.refl _) f)

theorem isHom : IsHom 0 (H.mirrorChainMap χ a T Ψ) := by
  refine k.isCo.isHom mir_system_valid (fun s F _ => ?_) fun s ne F i => ?_
  · cases s
    exacts [zero_mem _, Sys.of_mem (by simp)]
  obtain rfl | ⟨o, i⟩ := mem_sub.1 i
  · simp
  obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil s ne
  rw [k.highCo_eq o m (List.Subset.refl _) i, k.valid.d_of (k.sub _ _ o _ (tens_shift i _)), ArtinSoluble.Z.K.cob_map]
  exact ArtinSoluble.Z.K.cob_congr fun t l _ => (k.highCo_eq o m l i).symm

end Tgt

theorem mir_chain_linearMap_ext {M : Type} [AddCommGroup M] [Module R M] (f g : (H.mir χ a T).Ch →ₗ[R] M)
    (h : ∀ s x F, Ok X S a T s → x ∈ s → F ∈ tens a H → f (Sys.of _ s F) = g (Sys.of _ s F)) (z) : f z = g z := by
  refine LinearMap.congr_fun (Sys.hom_ext fun s ne F i => ?_) z
  obtain rfl | ⟨o, i⟩ := mem_sub.1 i
  · simp
  exact h s _ F o (List.head_mem ne) i

theorem Tgt.mirrorChainMap_inc (k : Tgt χ a B T H Ψ) (k' : Tgt χ a B T' H Ψ) (l : T ⊆ T') : ∀ z, H.mirrorChainMap χ a T' Ψ (inc _ _ z) = H.mirrorChainMap χ a T Ψ z :=
  mir_chain_linearMap_ext (H.mirrorChainMap χ a T' Ψ ∘ₗ inc _ _) _ fun s x F o i f => by
    rw [LinearMap.comp_apply, (isMap_mir_of_subset l).map_of (mem_sub.2 (.inr ⟨o, f⟩)), List.map_id, id, k.mirrorChainMap_of o i f, k'.mirrorChainMap_of (ok_mono_of_subset l o) i f]

theorem Tgt.inc_mirrorChainMap (k : Tgt χ a B T H Ψ) (k' : Tgt χ a B' T H Ψ') (l : Ψ.IsMap Ψ' id id id) : ∀ z, inc _ _ (H.mirrorChainMap χ a T Ψ z) = H.mirrorChainMap χ a T Ψ' z :=
  mir_chain_linearMap_ext (inc _ _ ∘ₗ H.mirrorChainMap χ a T Ψ) _ fun s x F o i f => by
    rw [LinearMap.comp_apply, k.mirrorChainMap_of o i f, k'.mirrorChainMap_of o i f, l.map_of (k.sub _ _ o _ (tens_shift f _)), List.map_id, id]

theorem Tgt.mirrorChainMap_zero (k : Tgt χ a B {endPos n b} H Ψ) (no : b ∉ B) : ∀ z, H.mirrorChainMap χ a {endPos n b} Ψ z = 0 :=
  mir_chain_linearMap_ext _ 0 fun s x F o i f => (k.mirrorChainMap_of o i f).trans (Sys.of_null (by
    rw [k.null]; exact fun _ al => by_contra fun z => no (chart_end k.ok (atEnd_of o) al z).1))

end ArtinAllFields.Zeta.ParabolicAmalgam
