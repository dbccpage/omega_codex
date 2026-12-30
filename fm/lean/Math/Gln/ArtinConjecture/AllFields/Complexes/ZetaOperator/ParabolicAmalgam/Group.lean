import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.BlockLattices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} {a : LeviBlockGroup n (Af K)} {T : Set (Fin (n + 1))} {b : Bool} {s t : List (AmalgamVertex n K)} {g g' : Aff n K}
  {m : LeviBlockGroup n K} {w : Fin n → Af K} {u : Kron.Rat K (Fin n)}

variable (X) in
theorem side_le (hw : wild p K ⊆ S) : X.P ⊆ S := by obtain ⟨_, _, _, _, e⟩ := X.quad; exact fun v h => hw (e ▸ h).1

variable (X) in
def embL : LeviBlockGroup n K →* LeviBlockGroup n (Af K) := X.emb.prodMap X.emb

@[simp] theorem embL_fst : (embL X m).1 = X.emb m.1 := rfl
@[simp] theorem embL_snd : (embL X m).2 = X.emb m.2 := rfl

theorem onW_eq_ad_false : onW m = ad false m := Units.ext (by simp [onW, val_ad])

theorem act_eq (γ : GeneralLinearOver K n) : Kron.act X.P γ w = (X.emb γ).val *ᵥ w := by
  rw [show (X.emb γ).val = idem X.P • (γ⁻¹.val.map (algebraMap K (Af K)))ᵀ + idem X.Pᶜ • γ.val.map (algebraMap K (Af K)) from rfl, add_mulVec,
    smul_mulVec, smul_mulVec, mulVec_transpose, Kron.act]

theorem invT_ad {B : Type} [CommRing B] (m : LeviBlockGroup n B) : inverseTranspose₇ (ad b m) = ad (!b) m := Units.ext (by
  rw [val_inverseTranspose, ← map_inv]; cases b <;> simp [val_ad, -map_inv])

theorem ad_invT {B : Type} [CommRing B] (m : LeviBlockGroup n B) : ad b (inverseTranspose₇ m.1, inverseTranspose₇ m.2) = ad (!b) m := Units.ext (by
  cases b <;> simp [val_ad, ← map_inv, val_inverseTranspose])

theorem emb_ad : X.emb (ad b m) = ad b (embL X m) := ga_ext fun v => by
  rw [show evG v (ad b (embL X m)) = ad b (evG v (X.emb m.1), evG v (X.emb m.2)) from Blk.map_ad _ _]
  by_cases h : v ∈ X.P <;> simp [h, invT_ad, ← ad_invT, Blk.map_ad, Prod.map]

variable (b) in
def cmp : Kron.Rat K (Fin n) →+ Fin n → K := if b then .fst _ _ else .snd _ _

@[simp] theorem cmp_true : cmp true u = u.1 := rfl
@[simp] theorem cmp_false : cmp false u = u.2 := rfl

theorem onRat_apply : onRat m u = Kron.actRat (onW m) u := rfl

theorem cmp_onRat : cmp b (onRat m u) = (ad b m).val *ᵥ cmp b u := by
  cases b
  · simp [onRat_apply, Kron.actRat, onW_eq_ad_false]
  · simp [onRat_apply, Kron.actRat, onW_eq_ad_false, ← mulVec_transpose, ← val_inverseTranspose, invT_ad]

def dg : (Fin n → K) →+ Fin n → Af K := ArtinSoluble.Z.K.Ad.diag

theorem algebraMap_comp_eq_dg (x : Fin n → K) : algebraMap K (Af K) ∘ x = dg x := rfl

theorem diagonalEmbedding_mulVec₂ (γ : GeneralLinearOver K n) (x) : dg (γ.val *ᵥ x) = (rat γ).val *ᵥ dg x := funext (RingHom.map_mulVec (algebraMap K (Af K)) _ _)

theorem pt_eq : Kron.pt X.P u = idem X.P • dg u.1 + idem X.Pᶜ • dg u.2 := rfl

theorem part_emb (hw : wild p K ⊆ S) (γ : GeneralLinearOver K n) : part Sᶜ (X.emb γ) = part Sᶜ (rat γ) := ga_ext fun v => by
  by_cases h : v ∈ S
  · simp [h]
  · simp [h, mt (side_le X hw ·) h]

theorem fixes_iff (hw : wild p K ⊆ S) {x : GA K n} {γ} : Fixes X S x γ ↔ x⁻¹ * (rat γ * x) ∈ lat p n S := by
  simp only [Fixes, Lat.mem, map_mul, part_emb hw, mul_assoc]

theorem fixes_mul {x y : GA K n} {γ} (h : Fixes X S x γ) : x⁻¹ * (X.emb γ * y) ∈ lat p n S ↔ x⁻¹ * y ∈ lat p n S := by
  rw [← (lat p n S).mul_mem_cancel_left h (y := x⁻¹ * y)]; simp [mul_assoc]

theorem fixes_inv_mul {x y : GA K n} {γ} (h : Fixes X S x γ) : x⁻¹ * ((X.emb γ)⁻¹ * y) ∈ lat p n S ↔ x⁻¹ * y ∈ lat p n S := by
  rw [← fixes_mul h, mul_inv_cancel_left]

variable (X S) in
def rationalStabiliser (x : GA K n) : Subgroup (GeneralLinearOver K n) where
  carrier := {γ | Fixes X S x γ}
  one_mem' := by simp [Fixes]
  mul_mem' h k := by simp [Fixes, mul_assoc, fixes_mul h, fixes_mul k]
  inv_mem' h := by simp [Fixes, mul_assoc, fixes_inv_mul h]

theorem fixes_one (hw : wild p K ⊆ S) {x : GA K 1} {γ} : Fixes X S x γ ↔ IsSUnit S (princ γ.det) := by
  have c : rat γ * x = x * rat γ := Units.ext (Matrix.ext (by simp [mul_apply, mul_comm]))
  have e (γ : GeneralLinearOver K 1) : (rat γ).val 0 0 = (princ γ.det).val := by simp [rat, princ]
  rw [fixes_iff hw, c, inv_mul_cancel_left, mem_lat hw, ← map_inv]
  simp only [Fin.forall_fin_one, e]
  simp only [map_inv, mem_adelesIntegralOffS, map_units_inv, ← forall_and]
  refine forall₂_congr fun v _ => ?_
  rw [inv_le_one₀ (zero_lt_iff.2 ((Units.isUnit _).map _).ne_zero), le_antisymm_iff]

theorem isInt_iff (hw : wild p K ⊆ S) : IsInt X S a u ↔ ∀ b, dg (cmp b u) ∈ latticeOffS S (ad b a) := by
  simp [IsInt, fixes_iff hw, rat_rad, par_mem_lat hw, algebraMap_comp_eq_dg, and_comm]

theorem pt_mem (hw : wild p K ⊆ S) (h : IsInt X S a u) : Kron.pt X.P u ∈ latticeOffS S (ad false a) := by
  refine (mem_latt_congr_of_idem_smul_eq ?_).1 ((isInt_iff hw).1 h false)
  have := side_le X hw
  simp [pt_eq, smul_smul, idem_mul, show Sᶜ ∩ X.P = ∅ by tauto_set, show Sᶜ ∩ X.Pᶜ = Sᶜ by tauto_set]

variable (X S a) in
def intGrp : AddSubgroup (Kron.Rat K (Fin n)) where
  carrier := {u | IsInt X S a u}
  zero_mem' := by simp [IsInt, Fixes]
  add_mem' h k := by
    simp only [Set.mem_setOf, IsInt, Prod.fst_add, Prod.snd_add, rad_add]
    exact ⟨(rationalStabiliser X S _).mul_mem h.1 k.1, (rationalStabiliser X S _).mul_mem h.2 k.2⟩
  neg_mem' h := by
    simp only [Set.mem_setOf, IsInt, Prod.fst_neg, Prod.snd_neg, rad_neg]
    exact ⟨(rationalStabiliser X S _).inv_mem h.1, (rationalStabiliser X S _).inv_mem h.2⟩

theorem fixes_levi (h : Fixes X S a.1 m.1) (k : Fixes X S a.2 m.2) : Fixes X S (levi a) (levi m) := by
  rw [Fixes, emb_levi, ← map_inv, ← map_mul, ← map_mul]; exact levi_mem_lat h k

theorem isInt_onRat (h : Fixes X S a.1 m.1) (k : Fixes X S a.2 m.2) (i : IsInt X S a u) : IsInt X S a (onRat m u) := by
  have (b) (i : rad b (cmp b u) ∈ rationalStabiliser X S (levi a)) : rad b (cmp b (onRat m u)) ∈ rationalStabiliser X S (levi a) := by
    rwa [← (rationalStabiliser X S _).mul_mem_cancel_right (fixes_levi h k), cmp_onRat, ← Blk.levi_rad, (rationalStabiliser X S _).mul_mem_cancel_left (fixes_levi h k)]
  exact ⟨this true i.1, this false i.2⟩

theorem grp_iff : g ∈ grp X S a ↔ IsInt X S a g.t ∧ Fixes X S a.1 g.m.1 ∧ Fixes X S a.2 g.m.2 := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨(intGrp X S a).zero_mem, (rationalStabiliser X S _).one_mem, (rationalStabiliser X S _).one_mem⟩
  | mul _ _ _ _ h k => exact ⟨(intGrp X S a).add_mem h.1 (isInt_onRat h.2.1 h.2.2 k.1), (rationalStabiliser X S _).mul_mem h.2.1 k.2.1, (rationalStabiliser X S _).mul_mem h.2.2 k.2.2⟩
  | inv g _ h =>
    have i := (rationalStabiliser X S _).inv_mem h.2.1
    have j := (rationalStabiliser X S _).inv_mem h.2.2
    exact ⟨(intGrp X S a).neg_mem (isInt_onRat (m := g.m⁻¹) i j h.1), i, j⟩

theorem shift_mem (h : IsInt X S a u) : ⟨u, 1⟩ ∈ grp X S a := grp_iff.2 ⟨h, (rationalStabiliser X S _).one_mem, (rationalStabiliser X S _).one_mem⟩

@[simp] theorem move_one (x : AmalgamVertex n K) : x.move 1 = x := by ext1 <;> simp
theorem move_mul (x : AmalgamVertex n K) : x.move (g * g') = (x.move g').move g := by ext1 <;> simp [mul_smul, mul_assoc, add_assoc]

theorem eq_one_of_smul_bx_eq {γ : GeneralLinearOver K n} {v : SubspaceFlagVertex K n} (h : γ • v = v) : γ = 1 := mul_eq_right.1 (congrArg Vx.g h)

theorem move_free {x : AmalgamVertex n K} (h : x.move g = x) : g = 1 := by
  have e : g.m = 1 := Prod.ext (eq_one_of_smul_bx_eq (congrArg AmalgamVertex.v h)) (mul_eq_right.1 (congrArg AmalgamVertex.u h))
  exact Aff.ext (by simpa [e] using congrArg AmalgamVertex.t h) e

@[simp] theorem mv_one : (1 : Aff n K).mv X w = w := by simp [Aff.mv]

theorem mv_mul : (g * g').mv X w = g.mv X (g'.mv X w) := by
  simp [Aff.mv, Kron.pt_add, Kron.act_add, Kron.act_mul, Kron.act_pt, onRat_apply, add_assoc]

@[simp] theorem inv_mv : g⁻¹.mv X (g.mv X w) = w := by simp [← mv_mul]
@[simp] theorem mv_inv : g.mv X (g⁻¹.mv X w) = w := by simp [← mv_mul]

variable (X g) in
def mvHomeo : (Fin n → Af K) ≃ₜ (Fin n → Af K) :=
  ⟨⟨g.mv X, g⁻¹.mv X, fun _ => inv_mv, fun _ => mv_inv⟩, continuous_const.add (Kron.continuous_act ..), continuous_const.add (Kron.continuous_act ..)⟩

theorem image_mv (U : Set (Fin n → Af K)) : g.mv X '' U = g⁻¹.mv X ⁻¹' U := (mvHomeo X g).toEquiv.image_eq_preimage_symm U

theorem mv_sub (x : AmalgamVertex n K) : g.mv X w - Kron.pt X.P (x.move g).t = Kron.act X.P (onW g.m) (w - Kron.pt X.P x.t) := by
  simp [Aff.mv, Kron.pt_add, Kron.act_sub, Kron.act_pt, onRat_apply]

theorem IsSchwartzOnS.mv {φ : (Fin n → Af K) → W} (h : IsSchwartzOnS S φ) (X : Side p K) (g : Aff n K) : IsSchwartzOnS S fun w => φ (g.mv X w) := (h.shift _).act _ _

@[simp] theorem atEnd_move : AtEnd b (s.map (.move g)) ↔ AtEnd b s := by simp [AtEnd]

theorem atEnd_mono (l : t ⊆ s) (h : AtEnd b s) : AtEnd b t := fun x m => h x (l m)

theorem mv_mem_supp : g.mv X w ∈ supp X S (s.map (.move g)) ↔ w ∈ supp X S s := by
  simp only [supp, Set.mem_setOf, atEnd_move, List.mem_map, exists_exists_and_eq_and, mv_sub, ← Kron.act_smul,
    (Kron.act_injective _ _).eq_iff' (Kron.act_zero _ _)]

theorem supp_mono (l : t ⊆ s) : supp X S t ⊆ supp X S s := fun _ h b e => (h b (atEnd_mono l e)).imp fun _ k => ⟨l k.1, k.2⟩

theorem admissible_mono (l : t ⊆ s) (h : Ok X S a T s) : Ok X S a T t := fun x m => ⟨(h x (l m)).1, (h x (l m)).2.1, fun y k =>
  ((h x (l m)).2.2 y (l k)).imp id (.imp (.imp id (atEnd_mono l)) (.imp id (atEnd_mono l)))⟩

theorem ok_map_move_of_mem_grp (i : g ∈ grp X S a) (h : Ok X S a T s) : Ok X S a T (s.map (.move g)) := by
  rw [grp_iff] at i
  simp only [Ok, List.forall_mem_map, atEnd_move]
  refine fun x m => ⟨(h x m).1, (intGrp X S a).add_mem i.1 (isInt_onRat i.2.1 i.2.2 (h x m).2.1), fun y k => ?_⟩
  have (b) (e : cmp b x.t = cmp b y.t) : cmp b (x.move g).t = cmp b (y.move g).t := by simp [cmp_onRat, e]
  exact ((h x m).2.2 y k).imp id (.imp (.imp (this true) id) (.imp (this false) id))

theorem mem_supp (h : Ok X S a T s) {x} (m : x ∈ s) {S' : Set (Pl K)} :
    w ∈ supp X S' s ↔ ∀ b, AtEnd b s → idem (if b then S' \ X.P else X.P) • (w - Kron.pt X.P x.t) = 0 := by
  refine forall₂_congr fun b e => ⟨fun ⟨y, k, z⟩ => ?_, fun z => ⟨x, m, z⟩⟩
  rcases eq_or_ne n 0 with rfl | pos
  · exact Subsingleton.elim _ _
  have no : ¬ AtEnd (!b) s := fun f => by have := (e x m).symm.trans (f x m); cases b <;> simp [endPos, pos] at this
  have := ((h x m).2.2 y k).2
  rw [← z]
  cases b
  · simp [smul_sub, pt_eq, smul_smul, this.1.resolve_right no]
  · simp [smul_sub, pt_eq, smul_smul, this.2.resolve_right no, idem_mul]

@[simp] theorem wt_one : wt X S χ (1 : LeviBlockGroup n K) = 1 := by simp [wt]
theorem wt_mul (m m' : LeviBlockGroup n K) : wt X S χ (m * m') = wt X S χ m * wt X S χ m' := by simp only [wt, Prod.snd_mul, map_mul, Units.val_mul]; ring

theorem mem_ite_bot {c : Prop} {M : Submodule R W} {x : W} : x ∈ (if c then M else ⊥) ↔ x = 0 ∨ c ∧ x ∈ M := by
  by_cases c <;> simp +contextual [*]

theorem uni_valid : (uni X S χ a T).Valid where
  act_one := move_one
  act_mul _ _ := move_mul
  free _ _ h := Subtype.ext (move_free h)
  lin _ := ⟨fun _ _ => funext fun _ => mul_add .., fun _ _ => funext fun _ => mul_left_comm ..⟩
  ρ_one _ := by funext; simp
  ρ_mul _ _ _ := by funext; simp [wt_mul, mv_mul, mul_assoc]
  sub_anti _ _ _ l _ h := mem_ite_bot.2 ((mem_ite_bot.1 h).imp id (.imp (admissible_mono l) id))
  null_anti _ _ _ l _ h w m := h w (supp_mono l m)
  sub_act g _ _ h := mem_ite_bot.2 ((mem_ite_bot.1 h).imp (fun e => by funext; simp [e])
    (.imp (ok_map_move_of_mem_grp g.2) fun h => mem_sch_iff_isSchwartzOnS.2 (((mem_sch_iff_isSchwartzOnS.1 h).mv X _).smul (wt X S χ g.1.m))))
  null_act g s φ h := mem_vanish.2 fun w m => by
    rw [uni_ρ, mem_vanish.1 h _ ((mv_mem_supp (g := g.1)).1 (by rwa [mv_inv])), mul_zero]

theorem cover_valid : (cover X S χ a T).Valid := uni_valid.res _ Subtype.val_injective

variable {H : Hyp n R X S} {f : GA K n → H.W} {F : GA K n × (Fin n → Af K) → H.W}

theorem atLat_act {γ} (i : Fixes X S a.1 γ) (h : f ∈ H.atLat a) : (fun x => f ((X.emb γ)⁻¹ * x)) ∈ H.atLat a :=
  ⟨BorelIwasawa.coef_left h.1 _, fun _ k => h.2 _ (mt (fixes_inv_mul i).1 k)⟩

variable (H a) in
def tens : Submodule R (GA K n × (Fin n → Af K) → H.W) := .span R {F | ∃ f ∈ H.atLat a, ∃ φ ∈ schwartzOnComponents n R S, F = fun z => φ z.2 • f z.1}

theorem mem_sub : F ∈ (H.mir χ a T).sub s ↔ F = 0 ∨ Ok X S a T s ∧ F ∈ tens a H := mem_ite_bot

theorem mem_tens : F ∈ tens a H ↔ (IsSchwartzOnS S fun w x => F (x, w)) ∧ ∀ w, (fun x => F (x, w)) ∈ H.atLat a := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, i, φ, j, rfl⟩ := h
      exact ⟨(mem_sch_iff_isSchwartzOnS.1 j).comp (· • f) (zero_smul ..), fun w => Submodule.smul_mem _ (φ w) i⟩
    | zero => exact ⟨.zero, fun _ => zero_mem _⟩
    | add _ _ _ _ h k => exact ⟨h.1.add k.1, fun w => add_mem (h.2 w) (k.2 w)⟩
    | smul r _ _ h => exact ⟨h.1.smul r, fun w => Submodule.smul_mem _ r (h.2 w)⟩
  · rintro ⟨h, k⟩
    have := (h.isSchwartz_onLat 1).induction (P := fun ψ => (fun z => ψ (idem S • z.2) z.1) ∈ tens a H) (zero_mem _) (fun _ _ h k => by have := (tens a H).add_mem h k; exact this) fun U w t =>
      Submodule.subset_span ⟨onLat S 1 (fun w x => F (x, w)) w, by simp [onLat, ite_mem, k], _, Submodule.subset_span ⟨U, t, rfl⟩, by simp [ite_apply]⟩
    convert this with z
    rw [onLat, if_pos ((mem_latt_congr_of_idem_smul_eq (by simp [smul_smul])).1 (zero_mem _))]
    exact congrFun (h.congr (by simp [smul_smul])) z.1

theorem tens_act (g : grp X S a) (h : F ∈ tens a H) : (H.mir χ a T).ρ g F ∈ tens a H := by
  rw [mem_tens] at *
  exact ⟨(h.1.mv X g.1⁻¹).comp (fun f x => wt X S χ g.1.m • f ((X.emb g.1.m.1)⁻¹ * x)) (by funext; simp),
    fun w => Submodule.smul_mem _ _ (atLat_act (grp_iff.1 g.2).2.1 (h.2 (g.1⁻¹.mv X w)))⟩

theorem tens_shift (h : F ∈ tens a H) (w) : (fun z => F (z.1, w + z.2)) ∈ tens a H := by
  rw [mem_tens] at *
  exact ⟨h.1.shift w, fun y => h.2 (w + y)⟩

theorem mir_system_valid : (H.mir χ a T).Valid where
  act_one := move_one
  act_mul _ _ := move_mul
  free _ _ h := Subtype.ext (move_free h)
  lin _ := ⟨fun _ _ => funext fun _ => smul_add .., fun r _ => funext fun _ => by simp [smul_comm r]⟩
  ρ_one _ := by funext; simp
  ρ_mul _ _ _ := by funext; simp [wt_mul, mv_mul, mul_assoc, mul_smul]
  sub_anti _ _ _ l _ h := mem_sub.2 ((mem_sub.1 h).imp id (.imp (admissible_mono l) id))
  null_anti _ _ _ l _ h w m := h w ⟨fun F k => m.1 F fun v i => k v (List.map_subset _ l i), supp_mono l m.2⟩
  sub_act g _ _ h := mem_sub.2 ((mem_sub.1 h).imp (fun e => by funext; simp [e]) (.imp (ok_map_move_of_mem_grp g.2) (tens_act g)))
  null_act g s φ h := mem_vanish.2 fun w m => by
    rw [Hyp.mir_ρ, mem_vanish.1 h, smul_zero]
    refine ⟨BorelIwasawa.inv_mul_mem_support_of_smul X ?_, (mv_mem_supp (g := g.1)).1 (by rw [mv_inv]; exact m.2)⟩
    have := m.1
    rwa [List.map_map] at this ⊢

theorem ok_mono_of_subset {T'} (l : T ⊆ T') (h : Ok X S a T s) : Ok X S a T' s := fun x m => (h x m).imp (l ·) id

theorem isMap_mir_of_subset {T'} (l : T ⊆ T') : (H.mir χ a T).IsMap (H.mir χ a T') id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl,
    fun s _ _ h => mem_sub.2 ((mem_sub.1 h).imp id (.imp (by rw [List.map_id]; exact ok_mono_of_subset l) id)), fun s _ _ _ h => by rwa [List.map_id]⟩

theorem isMap_cover {T'} (l : T ⊆ T') : (cover X S χ a T).IsMap (cover X S χ a T') id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl,
    fun s _ _ h => mem_ite_bot.2 ((mem_ite_bot.1 h).imp id (.imp (by rw [List.map_id]; exact ok_mono_of_subset l) id)), fun s _ _ _ h => by rwa [List.map_id]⟩

theorem base_valid {Γ : Subgroup (grp X S a)} (h : ∀ g ∈ Γ, g.1.t = 0) : (H.base a Γ).Valid :=
  have v : H.low.Valid := BorelIwasawa.valid_sys X
  { act_one _ := Prod.ext (one_smul ..) (one_smul ..)
    act_mul _ _ _ := Prod.ext (mul_smul ..) (mul_smul ..)
    free g _ e := Subtype.ext (Subtype.ext (Aff.ext (h _ g.2) (Prod.ext (eq_one_of_smul_bx_eq (congrArg Prod.fst e)) (eq_one_of_smul_bx_eq (congrArg Prod.snd e)))))
    lin _ := v.lin _
    ρ_one := v.ρ_one
    ρ_mul _ _ := v.ρ_mul _ _
    sub_anti _ _ _ _ := le_rfl
    null_anti _ _ e l := v.null_anti (by simpa) (List.map_subset _ l)
    sub_act g _ _ := atLat_act (grp_iff.1 g.1.2).2.1
    null_act g s f k := by
      have := v.null_act g.1.1.m.1 _ f k
      rw [Hyp.base_null]
      rwa [List.map_map] at this ⊢ }

theorem tmul_mem (h : f ∈ H.atLat a) {φ} (k : φ ∈ (cover X S χ a T).sub s) : (fun z => φ z.2 • f z.1) ∈ (H.mir χ a T).sub s :=
  mem_sub.2 ((mem_ite_bot.1 k).imp (fun e => by funext; simp [e]) (.imp id fun k => Submodule.subset_span ⟨f, h, φ, k, rfl⟩))

theorem isMap_tmul (h : f ∈ H.atLat a) : (cover X S χ a T).IsMap (H.mir χ a T) Subtype.val id fun φ z => φ z.2 • f z.1 where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => funext fun _ => add_smul .., fun _ _ _ => funext fun _ => mul_smul ..⟩
  eqv g _ _ _ _ := by funext; simp [show g.1.1.m.1 = 1 from g.2, mul_smul]
  sub _ _ _ k := by rw [List.map_id]; exact tmul_mem h k
  null _ _ _ _ k := mem_vanish.2 fun z m => by rw [mem_vanish.1 k _ (by simpa using m.2), zero_smul]

theorem tmul_of (h : f ∈ H.atLat a) {φ} (k : φ ∈ (cover X S χ a T).sub s) :
    (cover X S χ a T).map (H.mir χ a T) id (fun φ z => φ z.2 • f z.1) (Sys.of _ s φ) = Sys.of _ s fun z => φ z.2 • f z.1 := by
  rw [(isMap_tmul h).map_of k, List.map_id]

theorem tmul_lin (x : (cover X S χ a T).Ch) : LinOn (H.atLat a) fun f => (cover X S χ a T).map (H.mir χ a T) id (fun φ z => φ z.2 • f z.1) x :=
  .of_comb fun r f h f' h' => by
    induction x using Sys.Ch.ind with
    | add x y i j => simp only [map_add, i, j]; module
    | of t φ k =>
      rw [tmul_of h k, tmul_of h' k, tmul_of (add_mem (Submodule.smul_mem _ r h) h') k, ← ((Sys.isCo_of _).lin t).comb r (tmul_mem h k) (tmul_mem h' k)]
      congr 1; funext; simp [smul_comm r]

theorem tmul_null (h : f ∈ H.atLat a) {s : List (SubspaceFlagVertex K n)} (z : f ∈ H.low.null s) {x : (cover X S χ a T).Ch}
    (mem : x ∈ Sys.chainsOnVertices _ {x : AmalgamVertex n K | x.v.fl ∈ s.map Vx.fl}) : (cover X S χ a T).map (H.mir χ a T) id (fun φ z => φ z.2 • f z.1) x = 0 := by
  refine LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ mem)
  rintro _ ⟨t, φ, l, rfl⟩
  by_cases k : φ ∈ (cover X S χ a T).sub t
  · refine (tmul_of h k).trans (Sys.of_null (mem_vanish.2 fun y m => ?_))
    rw [mem_vanish.1 z, smul_zero]
    refine fun F sh => m.1 F (List.forall_mem_map.2 fun x i => ?_)
    obtain ⟨j, hj, e⟩ := List.mem_map.1 (l x i)
    exact e ▸ sh _ hj
  · rw [Sys.of_eq_zero (.inr (.inl k))]; exact zero_mem _

theorem cover_deck (g : grp X S a) (φ) : Sys.deck _ _ g ((cover X S χ a T).of s φ) = (cover X S χ a T).of (s.map (.move g)) ((uni X S χ a T).ρ g φ) :=
  uni_valid.deck_of _ (by rw [Subgroup.range_subtype]; exact MonoidHom.normal_ker _) ..

theorem tmul_deck (h : f ∈ H.atLat a) (g : grp X S a) (x : (cover X S χ a T).Ch) :
    (cover X S χ a T).map (H.mir χ a T) id (fun φ z => φ z.2 • H.low.ρ g.1.m.1 f z.1) (Sys.deck _ _ g x) =
      (cover X S χ a T).map (H.mir χ a T) id (fun φ z => φ z.2 • f z.1) x := by
  induction x using Sys.Ch.ind with
  | add x y i j => simp only [map_add, i, j]
  | of t φ k =>
    rw [cover_deck, tmul_of h k, ← mir_system_valid.of_act g (tmul_mem h k)]
    refine (tmul_of (atLat_act (grp_iff.1 g.2).2.1 h) (uni_valid.sub_act g _ _ k)).trans (congrArg _ ?_)
    funext; simp [mul_smul]

theorem isCo_sweep {Γ : Subgroup (grp X S a)} {ζ : List (SubspaceFlagVertex K n × SubspaceFlagVertex K 1) → (cover X S χ a T).Ch} (nil : ζ [] = 0)
    (mem : ∀ s, ζ s ∈ Sys.chainsOnVertices _ {x : AmalgamVertex n K | x.v.fl ∈ s.map (·.1.fl)})
    (eqv : ∀ g ∈ Γ, ∀ s, ζ (s.map (Prod.map (g.1.m.1 • ·) (g.1.m.2 • ·))) = Sys.deck _ _ g (ζ s)) :
    (H.base a Γ).IsCo fun s f => (cover X S χ a T).map (H.mir χ a T) id (fun φ z => φ z.2 • f z.1) (ζ s) where
  nil _ := by rw [nil, map_zero]
  lin _ := tmul_lin _
  null s _ h z := tmul_null h z (by rw [List.map_map]; exact mem s)
  inv g s _ h _ := by rw [show ζ (s.map ((H.base a Γ).act g)) = _ from eqv g g.2 s]; exact tmul_deck h ..

theorem sweep_hom {Γ : Subgroup (grp X S a)} {ζ : List (SubspaceFlagVertex K n × SubspaceFlagVertex K 1) → (cover X S χ a T).Ch} {e : ℤ} (l : ∀ g ∈ Γ, g.1.t = 0)
    (co : (H.base a Γ).IsCo fun s f => (cover X S χ a T).map (H.mir χ a T) id (fun φ z => φ z.2 • f z.1) (ζ s))
    (dg : ∀ s, ζ s ∈ DifferentialGrading.X (s.length - 1 + e)) (cl : ∀ s, d (ζ s) = cob ζ s) : IsHom e (H.sweep χ a T Γ ζ) :=
  co.isHom (base_valid l) (fun s _ h => by simpa using ((isMap_tmul h).isHom cover_valid mir_system_valid).deg (dg s)) fun s _ _ h => by
    rw [((isMap_tmul h).isHom cover_valid mir_system_valid).comm, cl, ArtinSoluble.Z.K.map_cob]

end ArtinAllFields.Zeta.ParabolicAmalgam
