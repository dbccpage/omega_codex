import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.CentralVariable
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.Gauge

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Finset
open Ser (C)
open scoped ENNReal

variable {K F G : Type} [OpField K] [OpField F] [Consts K F] (B S : Degrees K F) {c k n : ℕ} {A : Subring F} {x : F}

def degrees : Degrees K (Ser F) where
  sec c := {z | ∃ n ≤ c, ∃ x ∈ B.sec c ∩ S.sec n, var F ^ n * C x = z}
  const c a := ⟨0, c.zero_le, _, ⟨B.const c a, S.const 0 a⟩, by rw [pow_zero, one_mul]; rfl⟩
  mul := by
    rintro _ _ _ _ ⟨m, k, x, p, rfl⟩ ⟨n, l, y, q, rfl⟩
    exact ⟨_, add_le_add k l, _, ⟨B.mul p.1 q.1, S.mul p.2 q.2⟩, by rw [pow_add, map_mul, ((var_comm _).pow_left n).mul_mul_mul_comm]⟩
  copy g := by rintro _ _ ⟨n, l, x, p, rfl⟩; exact ⟨n, l, _, ⟨B.copy g p.1, S.copy g p.2⟩, by simp [smul_mul']⟩

variable {B S}

theorem tame_cone {R N : Type} [Ring R] [AddCommGroup N] [Module R N] {G : Gauge R} {φ : Ser F →+* Module.End R N} {Z} {L T : Set F} {e : ℝ≥0∞} (sub : T ⊆ B.sec c ∩ S.sec c)
    (h : G (times (φ.comp C.toRingHom) L Z) ⊥ ≤ e * G (times (φ.comp C.toRingHom) T Z) ⊥) : G (times φ (C '' L) Z) ⊥ ≤ e * G (times φ ((degrees B S).sec c) Z) ⊥ := by
  rw [times, iSup_image]
  refine h.trans (mul_le_mul_right (le_trans (G.mono ?_ (by simp)) (G.map_le (f := φ ↑(var F ^ c)⁻¹) (times φ ((degrees B S).sec c) Z) ⊥)) _)
  refine times_le.2 fun x m v k => ⟨_, mem_times (show _ ∈ (degrees B S).sec c from ⟨c, le_rfl, x, sub m, rfl⟩) k, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, ← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left]; rfl

theorem isTame_cone {Λ : Degrees K F} (h : Λ.IsTame A) (sub : ∀ c, ∃ d, Λ.sec c ⊆ B.sec d ∩ S.sec d) : (degrees B S).IsTame (A.map C.toRingHom) := by
  rw [Subring.coe_map, show ⇑(C (F := F)).toRingHom = C from rfl]
  intro e p; obtain ⟨c, k⟩ := h e p; obtain ⟨d, s⟩ := sub c
  refine Exists.intro d ?_; intro R N _ _ _ G φ Z
  have := k G (φ.comp C.toRingHom) Z
  exact tame_cone (B := B) (S := S) (G := G) (φ := φ) (Z := Z) (L := A) (e := e) s this

theorem isRing_cone {Λ : Degrees K F} {T} (h : Λ.IsRing T A) (sub : ∀ c, ∃ d, Λ.sec c ⊆ B.sec d ∩ S.sec d) : (degrees B S).IsRing T (A.map C.toRingHom) := by
  have eq (g : 𝔖) (x : F) : C.toRingHom (g • x) = g • C.toRingHom x := (C (F := F)).map_smul' g x
  refine ⟨h.countable, h.subset, fun _ m => ?_, fun g _ m => ?_, isTame_cone h.tame sub⟩
  · obtain ⟨x, i, rfl⟩ := Subring.mem_map.1 m; exact (h.lies i).of fun g e => by rw [← eq, e]
  · obtain ⟨x, i, rfl⟩ := Subring.mem_map.1 m; exact Subring.mem_map.2 ⟨_, h.copy g i, eq (onEven g) x⟩

theorem coker_le {P : Lat B} {e : ℝ≥0∞} {Z} (z : P.Between Z)
    (tame : length P.V (times P.φ A (P.row 0 ⊓ Z)) ⊥ ≤ (1 + e) * length P.V (times P.φ (B.sec c) (P.row 0 ⊓ Z)) ⊥) :
    length P.V (P.span A Z) (Z ⊔ P.span A P.lo) ≤ length P.V (P.row c) (P.row 0) + e * length P.V (P.row c) ⊥ := by
  have le : times P.φ (B.sec c) (P.row 0 ⊓ Z) ≤ P.row c ⊓ Z := times_le.2 fun _ m _ k => ⟨by simpa using P.keeps m k.1, z.stable m _ k.2⟩
  have := tame.trans (mul_le_mul_right (Gauge.mono_left _ le) _)
  rw [← (length _).add_of_le (le_times A.one_mem) bot_le, add_mul, one_mul] at this
  replace this := this.trans (add_le_add (((length _).triangle _ (P.row 0 ⊓ Z) _).trans (add_le_add (gauge_infs ..) le_rfl)) (mul_le_mul_right (Gauge.mono_left _ inf_le_left) _))
  rw [Gauge.self, add_zero, add_right_comm, ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top (P.finite 0) (Gauge.mono_left _ inf_le_left))] at this
  refine (Gauge.closure_left ..).trans_le (le_trans ?_ this)
  refine (Gauge.mono_left _ ((Gauge.le_closure ..).trans (P.span_eq_of_null (sup_le inf_le_right z.lo) z.null A).le)).trans ((Gauge.closure_left ..).trans_le ?_)
  rw [times_sup]; exact (Tiles.gauge_sup_le (le_sup_of_le_right (Gauge.le_closure ..))).trans (Gauge.anti_right _ (le_sup_of_le_left inf_le_right))

variable (B S n) in
structure Chain : Type 1 where
  V : Values
  N : Type
  [group : AddCommGroup N]
  [module : Module V.R N]
  φ : F →+* Module.End V.R N
  row : ℕ → ℕ → Submodule V.R N
  finite (i m : ℕ) : length V (row i m) ⊥ ≠ ∞
  keeps {c k i m : ℕ} {x : F} {v : N} : x ∈ B.sec c ∩ S.sec k → k ≤ c → v ∈ row i m → φ x v ∈ row (i + k) (m + c)
  lo : ℕ → Submodule V.R N
  stable {c k i : ℕ} {x : F} {v : N} : x ∈ B.sec c ∩ S.sec k → v ∈ lo i → φ x v ∈ lo (i + k)
  le (i : ℕ) : lo i ≤ ⨆ m, row i m
  onto {i : ℕ} (m : ℕ) : i < n → length V (row i m) (row i 0 ⊔ lo i) = 0

attribute [instance] Chain.group Chain.module

variable (S n) in
abbrev Chain.const (P : Lat B) : Chain B S n := ⟨P.V, P.N, P.φ, fun _ => P.row, fun _ => P.finite, fun m _ => P.keeps m.1, fun _ => P.lo, (P.stable ·.1 _), fun _ => P.le, fun m _ => P.onto m⟩

namespace Chain

instance (P : Lat B) [h : Variable P.φ] : Variable (Chain.const S n P).φ := h

variable (X : Chain B S n) [Variable X.φ]

abbrev hi (i : ℕ) := ⨆ m, X.row i m

abbrev cut (i : ℕ) := if i < n then X.lo i else X.hi i

abbrev rows (m i : ℕ) := if i < n + m then X.row i m else ⊥

theorem mono (i) : Monotone (X.row i) := monotone_nat_of_le_succ fun _ _ m => by simpa using X.keeps ⟨B.const 1 1, S.const 0 1⟩ zero_le_one m

theorem iSup_rows : ⨆ m, graded X.φ (X.rows m) = graded X.φ X.hi := (iSup_le fun m => graded_mono fun i => by unfold rows; split_ifs; exacts [le_iSup _ m, bot_le]).antisymm <|
  iSup_le fun i => (Submodule.map_iSup ..).trans_le <| iSup_le fun m => le_iSup₂_of_le (m + (i + 1)) i <| Submodule.map_mono <| by
    rw [rows, ite_eq_left (by omega)]; exact X.mono i le_self_add

def lat : Lat (degrees B S) where
  V := X.V
  N := Amb X.φ
  φ := induced X.φ
  row m := graded X.φ (X.rows m)
  finite m := by
    rw [show (⊥ : Submodule X.V.R (Amb X.φ)) = graded X.φ ⊥ by simp [graded], gauge_graded (n := n + m) fun i l => by simp [rows, l.not_gt]]
    exact ENNReal.sum_ne_top.2 fun i l => by rw [rows, ite_eq_left (mem_range.1 l)]; apply X.finite
  keeps {c m _ v} := by
    rintro ⟨k, l, x, p, rfl⟩ mem
    refine (graded_le (φ := X.φ) (X := X.rows m) (Z := .comap (induced X.φ ((var F : Ser F) ^ k * C x)) (graded X.φ (X.rows (m + c))))).2 (fun i v q => ?_) mem
    rw [Submodule.mem_comap, map_mul, Module.End.mul_apply, C_into, var_into]
    refine into_mem ?_; unfold rows at *; split_ifs at q
    exacts [by rw [ite_eq_left (by omega)]; exact X.keeps p l q, by simp [show v = 0 from q]]
  lo := graded X.φ X.cut
  stable {c _} := by
    rintro ⟨k, l, x, p, rfl⟩ _ mem
    refine (graded_le (φ := X.φ) (X := X.cut) (Z := .comap (induced X.φ ((var F : Ser F) ^ k * C x)) (graded X.φ X.cut))).2 (fun i v q => ?_) mem
    rw [Submodule.mem_comap, map_mul, Module.End.mul_apply, C_into, var_into]
    have : X.hi i ≤ (X.hi (i + k)).comap (X.φ x) := iSup_le fun _ _ q => Submodule.mem_iSup_of_mem _ (X.keeps p l q)
    refine into_mem ?_; unfold cut at *; split_ifs at q ⊢ <;> first | exact X.stable p q | exact this (X.le i q) | exact this q | omega
  le := (graded_mono fun i => by unfold cut; split_ifs; exacts [X.le i, le_rfl]).trans X.iSup_rows.ge
  onto m := by
    rw [← graded_sup, gauge_graded (n := 0) fun i _ => ?_, sum_range_zero]
    simp only [rows, cut, Pi.sup_apply, Nat.add_zero]
    refine bot_unique (((length X.V).mono_left (show _ ≤ X.row i m by split_ifs <;> simp)).trans_eq ?_)
    split_ifs with l; exacts [X.onto m l, Gauge.eq_zero _ (le_sup_of_le_right (le_iSup _ m))]

theorem hi_eq : X.lat.hi = graded X.φ X.hi := X.iSup_rows

theorem length_row (m) : length X.lat.V (X.lat.row m) ⊥ = ∑ i ∈ range (n + m), length X.V (X.row i m) ⊥ := by
  change length X.V (graded X.φ (X.rows m)) ⊥ = _
  rw [show (⊥ : Submodule X.V.R (Amb X.φ)) = graded X.φ ⊥ by simp [graded], gauge_graded (n := n + m) fun i l => by simp [rows, l.not_gt]]
  exact sum_congr rfl fun i l => by rw [rows, ite_eq_left (mem_range.1 l)]; rfl

theorem length_gap (m) : length X.lat.V (X.lat.row m) (X.lat.row 0) = ∑ i ∈ range n, length X.V (X.row i m) (X.row i 0) + ∑ i ∈ range m, length X.V (X.row (n + i) m) ⊥ := by
  change length X.V (graded X.φ (X.rows m)) (graded X.φ (X.rows 0)) = _
  rw [gauge_graded (n := n + m) fun i l => Gauge.eq_zero _ (by simp [rows, l.not_gt]), sum_range_add]
  congr 1 <;> exact sum_congr rfl fun i l => by have := mem_range.1 l; simp [rows, this, Nat.lt_add_right]

theorem length_pure : length X.lat.V (X.lat.hi ⊓ X.lat.span (A.map C.toRingHom) X.lat.lo) X.lat.lo ≤ ∑ i ∈ range n, length X.V (X.hi i ⊓ word (length X.V) X.φ A (X.lo i)) (X.lo i) := by
  rw [hi_eq]; change length X.V (graded X.φ X.hi ⊓ word (length X.V) (induced X.φ) _ (graded X.φ X.cut)) (graded X.φ X.cut) ≤ _
  rw [word_graded]
  refine (Tiles.le_of_null (bot_unique ((gauge_infs (X' := graded X.φ X.hi) (Y' := graded X.φ (word (length X.V) X.φ A <| X.cut ·)) ..).trans (by simp)))).trans_eq ?_
  rw [← graded_inf, gauge_graded (n := n) fun i l => Gauge.eq_zero _ (by simp [cut, l.not_gt])]
  exact sum_congr rfl fun i l => by simp [cut, mem_range.1 l]

set_option maxHeartbeats 400000 in
theorem type_eq {A' : Subring (Ser F)} (t : (degrees B S).IsTame A') (ring : A' = A.map C.toRingHom) (P : Fin n → Pair X.N X.V) {ω : G → Module.End X.V.R X.N} {ω' : G → Module.End X.lat.V.R X.lat.N}
    (eq : ∀ i, (P i).hi = word (length X.V) X.φ A (X.hi i) ∧ (P i).lo = word (length X.V) X.φ A (X.lo i)) (keeps : ∀ g, ω' g ∈ (X.lat.pair t).ring ∧ ∀ i, ω g ∈ (P i).ring)
    (same : ∀ g i v, ω' g (into X.φ i v) = into X.φ i (ω g v)) :
    ((X.lat.pair t).ops ω').type = ∑ i, ((P i).ops ω).type := by
  have a : (X.lat.pair t).hi = _ := (congrArg₂ X.lat.span ring X.hi_eq).trans (word_graded (φ := X.φ) (G := length X.V) A)
  have b : (X.lat.pair t).lo = _ := (congrArg (X.lat.span · X.lat.lo) ring).trans (word_graded (φ := X.φ) (G := length X.V) (X := X.cut) A)
  have le : (X.lat.pair t).lo ≤ (X.lat.pair t).hi := Gauge.closure_mono _ (times_le.2 fun _ m _ k => mem_times m (X.lat.le k))
  generalize X.lat.pair t = Q at *
  change Pair (Amb X.φ) X.V at Q
  have takes (i : Fin n) : (P i).hi ≤ Q.hi.comap (into X.φ i) ∧ (P i).lo ≤ Q.lo.comap (into X.φ i) := by
    rw [a, b, (eq i).1, (eq i).2]; exact ⟨fun _ m => Gauge.le_closure _ _ (into_mem m), fun _ m => Gauge.le_closure _ _ (into_mem (by rwa [cut, ite_eq_left i.2]))⟩
  let e (i) : (P i).space.M →ₗ[X.V.R] Q.space.M := Submodule.mapQ _ _ ((into X.φ i).restrict (takes i).1) fun _ m => (takes i).2 m
  let f : (Ops.pi fun i => (P i).ops ω).M →ₗ[X.V.R] (Q.ops ω').M := ∑ i, e i ∘ₗ .proj i
  have on (x) : f x = ∑ i, e i (x i) := LinearMap.sum_apply ..
  have len : Q.space.len = (Ops.pi fun i => (P i).ops ω).space.len := by
    rw [Ops.len_pi, Pair.len_eq, a, b, Gauge.real, Gauge.closure_left, Gauge.closure_right, gauge_graded (n := n) fun i l => by simp [cut, l.not_gt], Finset.sum_range]
    simp only [cut, Fin.is_lt, ite_true, ← (eq _).1, ← (eq _).2]; exact ENNReal.toReal_sum fun i _ => (P i).finite
  have onto : codim f = 0 := by
    suffices length X.V ⊤ f.range = 0 from (Tiles.codim_eq' _).symm.trans (congrArg ENNReal.toReal this)
    refine (length_top Q _).trans ((length X.V).zero_trans (Y := graded X.φ (word (length X.V) X.φ A <| X.hi ·)) (by rw [a]; simp)
      ((length X.V).eq_zero ((graded_le (φ := X.φ)).2 fun i v m => ?_)))
    by_cases l : i < n; swap
    · exact Q.le_preimage le _ (by rw [b]; exact Gauge.le_closure (M := Amb X.φ) _ _ (into_mem (by rwa [cut, ite_eq_right l])))
    replace m := (eq ⟨i, l⟩).1.ge m
    exact ⟨⟨_, (takes ⟨i, l⟩).1 m⟩, ⟨Pi.single (M := fun i => (P i).space.M) ⟨i, l⟩ ((P _).cls ⟨v, m⟩), (on _).trans ((Fintype.sum_eq_single ⟨i, l⟩ (by simp +contextual)).trans
      (by rw [Pi.single_eq_same]; rfl))⟩, rfl⟩
  refine (Ops.IsHom.type_eq (f := f) (fun g _ x => ?_) ⟨onto.le, len.ge⟩).symm.trans (Ops.type_pi _)
  · rw [on, on, map_sum]; refine sum_congr rfl fun i _ => show e i ((P i).act (ω g) (x i)) = _ from ?_
    obtain ⟨v, q⟩ := (P i).cls_surjective (x i)
    rw [← q, Pair.act_cls ((keeps g).2 i)]; exact ((Pair.act_cls (keeps g).1 ⟨_, (takes i).1 v.2⟩).trans (congrArg Q.cls (Subtype.ext (same ..)))).symm

end Chain

end FormsAsCovers.Summit.Far.Cone
