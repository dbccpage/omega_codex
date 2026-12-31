import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.TiledFamilyComparison

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat Words QuaternionForms Finset
open scoped ENNReal

variable {G A B N ι : Type} {V : Values} [AddCommGroup N] [Module V.R N]

variable (G) in
structure Word : Type 1 where
  {A B : Type}
  R : Rule A B
  L : Layout G A B
  l : List ℕ
  y : FreeRing G

namespace Word

variable (w : Word G)

def cost : ℝ := w.R.C ^ w.l.length

abbrev on (X : Ops G V) : ℝ := w.R.gauge w.L w.l w.y X

def Fits {M : Type} [Mul M] (ω : G → M) : Prop := ∀ m g, w.L.tag m g ≠ 0 → ∀ a, Commute (ω g) (ω (w.L.arr m a))

theorem cost_gauge_bound_nonneg : 0 ≤ w.cost := by unfold cost; positivity

theorem valid_pi [Fintype ι] {W : ι → Ops G V} (v : ∀ i, w.L.Valid (W i)) : w.L.Valid (.pi W) := fun m g n a =>
  LinearMap.ext fun x => funext fun i => LinearMap.congr_fun (v i m g n a) (x i)

theorem sum_le [Fintype ι] {W : ι → Ops G V} (v : ∀ i, w.L.Valid (W i)) : ∑ i, w.on (W i) ≤ w.on (.pi W) := by
  revert W
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {W : ι → Ops G V}, (∀ i, w.L.Valid (W i)) → ∑ i, w.on (W i) ≤ w.on (.pi W)) (fun α β _ e h W v => ?_)
    (fun v => (w.R.gauge_mem (w.valid_pi v) ..).1) (fun α _ h W v => ?_) ι
  · let := Fintype.ofEquiv β e.symm
    refine (e.sum_comp _).ge.trans ((h (v <| e ·)).trans_eq ((w.R.gauge_congr (w.valid_pi (v <| e ·)) (w.valid_pi v) one_pos ?_ ..).trans (one_mul _)))
    rw [Ops.type_pi, Ops.type_pi, one_smul, ← e.sum_comp]
  rw [Fintype.sum_option]
  refine (add_le_add le_rfl (h (v <| some ·))).trans ((w.R.gauge_three (W := ![W none, .pi W, .pi (W <| some ·)])
    (fun i => by fin_cases i; exacts [v _, w.valid_pi v, w.valid_pi (v <| some ·)]) (f := .pi (φ := fun i => (W i).M) fun | none => .id | some _ => 0)
    (g := .pi fun i => .proj (φ := fun i => (W i).M) (some i)) (fun g _ x => funext fun | none => rfl | some i => (map_zero ((W (some i)).op g)).symm) (fun _ _ _ => rfl)
    (fun x => ⟨fun z => ⟨x none, funext fun | none => rfl | some i => (congrFun z i).symm⟩, fun ⟨_, e⟩ => e ▸ rfl⟩) (fun x => ⟨fun | none => 0 | some i => x i, rfl⟩) w.l w.y).2
      (.proj (φ := fun i => (W i).M) none) (fun _ _ _ => rfl) rfl)

variable (ω : G → Module.End V.R N)

def of (X Y : Submodule V.R N) : ℝ := if h : length V X Y ≠ ∞ then w.on ((Pair.mk X Y h).ops ω) else 0

theorem of_eq (P : Pair N V) : w.of ω P.hi P.lo = w.on (P.ops ω) := by rw [of, dite_eq_left_of_eq_true (eq_true (show length V P.hi P.lo ≠ ∞ from P.finite))]

end Word

def Kept (ω : G → Module.End V.R N) (X : Submodule V.R N) : Prop := ∀ g, X ≤ X.comap (ω g)

theorem length_top (P : Pair N V) (Φ) : length V ⊤ Φ = length V P.hi (P.preimage Φ) := by
  rw [← P.length_image le_rfl, show P.image P.hi = ⊤ from eq_top_iff.2 fun x _ => (P.cls_surjective x).imp fun v e => ⟨v.2, e⟩]

abbrev mkPair (X Y : Submodule V.R N) (h : length V X Y ≠ ∞) : Pair N V := ⟨X, Y, h⟩

theorem pair_ne (P : Pair N V) : length V P.hi P.lo ≠ ∞ := P.finite

theorem gauge_sups (G : Gauge V.R) (X Y X' Y' : Submodule V.R N) : G (X ⊔ Y) (X' ⊔ Y') ≤ G X X' + G Y Y' :=
  (G.sup_left ..).trans_le (add_le_add (G.anti_right le_sup_left) (G.anti_right (by order)))

theorem gauge_infs (G : Gauge V.R) (X Y X' Y' : Submodule V.R N) : G (X ⊓ Y) (X' ⊓ Y') ≤ G X X' + G Y Y' := (G.triangle _ (X ⊓ Y ⊓ X') _).trans <|
  add_le_add ((G.self_inf ..).trans_le (G.mono_left inf_le_left)) ((G.anti_right (Y' := X ⊓ Y ⊓ X' ⊓ Y') (by order)).trans ((G.self_inf ..).trans_le (G.mono_left (by order))))

namespace Word.Fits

variable {w : Word G} {ω : G → Module.End V.R N} (h : w.Fits ω) {X Y Z X' Y' : Submodule V.R N}
include h

theorem mem : w.of ω X Y ∈ Set.Icc 0 (w.cost * (length V).real X Y) := by
  unfold of; split_ifs with k
  exacts [Pair.len_eq ⟨X, Y, k⟩ ▸ w.R.gauge_mem (Pair.valid ⟨X, Y, k⟩ h) w.l w.y, ⟨le_rfl, mul_nonneg w.cost_gauge_bound_nonneg ENNReal.toReal_nonneg⟩]

variable (x : Kept ω X) (y : Kept ω Y) (fin : length V X Y ≠ ∞)
include x y fin

theorem le_of_map {θ : Module.End V.R N} (c : ∀ g, Commute θ (ω g)) (x' : Kept ω X') (y' : Kept ω Y') (a : X ≤ X'.comap θ) (b : Y ≤ Y'.comap θ) (le : Y' ≤ X') :
    w.of ω X' Y' ≤ w.of ω X Y + w.cost * (length V).real X' (X.map θ ⊔ Y') := by
  by_cases fin' : length V X' Y' ≠ ∞; swap
  · rw [of, dite_eq_right_of_eq_false (eq_false fin')]; exact add_nonneg h.mem.1 (mul_nonneg w.cost_gauge_bound_nonneg ENNReal.toReal_nonneg)
  let P : Pair N V := ⟨X, Y, fin⟩; let Q : Pair N V := ⟨X', Y', fin'⟩
  have t : Pair.Takes P Q θ := ⟨a, b⟩
  rw [w.of_eq ω P, w.of_eq ω Q]
  refine w.R.gauge_le_of_hom le_rfl (P.valid h) (Q.valid h) (f := Pair.map t) (fun g _ => P.cls_surjective.forall.2 fun v => ?_) _ ?_
  · exact (congrArg _ (Pair.act_cls (P := P) ⟨x g, y g⟩ v)).trans ((congrArg Q.cls (Subtype.ext (LinearMap.congr_fun (c g) v))).trans (Pair.act_cls (P := Q) ⟨x' g, y' g⟩ ⟨_, a v.2⟩).symm)
  refine (Tiles.codim_eq' _).ge.trans (ENNReal.toReal_mono (ne_top_of_le_ne_top fin' (Gauge.anti_right _ le_sup_right)) ((length_top Q _).trans_le
    (Gauge.anti_right _ (sup_le ?_ (Q.le_preimage le _)))))
  rintro _ ⟨v, m, rfl⟩; exact ⟨⟨_, a m⟩, ⟨P.cls ⟨v, m⟩, rfl⟩, rfl⟩

theorem le_of_le (x' : Kept ω X') (y' : Kept ω Y') (a : X ≤ X') (b : Y ≤ Y') (le : Y' ≤ X') : w.of ω X' Y' ≤ w.of ω X Y + w.cost * (length V).real X' (X ⊔ Y') := by
  simpa [Module.End.one_eq_id] using h.le_of_map x y fin (θ := 1) (fun _ => .one_left _) x' y' a b le

theorem sub_mem (z : Kept ω Z) (l : Y ≤ Z) : w.of ω X Y - w.of ω X Z ∈ Set.Icc 0 (w.of ω (X ⊓ Z) Y) := by
  let P : Pair N V := ⟨X ⊓ Z, Y, ne_top_of_le_ne_top fin ((length V).mono_left inf_le_left)⟩
  let Q : Pair N V := ⟨X, Y, fin⟩; let T : Pair N V := ⟨X, Z, ne_top_of_le_ne_top fin ((length V).anti_right l)⟩
  have a : P ≤ Q := ⟨inf_le_left, le_rfl⟩; have b : Q ≤ T := ⟨le_rfl, l⟩
  rw [w.of_eq ω P, w.of_eq ω Q, w.of_eq ω T]
  refine w.R.gauge_exact (P.valid h) (Q.valid h) (T.valid h) (f := Pair.incl a) (g := Pair.incl b) (fun g _ => Pair.incl_act a ⟨inf_le_inf (x g) (z g), y g⟩ ⟨x g, y g⟩)
    (fun g _ => Pair.incl_act b ⟨x g, y g⟩ ⟨x g, z g⟩) (Q.cls_surjective.forall.2 fun v => ⟨fun e => ⟨P.cls ⟨v, v.2, (T.cls_eq_zero (v := v)).1 e⟩, rfl⟩, ?_⟩)
    (T.cls_surjective.forall.2 fun v => ⟨Q.cls v, rfl⟩) ..
  rintro ⟨u, e⟩; obtain ⟨u, rfl⟩ := P.cls_surjective u; rw [← e]; exact T.cls_eq_zero.2 u.2.2

theorem sub_le (z : Kept ω Z) (l : Y ≤ Z) : w.of ω X Y - w.of ω X Z ≤ w.cost * ((length V).real X Y - (length V).real X Z) := by
  have := (length V).sup_left (X ⊓ Z) X Y
  rw [sup_of_le_right inf_le_left, ← Gauge.self_inf _ X (_ ⊔ _), inf_comm X (_ ⊔ _), sup_inf_assoc_of_le _ inf_le_left, sup_of_le_left (by order), Gauge.self_inf] at this
  refine (h.sub_mem x y fin z l).2.trans (h.mem.2.trans_eq ?_)
  rw [this, ENNReal.add_ne_top] at fin; simp only [Gauge.real, this, ENNReal.toReal_add fin.1 fin.2, add_sub_cancel_right]

theorem le_of_onto (x' : Kept ω X') (y' : Kept ω Y') (a : X ≤ X') (b : Y ≤ Y') (onto : length V X' (X ⊔ Y') = 0) :
    w.of ω X Y ≤ w.of ω X' Y' + w.cost * ((length V).real X Y - (length V).real X' Y') := by
  have eq : length V X' Y' = length V X Y' := ((Tiles.le_of_null onto).trans (by simp)).antisymm (Gauge.mono_left _ a)
  have fin' := ne_top_of_le_ne_top fin ((length V).anti_right b)
  let P : Pair N V := ⟨X, Y', fin'⟩; let Q : Pair N V := ⟨X', Y', eq.trans_ne fin'⟩
  have le : P ≤ Q := ⟨a, le_rfl⟩
  have : w.of ω X Y' = w.of ω X' Y' := by
    rw [w.of_eq ω P, w.of_eq ω Q]
    refine (w.R.gauge_congr (P.valid h) (Q.valid h) one_pos ((Ops.IsHom.type_eq (X := P.ops ω) (Y := Q.ops ω) (f := Pair.incl le)
      (fun g _ => Pair.incl_act le ⟨x g, y' g⟩ ⟨x' g, y' g⟩) ⟨?_, ?_⟩).trans (one_smul ..).symm) ..).trans (one_mul _)
    · exact (Pair.codim_incl le).trans_le (c := 0) (by simp [Gauge.real, P, Q, onto])
    · exact (congrArg ENNReal.toReal eq).ge
  rw [← this, Gauge.real.eq_1 _ X', eq]; exact sub_le_iff_le_add'.1 (h.sub_le x y fin y' b)

end Word.Fits

attribute [irreducible] Word.of

end FormsAsCovers.Summit.Far.Cone
