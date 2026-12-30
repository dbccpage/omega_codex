import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.SingleLiftTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LatticeTower

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function Orders

variable {G G' G'' Λ A B : Type} {V V' : Values} {L : Layout G A B} {m k : ℕ} {η δ c : ℝ} {S : Set G}

theorem System.subst_subst (p : System G) {φ : FreeRing G →+* FreeRing G'} {ψ : _ →+* FreeRing G''} {χ : _ →+* _} (h : ∀ g, ψ (φ (.of g)) = χ (.of g)) :
    (p.subst φ).subst ψ = p.subst χ := congrArg p.subst (FreeRing.hom_ext (f := ψ.comp φ) h)

theorem System.image_subst (φ : FreeRing G →+* FreeRing G') (y) : (System.image y).subst φ = .image (φ y) := congrArg₂ System.mk rfl (Subsingleton.elim ..)

theorem Ops.type_comap (X : Ops G V) (f : G' → G) (p) : (X.comap f).type p = X.type (p.subst (FreeRing.map f)) := X.type_subst (.of ∘ f) (by simp) p

theorem Onto.smul_comap {X : Ops G V} {Y : Ops G V'} (f : G' → G) (h : Onto (.range f) η (c • X.type) Y.type) : Onto .univ η (c • (X.comap f).type) (Y.comap f).type := fun q => by
  have := h (q.subst (FreeRing.map f))
  rw [q.subst_subst (χ := FreeRing.map f) (by simp [keep])] at this
  simpa only [Pi.smul_apply, Ops.type_comap, System.subst_univ, System.image_subst, map_one] using this

def Layout.stacked (L : Layout G A B) : Layout (Sym G Λ) A B where
  arr m a := .op (L.arr m a)
  tag m | .op g => L.tag m g | .low _ => 1 | .up k | .base k _ => if m < k then 1 else 0
  tag_arrow := L.tag_arrow

theorem Rule.type_levels (R : Rule A B) (Z : Ops (Sym G Λ) V) (l p) : R.type L l (Z.comap .op) p = R.type L.stacked l Z (p.subst (FreeRing.map .op)) := by
  induction l generalizing V with
  | nil => exact Z.type_comap _ p
  | cons m l h => exact h ((R.stage L.stacked m Z).word () Z.op (L.stacked.tag m))

theorem Ops.type_map_le (X : Ops G V) (p : System G) (y) : X.type (.image y) - X.type (p.map y) ≤ X.type (.image 1) - X.type p := by
  rw [type_one, type_image, type, type, solved_map, ← Submodule.map_top, Mod.dim_map, Mod.dim_map, Mod.dim_top]
  linarith [X.space.dim_mono (inf_le_inf_right (X.act y).ker (le_top (a := X.solved p)))]

def Layout.passive (L : Layout G A B) (m : ℕ) : Set G := {g | L.tag m g = 1}

theorem Layout.arr_mem_passive_of_ne {j a} (h : j ≠ m) : L.arr j a ∈ L.passive m := by simp [passive, L.tag_arrow, h]

theorem Rule.type_low (R : Rule A B) {W : Ops G V'} {Z : Ops (Sym G Λ) V} (w : L.Valid W) (v : L.stacked.Valid Z) (idem : IsIdempotentElem (Z.op (.low k)))
    (comm : ∀ g, Commute (Z.op (.low k)) (Z.op (.op g))) (eq : ∀ p, W.type p = Z.type ((p.subst (FreeRing.map .op)).map (.of (.low k)))) (l p) :
    R.type L l W p = R.type L.stacked l Z ((p.subst (FreeRing.map .op)).map (.of (.low k))) := by
  obtain ⟨X, ⟨s⟩⟩ := exists_level (S := .range Sym.op) idem (Set.forall_mem_range.2 comm)
  have this (l p) : R.type L l (X.comap .op) p = R.type L.stacked l Z ((p.subst (FreeRing.map .op)).map (.of (.low k))) := by
    rw [R.type_levels, s.type_word R v (fun _ ⟨_, _, _, e⟩ => ⟨_, e⟩) fun _ _ => rfl, p.subst_subst (χ := FreeRing.map .op) (by simp [keep])]
  rw [← this, R.type_congr (X' := X.comap .op) w (fun m g => s.valid v m (.op g)) one_pos (by rw [one_smul]; exact funext fun p => (eq p).trans (this [] p).symm), one_smul]

section
variable (m) (P X : Ops G V) (β : Λ → Module.End V.R P.M) (γ : Λ → Module.End V.R X.M) (j : P.M →ₗ[V.R] X.M)

abbrev stack : Ops (Sym G Λ) V := ⟨(P.prod X).space, fun
  | .op g => (P.op g).prodMap (X.op g)
  | .base k x => if k = m then (β x).prodMap (γ x) else 0
  | .low k => if k = 0 then .prodMap 1 0 else .prodMap 0 1
  | .up k => if k = m then .inr .. ∘ₗ j ∘ₗ .fst .. else 0⟩

inductive CopyOperator (A Λ : Type) | arr (a : A) | base (x : Λ) | low | up

variable (L) in
def Layout.own : CopyOperator A Λ → Sym G Λ | .arr a => .op (L.arr m a) | .base x => .base m x | .low => .low 0 | .up => .up m

variable {m P X β γ j}

theorem Ops.IsHom.type_retract {Z : Ops (Sym G Λ) V} {i q e} (a : X.IsHom (Z.comap .op) .univ i) (b : (Z.comap .op).IsHom X .univ q) (one : LeftInverse q i)
    (eq : Z.op e = i ∘ₗ q) (p) : X.type p = Z.type ((p.subst (FreeRing.map .op)).map (.of e)) := by
  have same : Z.solved (p.subst (FreeRing.map .op)) = (Z.comap .op).solved p := by ext; simp only [Ops.mem_solved, Ops.act_comap]
  rw [Ops.type, Ops.type, Ops.solved_map, Ops.act_of, eq, Submodule.map_comp, same, (b.solved_le p).antisymm fun v h => ⟨_, a.solved_le p ⟨v, h, rfl⟩, one v⟩,
    Mod.dim_map (A := X.space) (B := Z.space) i, LinearMap.ker_eq_bot.2 one.injective]
  simp

end

namespace Rule
variable (R : Rule A B)

variable (η c) in
def LengthBoundedByImage (t : System (CopyOperator A Λ) → ℝ) : Prop := ∀ ⦃V δ⦄ ⦃Q : Ops (CopyOperator A Λ) V⦄, Onto .univ δ t Q.type → R.len (Q.comap .arr) ≤ c * Q.type (.image (.of .low)) + η + R.C * δ

variable {R} {t t' : System (CopyOperator A Λ) → ℝ}

theorem LengthBoundedByImage.trans (h : R.LengthBoundedByImage η c t) (k : Onto .univ δ t t') {ε} (l : η + R.C * δ ≤ ε) : R.LengthBoundedByImage ε c t' := fun _ _ _ o => by linarith [h (k.trans o)]

theorem LengthBoundedByImage.smul (h : R.LengthBoundedByImage η c t) {r : ℝ} (p : 0 < r) : R.LengthBoundedByImage (r * η) c (r • t) := fun _ δ Q o => by
  obtain ⟨_, Y, e⟩ := Q.exists_scale (inv_pos.2 p).le
  have := h (Q := Y) (δ := r⁻¹ * δ) (by simpa only [inv_smul_smul₀ p.ne', e.type] using o.smul (inv_pos.2 p).le)
  rw [R.len_congr (Y := Q.comap .arr) (inv_pos.2 p) (funext fun q => (Y.type_subst (.of ∘ CopyOperator.arr) (by simp) q).trans <| (congrFun e.type _).trans <|
    congrArg (r⁻¹ * ·) (Q.type_subst (.of ∘ CopyOperator.arr) (by simp) q).symm), e.type] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by dsimp; field)) (inv_pos.2 p)

variable {P X : Ops G V} {β : Λ → Module.End V.R P.M} {γ : Λ → Module.End V.R X.M} {j : P.M →ₗ[V.R] X.M}

set_option maxHeartbeats 800000 in
theorem LengthBoundedByImage.onto (h : R.LengthBoundedByImage η c ((stack m P X β γ j).comap (L.own m)).type) (pos : 0 ≤ c) (v : L.Valid P) (w : L.Valid X) (hom : P.IsHom X (L.passive m) j)
    (comm : ∀ x, ∀ g ∈ L.passive m, Commute (β x) (P.op g) ∧ Commute (γ x) (X.op g)) {R' : Rule A B} {C : ℝ} (le : R'.C ≤ C) (C0 : 0 < C) {W : Ops G V'} (u : L.Valid W)
    {n : List ℕ} (early : ∀ i ∈ n, i < m) (eq : W.type = R'.type L n X) : Onto (L.passive m) (C ^ n.length * η) (c • R'.type L n P) (R.type L [m] W) := fun p => by
  let Z := stack m P X β γ j
  have both {a b a' b'} (x : Commute a a') (y : Commute b b') : Commute (S := Module.End V.R (P.M × X.M)) (.prodMap a b) (.prodMap a' b') :=
    congrArg₂ LinearMap.prodMap x.eq y.eq
  have low (k g) : Commute (Z.op (.low k)) (Z.op (.op g)) := by cases k <;> exact both (by simp) (by simp)
  have passes (s) {g} (i : g ∈ L.passive m) : Commute (Z.op (L.own m s)) (Z.op (.op g)) := by
    obtain a | x | _ | _ := s
    exacts [(v.prod w _ g (i ▸ one_ne_zero) a).symm, by simpa only [Z, Layout.own, ite_true] using (comm x g i).elim both, low 0 g,
      LinearMap.ext (by simp [Z, Layout.own, hom g i])]
  have valid : L.stacked.Valid Z := fun i s ne a => by
    obtain g | ⟨k, x⟩ | k | k := s
    · exact v.prod w i g ne a
    on_goal 2 => exact low k _
    all_goals
      obtain rfl | no := eq_or_ne k m; swap; · simp [Z, no]
      have t := L.arr_mem_passive_of_ne (a := a) (m := k) (j := i) (by rintro rfl; simp [Layout.stacked] at ne)
    exacts [passes (.base x) t, passes .up t]
  have tag : ∀ s ∈ Set.range (L.own (Λ := Λ) m), ∀ i ∈ n, L.stacked.tag i s = 1 := by
    rintro _ ⟨a | x | _ | _, rfl⟩ i lt <;> replace lt := early i lt
    exacts [L.arr_mem_passive_of_ne lt.ne', ite_eq_left lt, rfl, ite_eq_left lt]
  obtain ⟨_, Y, obeys, e⟩ := R'.exists_obeys valid n
  have idem (k) : IsIdempotentElem (Z.op (.low k)) := by cases k <;> rfl
  have lo := R'.type_low v valid (idem 0) (low 0) (Ops.IsHom.type_retract (Z := Z) (i := .inl V.R P.M X.M) (q := .fst V.R P.M X.M) (fun g _ _ => Prod.ext rfl (X.op g).map_zero.symm) (fun _ _ _ => rfl) (fun _ => rfl) rfl) n
  have hi := R'.type_low w valid (idem 1) (low 1) (Ops.IsHom.type_retract (Z := Z) (i := .inr V.R P.M X.M) (q := .snd V.R P.M X.M) (fun g _ _ => Prod.ext (P.op g).map_zero.symm rfl) (fun _ _ _ => rfl) (fun _ => rfl) rfl) n
  rw [← e] at lo hi
  replace hi := R.type_low (k := 1) u obeys.valid (sub_eq_zero.1 (by
    have o : FreeRing.of (Sym.low 1) ∈ polys {g : Sym G Λ | ∀ i ∈ n, L.stacked.tag i g = 1} := of_mem fun _ _ => rfl
    simpa using obeys.zero (sub_mem (mul_mem o o) o) (by rw [map_sub, map_mul, Ops.act_of, (idem 1).eq, sub_self])))
    (fun g => obeys.comm (fun _ _ => .one_left _) (low 1 g)) (eq ▸ hi) [m]
  obtain ⟨k, l⟩ := R.cotype_le (S := .op '' L.passive m) (T := .range (L.own m)) (l := [m]) ⟨obeys.valid, fun _ ⟨_, i, a, e⟩ => ⟨.arr a, List.mem_singleton.1 i ▸ e⟩,
    Set.forall_mem_image.2 fun _ i => List.forall_mem_singleton.2 i, Set.forall_mem_image.2 fun g i => Set.forall_mem_range.2 fun s =>
      obeys.comm (fun n lt => tag _ ⟨s, rfl⟩ n lt ▸ .one_right _) (passes s i).symm⟩ (p.subst (FreeRing.map .op))
  have quot : Y.IsHom k.quot (.range (L.own m)) (Submodule.mkQ _) := fun g i x => .trans (by simp only [Set.indicator_of_mem i]) (k.mkQ g i x)
  have key := h.smul (pow_pos C0 n.length) (δ := 0) (Q := k.quot.comap (L.own m)) <|
    (((e ▸ R'.onto_multiple valid tag (pow_le_pow_left₀ R'.C.2 le _)).trans quot.onto).weaken (by rw [Submodule.range_mkQ, k.quot.space.dim_top]; simp)).smul_comap _
  have small : k.quot.type (.image (.of (.low 0))) ≤ Y.type (.image (.of (.low 0))) - Y.type (((p.subst (FreeRing.map .op)).subst (keep (.op '' L.passive m))).map (.of (.low 0))) := by
    have r : k.quot.op (.low 0) ∘ₗ Submodule.mkQ _ = Submodule.mkQ _ ∘ₗ Y.op (.low 0) := LinearMap.ext fun x => (quot _ ⟨.low, rfl⟩ x).symm
    rw [Ops.type_image, Ops.type_image, Ops.act_of, Ops.act_of, ← LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ _), r, LinearMap.range_comp,
      Mod.dim_map (A := Y.space) (B := k.quot.space), Submodule.ker_mkQ, Ops.type, Ops.solved_map, Ops.act_of]
    refine sub_le_sub_left (Y.space.dim_mono (le_inf LinearMap.map_le_range (le_trans (Submodule.map_mono fun _ => by simp only [Ops.mem_solved, Ops.act_mask, imp_self])
      (Ops.IsHom.solved_le (X := Y.mask (.op '' L.passive m)) (.mask (Ops.isHom_iff.2 ?_)) _)))) _
    exact Set.forall_mem_image.2 fun g _ => obeys.comm (fun _ _ => .one_left _) (low 0 g)
  rw [p.subst_subst (χ := (FreeRing.map Sym.op).comp (keep (L.passive m))) fun g => by by_cases i : g ∈ L.passive m <;> simp [keep, i]] at small l
  have one (k) : ((System.image 1).subst (FreeRing.map (@Sym.op G Λ))).map (.of (.low k)) = .image (.of (.low k)) := by rw [System.image_subst]; simp [System.map]
  rw [Ops.type_comap, System.image_subst, FreeRing.map_of] at key
  obtain ⟨_, Y', -, same⟩ := R.exists_word obeys.valid [m]
  rw [R.type_single _ _ k.quot, ← same] at l
  simp only [Pi.smul_apply, smul_eq_mul, hi, lo, one, ← same]
  exact (Y'.type_map_le ..).trans (l.trans (key.trans (by linarith! [mul_le_mul_of_nonneg_left small pos])))

end Rule
end FormsAsCovers.Summit.Far.Words
