import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers
import Gln.GaussianModel.Foundations.Ultralimits.SiteAction
import Mathlib.GroupTheory.Perm.ViaEmbedding

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Function

@[irreducible] def site : Site × Option Site ↪ Site := Nonempty.some <| Cardinal.le_def .. |>.1 <| by simp

def slot (s : Site) : Site ↪ Site := ⟨fun t => site (s, some t), fun _ _ => by simp⟩

def outer : Site ↪ Site := ⟨fun t => site (t, none), fun _ _ => by simp⟩

open Classical in
def mixed (O : Set Site) (s : Site) : Site ↪ Site :=
  ⟨fun t => site (if t ∈ O then (s, some t) else (t, none)), fun _ _ => by dsimp only; split_ifs <;> simp⟩

variable {O S : Set Site} {s t : Site}

theorem slot_apply : slot s t = site (s, some t) := rfl
theorem outer_apply : outer t = site (t, none) := rfl
theorem mixed_of_mem (h : t ∈ O) : mixed O s t = site (s, some t) := congrArg site (ite_eq_left h)
theorem mixed_of_not (h : t ∉ O) : mixed O s t = site (t, none) := congrArg site (ite_eq_right h)

def Mixed (O : Set Site) (s : Site) (e : Site ↪ Site) : Prop := (∀ t ∈ O, e t = slot s t) ∧ ∀ t ∉ O, e t ∈ range outer

theorem mixed_mixed : Mixed O s (mixed O s) := ⟨fun _ => mixed_of_mem, fun _ n => ⟨_, (mixed_of_not n).symm⟩⟩

theorem Mixed.ne_slot {e u v} (h : Mixed O s e) (n : t ∈ O → s ≠ u) : e t ≠ slot u v := by
  by_cases m : t ∈ O
  · simp [h.1 t m, slot_apply, n m]
  · obtain ⟨_, k⟩ := h.2 t m; simp [← k, slot_apply, outer_apply]

def big : 𝔖 →* 𝔖 := (Equiv.Perm.viaEmbeddingHom site).comp (.mk' (Equiv.prodCongr · (.refl _)) fun _ _ => rfl)

@[simp] theorem big_apply (g : 𝔖) (p) : big g (site p) = site (g p.1, p.2) := Equiv.Perm.viaEmbedding_apply ..

theorem smul_move {α : Type*} [MulAction 𝔖 α] [Nominal α] {e f : Site ↪ Site} {g : 𝔖} {x : α} (o : Lies S x) (h : ∀ t ∈ S, g (e t) = f t) :
    g • move e x = move f x := by
  obtain ⟨T, l, c, o⟩ := o.exists_countable
  obtain ⟨k, a⟩ := GaussianFoundations.Site.exists_extend c e.injective.injOn
  rw [move_eq e o a, smul_smul, move_eq f o]
  exact fun t m => (congrArg g (a t m)).trans (h t (l m))

variable {K : Type} [OpField K] (B : Set K)

def acting (I : Set Site) : Subring K := .centralizer {y | ∃ s ∈ I, ∃ b ∈ B, move (slot s) b = y}

theorem mem_acting {B : Set K} {I x} : x ∈ acting B I ↔ ∀ s ∈ I, ∀ b ∈ B, Commute (move (slot s) b) x :=
  ⟨fun h s m b n => h _ ⟨s, m, b, n, rfl⟩, fun h _ ⟨s, m, b, n, e⟩ => e ▸ h s m b n⟩

theorem lies_range {α : Type*} [MulAction 𝔖 α] [Nominal α] (e : Site ↪ Site) (x : α) : Lies (range e) (move e x) := by
  simpa using lies_move e (Nominal.lies x)

theorem mem_acting_of_lies {I} {x : K} (o : Lies S x) (h : ∀ s ∈ I, ∀ t, slot s t ∉ S) : x ∈ acting B I :=
  mem_acting.2 fun s m b _ => ((lies_range _ b).apart o (by simpa [disjoint_left] using h s m)).commute

def used (I : Finset Site) : Set Site := site '' {p | p.2 = none ∨ p.1 ∈ I}

theorem used_mono : Monotone used := fun _ _ l => image_mono fun _ => Or.imp_right (l ·)

open Classical in
def symbols : Subring K := acting B univ ⊓ {
  carrier := {x | ∃ I, Lies (used I) x}
  zero_mem' := ⟨∅, lies_zero⟩
  one_mem' := ⟨∅, lies_one⟩
  neg_mem' := .imp fun _ => lies_neg
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, lies_add (a.mono (used_mono le_sup_left)) (b.mono (used_mono le_sup_right))⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, lies_mul (a.mono (used_mono le_sup_left)) (b.mono (used_mono le_sup_right))⟩ }

def Symbols : Type := symbols B

namespace Symbols
variable {B}

instance ring : Ring (Symbols B) := inferInstanceAs (Ring (symbols B))

def val : Symbols B →+* K := (symbols B).subtype

@[ext] theorem ext {x y : Symbols B} (h : val x = val y) : x = y := Subtype.ext h

theorem mem (x : Symbols B) (I) : val x ∈ acting B I := mem_acting.2 fun s _ => mem_acting.1 x.2.1 s trivial

instance : SMul 𝔖 (Symbols B) where
  smul g x := ⟨big g • val x, mem_acting.2 fun s _ b m => by
    rw [← smul_move (e := slot (g.symm s)) (g := big g) (Nominal.lies b) (by simp [slot_apply])]
    exact (mem_acting.1 x.2.1 _ trivial b m).map (MulSemiringAction.toRingHom 𝔖 K _), by
    obtain ⟨I, o⟩ := x.2.2
    exact ⟨I.map g.toEmbedding, (o.image _).mono (by rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩; simpa [used] using m)⟩⟩

@[simp] theorem val_smul (g : 𝔖) (x : Symbols B) : val (g • x) = big g • val x := rfl

instance action : MulSemiringAction 𝔖 (Symbols B) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  smul_one _ := by ext; simp
  smul_mul _ _ _ := by ext; simp

def block (S : Set Site) : Set Site := site '' {p | p.1 ∈ S}

theorem disjoint_block {T} (h : Disjoint S T) : Disjoint (block S) (block T) := disjoint_image_of_injective site.injective (h.preimage _)

theorem lies_iff {x : Symbols B} : Lies S x ↔ Lies (block S) (val x) := by
  refine ⟨fun ⟨T, l, c, h⟩ => ?_, fun ⟨T, l, c, h⟩ => ⟨_, ?_, (c.preimage site.injective).image Prod.fst, fun g f => ext (h _ fun u m => ?_)⟩⟩
  · obtain ⟨I, o⟩ := x.2.2
    obtain ⟨A, k, a, o : Lies A (val x)⟩ := o.exists_countable
    have a' := (a.preimage site.injective).image Prod.fst
    obtain ⟨g, g', f, f', d⟩ := GaussianFoundations.Site.exists_move_apart c (a'.mono sdiff_subset) a' a' disjoint_sdiff_right
    have := o.image (big g)
    rw [← val_smul, h g f] at this
    refine (this.inter o).mono ?_
    rintro _ ⟨⟨u, m, rfl⟩, n⟩
    obtain ⟨p, -, rfl⟩ := k m
    rw [big_apply] at n ⊢
    exact ⟨_, l (not_not.1 fun e => disjoint_left.1 d ⟨_, ⟨p, m, rfl⟩, rfl⟩ ⟨_, ⟨_, n, rfl⟩, f' _ ⟨⟨_, n, rfl⟩, e⟩⟩), rfl⟩
  · rintro _ ⟨p, m, rfl⟩; simpa [block] using l m
  · obtain ⟨p, -, rfl⟩ := l m; simp [f _ ⟨p, m, rfl⟩]

instance : NRing (Symbols B) where
  lies x := lies_iff.2 (x.2.2.elim fun _ o => o.mono (image_mono (subset_univ _)))
  commute := fun ⟨_, a, b⟩ => ext ((lies_iff.1 a).apart (lies_iff.1 b) (disjoint_block disjoint_compl_right)).commute

theorem mem_of_outer {x : K} (o : Lies (range outer) x) : x ∈ symbols B :=
  ⟨mem_acting_of_lies B o (by simp [slot_apply, outer_apply]), ∅, o.mono (range_subset_iff.2 fun _ => ⟨_, .inl rfl, rfl⟩)⟩

variable (B) in
def const : K →+* Symbols B := (moveHom outer).codRestrict (symbols B) fun x => mem_of_outer (lies_range _ x)

@[simp] theorem val_const (a : K) : val (const B a) = move outer a := rfl

theorem const_smul (g : 𝔖) (a : K) : const B (g • a) = g • const B a := ext (move_smul _ (by simp [outer_apply]) a)

theorem swaps (t : Finset (Symbols B)) : ∃ I : Finset Site, ∀ (g : 𝔖) (T : Set Site), T.Countable → ↑I ⊆ T → (∀ s ∈ T, g s = s) →
    ∃ θ : Symbols B, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ x ∈ t, θ * x = g • x * θ := by
  classical
  choose I o using fun x : Symbols B => x.2.2
  refine ⟨t.sup I, fun g T c l f => ?_⟩
  obtain ⟨A, k, a, o⟩ := (lies_pi (x := fun x : t => val x.1).2 fun x => (o x).mono (used_mono (Finset.le_sup x.2))).exists_countable
  obtain ⟨x, m⟩ := countable_iff_exists_subset_range.1 t.countable_toSet
  have fix (u) (h : u ∈ A \ outer '' Tᶜ) : big g u = u := by
    obtain ⟨⟨s, v⟩, m, rfl⟩ := k h.1
    simp [f s (m.elim (fun e => not_not.1 fun n => h.2 ⟨s, n, by simp_all [outer_apply]⟩) (l ·))]
  obtain ⟨θ, u, p, e⟩ := OpField.swaps (big g) _ (fun n => val (x n)) (a.mono sdiff_subset) fix
  obtain ⟨j, out⟩ := exists_sites_embedding (c.union ((a.union (a.image (big g))).preimage outer.injective))
  simp only [mem_union (a := T), not_or, mem_preimage] at out
  obtain ⟨w, hw⟩ : ∃ w : Site ↪ Site, ∀ u, w u = if u ∈ A ∪ big g '' A then u else outer (j (0, u)) :=
    ⟨⟨fun u => if u ∈ A ∪ big g '' A then u else outer (j (0, u)), fun u v => by
      dsimp only; have := (out (0, u)).2; have := (out (0, v)).2; split_ifs <;> grind [Embedding.apply_eq_iff_eq]⟩, fun _ => rfl⟩
  have q : Lies (outer '' Tᶜ) (moveHom w θ) := (lies_move w p).mono <| by
    rintro _ ⟨v, n, rfl⟩
    rw [hw]; split_ifs with h; swap; exact ⟨_, (out _).1, rfl⟩
    by_contra r
    obtain h | ⟨y, h, rfl⟩ := h; exact n ⟨h, r⟩
    refine n ⟨(fix y ⟨h, ?_⟩).symm ▸ h, r⟩
    rintro ⟨s, out, rfl⟩
    exact r ⟨g s, fun m => out (by rwa [g.injective (f _ m)] at m), by simp [outer_apply]⟩
  replace u := u.map (moveHom w)
  have q' := q.mono (image_subset_range ..)
  refine ⟨⟨_, mem_of_outer q'⟩, isUnit_iff_exists.2 ⟨⟨_, mem_of_outer (lies_inverse q')⟩, ext (Ring.mul_inverse_cancel _ u), ext (Ring.inverse_mul_cancel _ u)⟩,
    lies_iff.2 (q.mono (image_subset_iff.2 fun s n => ⟨(s, none), n, rfl⟩)), fun y n => ext ?_⟩
  obtain ⟨i, rfl⟩ := m n
  have r := o.apply ⟨_, n⟩
  have := congrArg (moveHom w) (e i)
  rwa [map_mul, map_mul, moveHom_apply w (val _), moveHom_apply w (_ • _), move_eq_self w r fun _ m => by simp [hw, m],
    move_eq_self w (r.image _) fun _ m => by rw [hw, ite_eq_left (.inr m)]] at this

end Symbols

def Across (O : Set Site) (x y : K) : Prop :=
  ∀ e f : Site ↪ Site, (∀ t ∈ O, e t = f t) → (∀ t ∉ O, ∀ u, e t ≠ f u) → Commute (move e x) (move f y)

theorem Across.commute {x y : K} {e} (h : Across O x y) (m : Mixed O s e) (u) : Commute (move e x) (move (slot u) y) := by
  obtain rfl | n := eq_or_ne s u
  · exact h _ _ m.1 fun _ n _ => m.ne_slot (absurd · n)
  · exact ((lies_range ..).apart (lies_range ..) (disjoint_range_iff.2 fun _ _ => m.ne_slot fun _ => n)).commute

end Grand.Lift
