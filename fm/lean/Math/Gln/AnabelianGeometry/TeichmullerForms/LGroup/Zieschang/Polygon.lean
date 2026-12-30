import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Zieschang
open Equiv

class Sides (Λ : Type) where
  bar : Λ → Λ
  o : Λ
  bar_bar : ∀ y, bar (bar y) = y
  bar_o : bar o = o

export Sides (bar o bar_bar bar_o)
attribute [simp] bar_bar bar_o
attribute [local grind =] bar_o
local grind_pattern bar_bar => bar y

variable {Λ G : Type} [Group G]

def OneOrbit (π : Perm Λ) : Prop := ∀ f : Λ → Prop, (∀ y, f y → f (π y)) → ∀ x y, f x → f y

theorem OneOrbit.inv {π : Perm Λ} (h : OneOrbit π) : OneOrbit π⁻¹ := fun f hf x y =>
  not_imp_not.1 (h (¬ f ·) (fun z => mt fun hz => by simpa using hf _ hz) y x)

theorem OneOrbit.eq {π : Perm Λ} (h : OneOrbit π) {x : Λ} (hx : π x = x) (y : Λ) : x = y :=
  h (x = ·) (fun _ e => e ▸ hx.symm) x y rfl

theorem OneOrbit.move [DecidableEq Λ] {π : Perm Λ} (h : OneOrbit π) {u x z : Λ} (hu : π u = x)
    (hz : x ≠ z) : OneOrbit (swap x z * π * swap u x) := by
  intro f hf p q hp
  have hux : u ≠ x := fun e => hz (h.eq (e ▸ hu) z)
  have hπ (y) : π y = x ↔ y = u := hu ▸ π.injective.eq_iff
  simp only [Perm.mul_apply, swap_apply_def] at hf
  have hxz : f x → f z := by simpa [hux.symm, hu] using hf x
  have key (y) : f (if y = x then u else y) := by
    refine h (fun y => f (if y = x then u else y)) (fun y => ?_) (if p = x then z else p) y (by grind)
    have := hf u; have := hf y; have := hπ y; have := hπ x
    clear hf hπ
    grind
  obtain ⟨y, hy⟩ := π.surjective z
  have := key q; have := key y; have := hf y; have := hf u
  clear hf hπ key
  grind

variable [Sides Λ]

def pairing : Perm Λ := ⟨bar, bar, bar_bar, bar_bar⟩

@[simp] theorem pairing_apply (y : Λ) : pairing y = bar y := rfl

@[simp] theorem bar_inj {y z : Λ} : bar y = bar z ↔ y = z := pairing.injective.eq_iff

@[simp] theorem bar_eq_o {y : Λ} : bar y = o ↔ y = o := by rw [← bar_inj, bar_bar, bar_o]

variable (Λ G) in
structure Polygon where
  next : Perm Λ
  src : Λ → G
  tgt : Λ → G

namespace Polygon
variable (s : Polygon Λ G)

def side (y : Λ) : G := (s.src y)⁻¹ * s.tgt y

def loop (P : G) : G := P⁻¹ * (s.src o * (s.tgt o)⁻¹) * P

theorem loop_mul (P v : G) : s.loop (P * v) = v⁻¹ * s.loop P * v := by simp [loop, mul_assoc]

theorem loop_tgt (y : Λ) : s.loop (s.tgt y) = (s.side y)⁻¹ * s.loop (s.src y) * s.side y := by
  simp [loop, side, mul_assoc]

structure Valid : Prop where
  src_next : ∀ y, s.src (s.next y) = s.tgt y
  side_bar : ∀ y, bar y ≠ y → s.side (bar y) = (s.side y)⁻¹
  face : OneOrbit s.next
  vertex : OneOrbit (s.next * pairing)
  independent : ∀ χ : Λ → ℤˣ, (∀ y, χ (bar y) = χ y) → ∃ f : G →* ℤˣ, ∀ y ≠ o, f (s.side y) = χ y

@[simps] def mirror : Polygon Λ G := ⟨s.next⁻¹, s.tgt, s.src⟩

omit [Sides Λ] in
@[simp] theorem mirror_side (y : Λ) : s.mirror.side y = (s.side y)⁻¹ := by simp [side]

@[simp] theorem mirror_loop (P : G) : s.mirror.loop P = (s.loop P)⁻¹ := by simp [loop, mul_assoc]

@[simps] def map (f : MulAut G) : Polygon Λ G := ⟨s.next, (f <| s.src ·), (f <| s.tgt ·)⟩

omit [Sides Λ] in
@[simp] theorem map_side (f : MulAut G) (y : Λ) : (s.map f).side y = f (s.side y) := by simp [side]

@[simp] theorem map_loop (f : MulAut G) (P : G) : (s.map f).loop (f P) = f (s.loop P) := by simp [loop]

variable {s} {u w x y : Λ}

theorem Valid.mirror (h : s.Valid) : s.mirror.Valid where
  src_next y := by simp [← h.src_next]
  side_bar y hy := by simp [h.side_bar y hy]
  face := h.face.inv
  vertex f hf x y := by
    simpa using h.vertex.inv (f <| bar ·) (fun z => by simpa [pairing] using hf (bar z)) (bar x) (bar y)
  independent χ hχ := by simpa using h.independent χ hχ

theorem Valid.map (h : s.Valid) (f : MulAut G) : (s.map f).Valid where
  src_next y := by simp [h.src_next]
  side_bar y hy := by simp [h.side_bar y hy]
  face := h.face
  vertex := h.vertex
  independent χ hχ := let ⟨e, he⟩ := h.independent χ hχ; ⟨e.comp f.symm, by simpa using he⟩

theorem Valid.next_ne (h : s.Valid) (hu : u ≠ o) (hw : s.next u = w) : w ≠ u ∧ w ≠ bar u :=
  ⟨fun e => hu (h.face.eq (hw.trans e) o), fun e => hu (bar_eq_o.1 (h.vertex.eq (by simp [hw, e]) o))⟩

variable [DecidableEq Λ]

theorem Valid.exists_sign (h : s.Valid) (x : Λ) :
    ∃ f : G →* ℤˣ, ∀ y ≠ o, f (s.side y) = if y = x ∨ y = bar x then -1 else 1 :=
  h.independent _ fun y => if_congr (by grind) rfl rfl

theorem Valid.side_ne_one (h : s.Valid) (hy : y ≠ o) : s.side y ≠ 1 := fun e => by
  obtain ⟨f, hf⟩ := h.exists_sign y
  simpa [e] using hf y hy

theorem Valid.eq_or_eq_bar (h : s.Valid) (hx : x ≠ o) (hy : y ≠ o)
    (e : s.side y = s.side x ∨ s.side y = (s.side x)⁻¹) : y = x ∨ y = bar x := by
  obtain ⟨f, hf⟩ := h.exists_sign x
  by_contra hn
  obtain e | e := e <;> simpa [hf, hx, hy, hn] using congr(f $e)

variable (s) in
@[simps] def slide (u w : Λ) : Polygon Λ G where
  next := swap w (bar u) * s.next * swap u w
  src y := if y = w then s.src (bar u) else if y = bar u then s.src (bar u) * s.side w else s.src y
  tgt y := if y = w then s.src (bar u) * s.side w else if y = u then s.tgt u * s.side w else s.tgt y

theorem slide_side (h : w ≠ u ∧ w ≠ bar u) (y : Λ) : (s.slide u w).side y =
    (if y = bar u then (s.side w)⁻¹ else 1) * s.side y * if y = u then s.side w else 1 := by
  by_cases hy : y = w
  · simp [side, hy, h]
  simp only [side, slide, hy, ite_false]
  split_ifs with h₁ h₂ h₂ <;> (try rw [← h₁]) <;> (try rw [← h₂]) <;> group

theorem slide_o (hu : u ≠ o) (hw : w ≠ o) : (s.slide u w).src o = s.src o ∧ (s.slide u w).tgt o = s.tgt o := by
  simp [eq_comm (a := o), hu, hw]

theorem Valid.slide (h : s.Valid) (hu : u ≠ o) (hw : w ≠ o) (e : s.next u = w) : (s.slide u w).Valid := by
  have hne := h.next_ne hu e
  refine ⟨fun y => ?_, fun y hy => ?_, h.face.move e hne.2, ?_, fun χ hχ => ?_⟩
  · have : s.tgt u * s.side w = s.tgt w := by simp [side, ← h.src_next u, e]
    have := h.src_next y; have := h.src_next w
    have := s.next.injective.eq_iff (a := y) (b := u); have := s.next.injective.eq_iff (a := w) (b := u)
    simp only [slide_src, slide_tgt, slide_next, Perm.mul_apply, swap_apply_def]
    grind
  · simp only [slide_side hne, h.side_bar y hy, bar_inj, show bar y = u ↔ y = bar u by grind]
    split_ifs <;> group
  · have := (h.vertex.inv.move (u := w) (x := bar u) (z := bar w)
      (Perm.inv_eq_iff_eq.2 (by simp [e])) (by simpa using hne.1.symm)).inv
    simpa [mul_assoc, mul_swap_eq_swap_mul pairing] using this
  obtain ⟨f, hf⟩ := h.independent
    (fun y => (if y = bar u then χ w else 1) * χ y * if y = u then χ w else 1) fun y => by
      simp only [hχ, bar_inj, show bar y = u ↔ y = bar u by grind]
      ac_rfl
  refine ⟨f, fun y hy => ?_⟩
  have hfw : f (s.side w) = χ w := by simpa [hne] using hf w hw
  simp only [slide_side hne, map_mul, apply_ite f, map_inv, map_one, hfw, hf y hy]
  split_ifs <;> simp [mul_assoc, -Int.units_inv_eq_self]

variable (s) in
structure IsPush (x : Λ) (p : MulAut G) : Prop where
  loop : p (s.loop (s.tgt (bar x))) = s.loop (s.src x)
  side : ∀ y ≠ o, p (s.side y) =
    (if y = x then (s.loop (s.src x))⁻¹ else 1) * s.side y * if y = bar x then s.loop (s.src x) else 1

variable (s) in
def HasPushes (D : Subgroup (MulAut G)) : Prop := ∀ x ≠ o, ∃ p ∈ D, s.IsPush x p

variable {p q : MulAut G} {D : Subgroup (MulAut G)}

theorem IsPush.mirror (h : s.IsPush (bar x) p) : s.mirror.IsPush x p⁻¹ := by
  have hl := h.loop
  rw [bar_bar] at hl
  refine ⟨p.injective (by simp [hl]), fun y hy => p.injective ?_⟩
  simp only [MulAut.apply_inv_self, mirror_side, map_mul, map_inv, h.side y hy, bar_bar]
  split_ifs <;> simp [hl, mul_assoc]

theorem HasPushes.mirror (h : s.HasPushes D) : s.mirror.HasPushes D := fun x hx =>
  let ⟨p, hp, h⟩ := h (bar x) (by simpa); ⟨p⁻¹, inv_mem hp, h.mirror⟩

theorem IsPush.map (h : s.IsPush x p) (f : MulAut G) : (s.map f).IsPush x (f * p * f⁻¹) :=
  ⟨by simp [h.loop], fun y hy => by simp [h.side y hy, apply_ite f]⟩

theorem IsPush.inv (h : s.IsPush x p) (hs : s.Valid) (hx : bar x ≠ x) : s.IsPush (bar x) p⁻¹ := by
  have hv : p (s.side x) = (s.loop (s.src x))⁻¹ * s.side x := by simpa [hx.symm] using h.side x (by grind)
  have hl : p (s.loop (s.src (bar x))) = s.loop (s.tgt x) := by
    have : s.loop (s.src (bar x)) = (s.side x)⁻¹ * s.loop (s.tgt (bar x)) * s.side x := by
      simp [loop_tgt, hs.side_bar x hx, mul_assoc]
    simp [this, hv, h.loop, s.loop_tgt x, mul_assoc]
  refine ⟨p.injective (by simp [hl]), fun y hy => p.injective ?_⟩
  by_cases h₁ : y = x
  · simp [h₁, hx.symm, hv, hl, loop_tgt, mul_assoc]
  by_cases h₂ : y = bar x
  · simp [h₂, hx, hs.side_bar x hx, hv, hl, loop_tgt, mul_assoc]
  simp [h₁, h₂, h.side y hy]

theorem HasPushes.slide (h : s.HasPushes D) (hs : s.Valid) (hu : u ≠ o) (hw : w ≠ o) (e : s.next u = w) :
    (s.slide u w).HasPushes D := by
  have hne := hs.next_ne hu e
  have hne' : bar w ≠ u ∧ bar w ≠ bar u ∧ u ≠ w ∧ bar u ≠ w ∧ u ≠ bar w := by grind
  have hloop (P) : (s.slide u w).loop P = s.loop P := by simp only [loop, slide_o hu hw]
  have hsrc : s.tgt u = s.src w := by rw [← e, hs.src_next]
  obtain ⟨p, hpD, hp⟩ := h (bar u) (by simpa)
  obtain ⟨q, hqD, hq⟩ := h w hw
  have hpl : p (s.loop (s.src w)) = s.loop (s.src (bar u)) := by simpa [hsrc] using hp.loop
  have hpw : p (s.side w) = s.side w := by simpa [hne] using hp.side w hw
  have hp' : (s.slide u w).IsPush (bar u) p := by
    refine ⟨by simp [hloop, hne', loop_mul, hsrc, hpl, hpw], fun y hy => ?_⟩
    simp only [slide_side hne, hloop, map_mul, hp.side y hy, bar_bar]
    split_ifs <;> simp [hne', loop_mul, hpw, mul_assoc]
  obtain ⟨r, hrD, hr⟩ : ∃ r ∈ D, (s.slide u w).IsPush w r := by
    have hql := hq.loop
    have hqw := hq.side w hw
    by_cases hb : bar w = w
    · have hps (y) (hy : y ≠ o) := hp'.mirror.side y hy
      have hpi := hp'.mirror.loop
      have ht : s.tgt u * s.side w = s.tgt w := by simp [hsrc, side]
      simp only [mirror_side, mirror_loop, mirror_src, mirror_tgt, slide_src, slide_tgt, hloop, hne', ht,
        ite_true, ite_false, map_inv, inv_eq_iff_eq_inv, inv_inv] at hps hpi
      simp only [hb, ite_true] at hql hqw
      refine ⟨p * q * p⁻¹, mul_mem (mul_mem hpD hqD) (inv_mem hpD), ?_, fun y hy => ?_⟩
      · simp only [hloop, hb, slide_src, slide_tgt, ite_true, MulAut.mul_apply, hpi, hql, hpl]
      rw [MulAut.mul_apply, hps y hy]
      simp only [MulAut.mul_apply, slide_side hne, hloop, map_mul, map_inv, hq.side y hy, hp.side y hy,
        bar_bar, hb]
      split_ifs <;> first | (exfalso; grind) | simp [hql, hqw, hpl, hpw, mul_assoc]
    refine ⟨p * q, mul_mem hpD hqD, by simp [hloop, hb, hne', hql, hpl], fun y hy => ?_⟩
    simp only [MulAut.mul_apply, slide_side hne, hloop, map_mul, hq.side y hy, hp.side y hy, bar_bar]
    split_ifs <;> first | (exfalso; grind) | simp [hqw, Ne.symm hb, hpl, hpw, mul_assoc]
  have both {x y r} (hD : r ∈ D) (hr : (s.slide u w).IsPush x r) (hy : y = x ∨ y = bar x) :
      ∃ r ∈ D, (s.slide u w).IsPush y r := by
    by_cases hx : y = x
    · exact ⟨r, hD, hx ▸ hr⟩
    obtain rfl := hy.resolve_left hx
    exact ⟨r⁻¹, inv_mem hD, hr.inv (hs.slide hu hw e) hx⟩
  intro x hx
  by_cases h₁ : x = w ∨ x = bar w
  · exact both hrD hr h₁
  by_cases h₂ : x = bar u ∨ x = bar (bar u)
  · exact both hpD hp' h₂
  have hn : x ≠ w ∧ x ≠ bar u ∧ bar x ≠ w ∧ bar x ≠ u ∧ w ≠ x ∧ w ≠ bar x := by grind
  obtain ⟨t, htD, ht⟩ := h x hx
  refine ⟨t, htD, by simp [hloop, hn, ht.loop], fun y hy => ?_⟩
  simp only [slide_side hne, hloop, map_mul, ht.side y hy]
  split_ifs <;> first | (exfalso; grind) | simp [ht.side w hw, hn]

end Polygon

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Zieschang
