import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.KroneckerFunctionDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings.FayIdentity
variable {E k Λ T : Type} [Field E] [Field k] [AddCommGroup T] [Module E T]

abbrev W (E : Type) : Type := Bool × E × E

def Edge (u v : W E) : Prop := (u.2.1 = v.2.1 ∨ u.1 = false ∧ v.1 = false) ∧ (u.2.2 = v.2.2 ∨ u.1 = true ∧ v.1 = true)

omit [Field E] in
lemma Edge.refl (u : W E) : Edge u u := ⟨.inl rfl, .inl rfl⟩

def pochhammerOctagon (b a : E) (e : W E → W E → k) : k :=
  e (false, b, a) (true, b, a) - e (false, b, 0) (true, b, 0) - e (false, 0, a) (true, 0, a) + e (false, 0, 0) (true, 0, 0)
  + e (false, 0, a) (false, b, a) - e (false, 0, 0) (false, b, 0) - e (true, b, 0) (true, b, a) + e (true, 0, 0) (true, 0, a)

section
variable {b a : E} {e e' : W E → W E → k}
lemma oct_congr_on_edges (h : ∀ u v, Edge u v → e u v = e' u v) : pochhammerOctagon b a e = pochhammerOctagon b a e' := by
  rw [pochhammerOctagon, pochhammerOctagon, h, h, h, h, h, h, h, h] <;> simp [Edge]
lemma oct_eq_zero_of_edges (h : ∀ u v, Edge u v → e u v = 0) : pochhammerOctagon b a e = 0 := by rw [oct_congr_on_edges h]; simp [pochhammerOctagon]
lemma oct_add_distrib : pochhammerOctagon b a (fun u v => e u v + e' u v) = pochhammerOctagon b a e + pochhammerOctagon b a e' := by simp only [pochhammerOctagon]; ring
lemma oct_mul_left (r : k) : pochhammerOctagon b a (fun u v => r * e u v) = r * pochhammerOctagon b a e := by simp only [pochhammerOctagon]; ring
lemma oct_mul_right (r : k) : pochhammerOctagon b a (fun u v => e u v * r) = pochhammerOctagon b a e * r := by simp only [pochhammerOctagon]; ring

lemma oct_eq_dif_dif (f : T → k) (x l t : T) (h : ∀ u v, Edge u v → u.1 = v.1 → e u v = 0)
    (hf : ∀ b a : E, e (false, b, a) (true, b, a) = f (t + b • x + a • l)) : pochhammerOctagon b a e = dif (b • x) (dif (a • l) f) t := by
  have h1 (a) : e (false, 0, a) (false, b, a) = 0 := h _ _ (by simp [Edge]) rfl
  have h2 (b) : e (true, b, 0) (true, b, a) = 0 := h _ _ (by simp [Edge]) rfl
  simp only [pochhammerOctagon, h1, h2, hf, dif, zero_smul, add_zero]; ring
end

def tor (b a b' a' : E) (c : W E × W E → W E × W E → W E × W E → k) : k :=
  pochhammerOctagon b a fun u u' => pochhammerOctagon b' a' fun v v' => c (u, v) (u', v) (u', v') - c (u, v) (u, v') (u', v')

def del {V : Type} (h : V → V → k) (x y z : V) : k := h y z - h x z + h x y

def Edge₂ (x y : W E × W E) : Prop := Edge x.1 y.1 ∧ Edge x.2 y.2

section
variable {b a b' a' : E} {c c' : W E × W E → W E × W E → W E × W E → k}
lemma tor_add : tor b a b' a' (fun x y z => c x y z + c' x y z) = tor b a b' a' c + tor b a b' a' c' := by
  simp only [tor, add_sub_add_comm, oct_add_distrib]
lemma tor_mul (r : k) : tor b a b' a' (fun x y z => r * c x y z) = r * tor b a b' a' c := by
  simp only [tor, ← mul_sub, oct_mul_left]
lemma tor_congr (h : ∀ x y z, Edge₂ x y → Edge₂ x z → Edge₂ y z → c x y z = c' x y z) : tor b a b' a' c = tor b a b' a' c' :=
  oct_congr_on_edges fun u u' hu => oct_congr_on_edges fun v v' hv => by
    rw [h (u, v) (u', v) (u', v') ⟨hu, .refl _⟩ ⟨hu, hv⟩ ⟨.refl _, hv⟩, h (u, v) (u, v') (u', v') ⟨.refl _, hv⟩ ⟨hu, hv⟩ ⟨hu, .refl _⟩]
lemma tor_del (h : W E × W E → W E × W E → k) : tor b a b' a' (del h) = 0 := by
  have (g : W E → k) : pochhammerOctagon b a (fun u u' => g u' - g u) = 0 := by simp only [pochhammerOctagon]; ring
  refine (oct_congr_on_edges fun u u' _ => ?_).trans (this fun u => pochhammerOctagon b' a' fun v v' => h (u, v) (u, v'))
  simp only [pochhammerOctagon, del]; ring
lemma tor_cup (e e' : W E → W E → k) (h : ∀ u, e u u = 0) :
    tor b a b' a' (fun x y z => e x.1 y.1 * e' y.2 z.2) = pochhammerOctagon b a e * pochhammerOctagon b' a' e' := by
  simp only [tor, h, zero_mul, sub_zero, oct_mul_left, oct_mul_right]
end

variable (al : Λ → Submodule E T)

def Adj (u v : Λ × T) : Prop := u.2 - v.2 ∈ al u.1 ∧ u.2 - v.2 ∈ al v.1
def tr (t : T) (u : Λ × T) : Λ × T := (u.1, t + u.2)

def Closed (c : Λ × T → Λ × T → Λ × T → k) : Prop :=
  ∀ w x y z, [w, x, y, z].Pairwise (Adj al) → c x y z - c w y z + c w x z - c w x y = 0

def Van (c : Λ × T → Λ × T → Λ × T → k) (t : T) : Prop :=
  ∀ x y z, [x, y, z].Pairwise (Adj al) → t ∈ al x.1 → t ∈ al y.1 → t ∈ al z.1 → c x y z = 0

variable {al} {c : Λ × T → Λ × T → Λ × T → k}

@[simp] lemma adj_same (p q : Λ) (t : T) : Adj al (p, t) (q, t) := by simp [Adj]
@[simp] lemma adj_self (u : Λ × T) : Adj al u u := adj_same _ _ _
@[simp] lemma adj_tr_tr (t : T) (u v : Λ × T) : Adj al (tr t u) (tr t v) ↔ Adj al u v := by simp [Adj, tr]
lemma adj_tr {t : T} {u v : Λ × T} (h : t ∈ al u.1) (h' : t ∈ al v.1) : Adj al u (tr t v) ↔ Adj al u v := by
  simp only [Adj, tr, sub_add_eq_sub_sub_swap, Submodule.sub_mem_iff_left _ h, Submodule.sub_mem_iff_left _ h']

lemma Closed.add_del (hc : Closed al c) (h) : Closed al (c + del h) := fun w x y z a => by
  simp only [Pi.add_apply, del]; linear_combination hc w x y z a

theorem exists_van {ι : Type} (c : ι → Λ × T → Λ × T → Λ × T → k) (hc : ∀ i, Closed al (c i)) (L : List T)
    (hL : ∀ t ∈ L, ∀ i, ∃ j, ∀ x y z, [x, y, z].Pairwise (Adj al) → c i x y z = c j (tr t x) (tr t y) (tr t z) - c j x y z) (i) :
    ∃ h, ∀ t ∈ L, Van al (c i + del h) t := by
  classical
  induction L generalizing i with
  | nil => exact ⟨0, by simp⟩
  | cons t L ih =>
    obtain ⟨j, hj⟩ := hL t (by simp) i
    obtain ⟨h, hh⟩ := ih (fun s hs => hL s (by simp [hs])) j
    have cl := (hc j).add_del h
    generalize hd : c j + del h = d at hh cl
    let π (x y : Λ × T) : k := if t ∈ al x.1 ∧ t ∈ al y.1 then d x (tr t x) (tr t y) - d x y (tr t y) else 0
    refine ⟨fun x y => h (tr t x) (tr t y) - h x y - π x y, fun s hs x y z a hx hy hz => ?_⟩
    obtain ⟨⟨xy, xz⟩, yz⟩ : (Adj al x y ∧ Adj al x z) ∧ Adj al y z := by simpa using a
    suffices d (tr t x) (tr t y) (tr t z) - d x y z = del π x y z by
      rw [← hd] at this
      simp only [Pi.add_apply, del, hj x y z a] at this ⊢
      linear_combination this
    rcases List.mem_cons.1 hs with rfl | hs
    · simp only [del, π, hx, hy, hz, and_self, if_true]
      linear_combination cl x (tr s x) (tr s y) (tr s z) (by simp [adj_tr, hx, hy, hz, xy, xz, yz])
        - cl x y (tr s y) (tr s z) (by simp [adj_tr, hx, hy, hz, xy, xz, yz])
        + cl x y z (tr s z) (by simp [adj_tr, hx, hy, hz, xy, xz, yz])
    · have v := hh s hs
      have p {x y} (a : Adj al x y) (hx : s ∈ al x.1) (hy : s ∈ al y.1) : π x y = 0 := ite_eq_right_iff.2 fun m => by
        rw [v x (tr t x) (tr t y) (by simp [adj_tr, m, a]) hx hx hy, v x y (tr t y) (by simp [adj_tr, m, a]) hx hy hy, sub_self]
      rw [del, p xy hx hy, p xz hx hz, p yz hy hz, v x y z a hx hy hz, v (tr t x) (tr t y) (tr t z) (by simp [xy, xz, yz]) hx hy hz,
        add_zero]

variable (Λ T) in
structure Frame where
  v : Bool → Bool → Λ
  (x l x' l' : T)

namespace Frame
variable (A : Frame Λ T)

variable (al) in
structure Ok : Prop where
  x : ∀ j, A.x ∈ al (A.v false j)
  l : ∀ j, A.l ∈ al (A.v true j)
  x' : ∀ j, A.x' ∈ al (A.v j false)
  l' : ∀ j, A.l' ∈ al (A.v j true)

def vx (t : T) (u : W E × W E) : Λ × T := (A.v u.1.1 u.2.1, t + u.1.2.1 • A.x + u.1.2.2 • A.l + u.2.2.1 • A.x' + u.2.2.2 • A.l')
def dirs : List T := [A.x, A.l, A.x', A.l']

variable (c) in
def val (b a b' a' : E) (t : T) : k := tor b a b' a' fun x y z => c (A.vx t x) (A.vx t y) (A.vx t z)

variable (c) in
def symb (t : T) : k :=
  c (A.v false false, t) (A.v true false, t) (A.v true true, t) - c (A.v false false, t) (A.v false true, t) (A.v true true, t)

lemma val_del (h) (b a b' a' : E) : A.val (c + del h) b a b' a' = A.val c b a b' a' := funext fun t =>
  tor_add.trans (add_eq_left.2 (tor_del fun x y => h (A.vx t x) (A.vx t y)))

variable {A}
lemma Ok.adj (h : A.Ok al) (t : T) {u v u' v' : W E} (hu : Edge u u') (hv : Edge v v') : Adj al (A.vx t (u, v)) (A.vx t (u', v')) := by
  have : (A.vx t (u, v)).2 - (A.vx t (u', v')).2 =
      (u.2.1 - u'.2.1) • A.x + (u.2.2 - u'.2.2) • A.l + (v.2.1 - v'.2.1) • A.x' + (v.2.2 - v'.2.2) • A.l' := by
    simp only [vx]; module
  rw [Adj, ← Submodule.mem_inf, this]
  refine add_mem (add_mem (add_mem (hu.1.elim ?_ ?_) (hu.2.elim ?_ ?_)) (hv.1.elim ?_ ?_)) (hv.2.elim ?_ ?_) <;> intro e <;>
    first | (rw [e, sub_self, zero_smul]; exact zero_mem _) | exact Submodule.smul_mem _ _ (by simp [vx, e, h.x, h.l, h.x', h.l'])

lemma Ok.val_eq (h : A.Ok al) (hv : ∀ t ∈ A.dirs, Van al c t) (b a b' a' : E) :
    A.val c b a b' a' = dif (b • A.x) (dif (a • A.l) (dif (b' • A.x') (dif (a' • A.l') (A.symb c)))) := by
  funext t
  have z {u u' v v' : W E} (eu : Edge u u') (ev : Edge v v') (e : u.1 = u'.1 ∨ v.1 = v'.1) :
      c (A.vx t (u, v)) (A.vx t (u', v)) (A.vx t (u', v')) - c (A.vx t (u, v)) (A.vx t (u, v')) (A.vx t (u', v')) = 0 := by
    obtain ⟨s, hs, h1, h2, h3, h4⟩ : ∃ s ∈ A.dirs, s ∈ al (A.v u.1 v.1) ∧ s ∈ al (A.v u'.1 v.1) ∧ s ∈ al (A.v u.1 v'.1) ∧
        s ∈ al (A.v u'.1 v'.1) := by
      rcases e with e | e <;> rw [e]
      · cases u'.1 <;> simp [dirs, h.x, h.l]
      · cases v'.1 <;> simp [dirs, h.x', h.l']
    rw [hv s hs _ (A.vx t (u', v)) _ (by simp [h.adj, eu, ev, Edge.refl]) h1 h2 h4,
      hv s hs _ (A.vx t (u, v')) _ (by simp [h.adj, eu, ev, Edge.refl]) h1 h3 h4, sub_self]
  exact oct_eq_dif_dif _ _ _ _ (fun u u' eu e => oct_eq_zero_of_edges fun v v' ev => z eu ev (.inl e)) fun b a =>
    oct_eq_dif_dif _ _ _ _ (fun v v' ev e => z (by simp [Edge]) ev (.inr e)) fun _ _ => rfl
end Frame

lemma Closed.move (hc : Closed al c) {x l : T} (vx : Van al c x) (vl : Van al c l) {p p' q q' r r' : Λ} (t : T)
    (h1 : x ∈ al p) (h2 : x ∈ al p') (h3 : x ∈ al q) (h4 : x ∈ al q') (k1 : l ∈ al q) (k2 : l ∈ al q') (k3 : l ∈ al r) (k4 : l ∈ al r') :
    c (p', t) (q', t) (r', t) = c (p, t) (q, t) (r, t) + c (p, t) (r, t) (r', t) - c (p, t) (p', t) (r', t) := by
  linear_combination hc (p, t) (p', t) (q', t) (r', t) (by simp) - hc (p, t) (q, t) (q', t) (r', t) (by simp)
    + hc (p, t) (q, t) (r, t) (r', t) (by simp) + vx (p, t) (p', t) (q', t) (by simp) h1 h2 h4
    - vx (p, t) (q, t) (q', t) (by simp) h1 h3 h4 + vl (q, t) (q', t) (r', t) (by simp) k1 k2 k4
    - vl (q, t) (r, t) (r', t) (by simp) k1 k3 k4

theorem fay_identity_of_vanishing (hc : Closed al c) {A B C : Frame Λ T} (hA : A.Ok al) (hB : B.Ok al) (hC : C.Ok al)
    (eB : B.dirs = [A.x - A.x', A.l, A.x', A.l + A.l']) (eC : C.dirs = [A.x, B.l', -B.x, A.l'])
    (hv : ∀ t ∈ A.dirs ++ B.dirs ++ C.dirs, Van al c t) (a₁ a₂ a₃ : E) :
    dif B.x (dif (a₃ • B.l') (A.val c 1 a₁ 1 a₂)) =
      dif A.x (dif (a₂ • A.l') (B.val c 1 a₁ 1 a₃)) + dif A.x' (dif (a₁ • A.l) (C.val c 1 a₃ (-1) a₂)) := by
  simp only [Frame.dirs, List.cons.injEq, and_true] at eB eC
  obtain ⟨b1, b2, b3, b4⟩ := eB
  obtain ⟨c1, c2, c3, c4⟩ := eC
  simp only [List.forall_mem_append] at hv
  obtain ⟨⟨vA, vB⟩, vC⟩ := hv
  rw [hA.val_eq vA, hB.val_eq vB, hC.val_eq vC]
  simp only [Frame.dirs, List.forall_mem_cons] at vB vC
  have mx : B.x ∈ al (A.v false false) := b1 ▸ sub_mem (hA.x _) (hA.x' _)
  have ml : B.l' ∈ al (A.v true true) := b4 ▸ add_mem (hA.l _) (hA.l' _)
  have e : A.symb c = B.symb c + C.symb c := funext fun t => by
    have e1 := hc.move vB.2.2.1 vB.2.1 t (b3 ▸ hA.x' false :) (hB.x' false) (b3 ▸ hA.x' true :) (hB.x' true)
      (b2 ▸ hA.l false :) (hB.l false) (b2 ▸ hA.l true :) (hB.l true)
    have e2 := hc.move vB.1 vB.2.2.2.1 t mx (hB.x false) (hB.x true) (hB.x true) (hB.l' false) (hB.l' false) ml (hB.l' true)
    have e3 := hc.move vC.2.2.1 vC.2.1 t (c3 ▸ neg_mem mx :) (hC.x' false) (c3 ▸ neg_mem (hB.x true) :) (hC.x' true)
      (c2 ▸ hB.l' false :) (hC.l false) (c2 ▸ ml :) (hC.l true)
    have e4 := hc.move vC.1 vC.2.2.2.1 t (c1 ▸ hA.x false :) (hC.x false) (c1 ▸ hA.x true :) (hC.x true)
      (c4 ▸ hA.l' false :) (hC.l' false) (c4 ▸ hA.l' true :) (hC.l' true)
    simp only [Pi.add_apply, Frame.symb]
    linear_combination e2 - e1 + e4 - e3
  have da (t : T) (f g : T → k) : dif t (f + g) = dif t f + dif t g := funext fun _ => add_sub_add_comm _ _ _ _
  have dc (s t : T) (f : T → k) : dif s (dif t f) = dif t (dif s f) := funext fun y => by
    simp only [dif, add_right_comm y s t]; ring
  simp only [e, da, b2, b3, c1, c2, c3, c4, one_smul, neg_smul, neg_neg]
  simp only [dc]

end ArtinAllFields.SphereSpectrum.PerfectRings.FayIdentity
