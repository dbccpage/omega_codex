import Mathlib

noncomputable section

namespace PadicSections.G.FunctionalGraphSubring

variable {Ω L : Type} [Field Ω] [Field L]

def Fn (G : Subring (Ω × L)) : Prop := ∀ b : L, ((0 : Ω), b) ∈ G → b = 0

theorem fn_eq {G : Subring (Ω × L)} (hG : Fn G) {a : Ω} {b b' : L}
    (h : (a, b) ∈ G) (h' : (a, b') ∈ G) : b = b' := by
  have : ((a, b) - (a, b') : Ω × L) ∈ G := G.sub_mem h h'
  have h0 : ((0 : Ω), b - b') ∈ G := by simpa using this
  exact sub_eq_zero.mp (hG _ h0)

def dom (G : Subring (Ω × L)) : Subring Ω := G.map (RingHom.fst Ω L)

theorem mem_dom {G : Subring (Ω × L)} {a : Ω} : a ∈ dom G ↔ ∃ b : L, (a, b) ∈ G := by
  constructor
  · rintro ⟨⟨a', b⟩, h, rfl⟩; exact ⟨b, h⟩
  · rintro ⟨b, h⟩; exact ⟨(a, b), h, rfl⟩

def vf (G : Subring (Ω × L)) (a : dom G) : L := (mem_dom.mp a.2).choose

theorem mk_vf_mem_graph (G : Subring (Ω × L)) (a : dom G) : ((a : Ω), vf G a) ∈ G :=
  (mem_dom.mp a.2).choose_spec

theorem vf_eq_of_mem_graph {G : Subring (Ω × L)} (hG : Fn G) (a : dom G) {b : L} (h : ((a : Ω), b) ∈ G) :
    vf G a = b := fn_eq hG (mk_vf_mem_graph G a) h

def val {G : Subring (Ω × L)} (hG : Fn G) : dom G →+* L where
  toFun := vf G
  map_one' := vf_eq_of_mem_graph hG 1 G.one_mem
  map_mul' a b := vf_eq_of_mem_graph hG (a * b) (by
    have := G.mul_mem (mk_vf_mem_graph G a) (mk_vf_mem_graph G b); simpa using this)
  map_zero' := vf_eq_of_mem_graph hG 0 G.zero_mem
  map_add' a b := vf_eq_of_mem_graph hG (a + b) (by
    have := G.add_mem (mk_vf_mem_graph G a) (mk_vf_mem_graph G b); simpa using this)

theorem val_spec {G : Subring (Ω × L)} (hG : Fn G) (a : dom G) : ((a : Ω), val hG a) ∈ G :=
  mk_vf_mem_graph G a

theorem val_eq {G : Subring (Ω × L)} (hG : Fn G) (a : dom G) {b : L} (h : ((a : Ω), b) ∈ G) :
    val hG a = b := vf_eq_of_mem_graph hG a h

def graph (B : Subring Ω) (h : B →+* L) : Subring (Ω × L) := (B.subtype.prod h).range

theorem mem_graph {B : Subring Ω} {h : B →+* L} {p : Ω × L} :
    p ∈ graph B h ↔ ∃ a : B, (a : Ω) = p.1 ∧ h a = p.2 := by
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, rfl, rfl⟩
  · rintro ⟨a, h1, h2⟩; exact ⟨a, Prod.ext h1 h2⟩

theorem graph_fn (B : Subring Ω) (h : B →+* L) : Fn (graph B h) := by
  intro b hb
  obtain ⟨a, h1, h2⟩ := mem_graph.mp hb
  have : a = 0 := Subtype.ext h1
  subst this; simpa using h2.symm

end PadicSections.G.FunctionalGraphSubring
