import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.IteratedDerivationPower

noncomputable section

open Classical

namespace PadicSections.G.IteratedDerivationKernel

open PadicSections.G.Mv PadicSections.G.DerivationOnSubset PadicSections.G.DerivationIterateRules

variable {k R ι : Type} [Field k] [Field R] [Algebra k R]

structure Hyp (F₁ : Subfield R) (Vs : Subring R) (δ : ι → R → R) (x : ι → k) (p : ℕ) : Prop where
  hD : ∀ i, DerOn F₁ (δ i)
  hxF : ∀ i, algebraMap k R (x i) ∈ F₁
  hkV : ∀ c : k, algebraMap k R c ∈ Vs
  hV : ∀ i, ∀ f ∈ F₁, f ∈ Vs → δ i f ∈ Vs
  hx : ∀ i j, δ i (algebraMap k R (x j)) = if i = j then 1 else 0
  hc : ∀ i j, ∀ f ∈ F₁, δ i (δ j f) = δ j (δ i f)
  hn : ∀ i, ∀ f ∈ F₁, (δ i)^[p] f = 0

def Gk (F₁ : Subfield R) (Vs : Subring R) (δ : ι → R → R) (T : Set ι) : Set R :=
  {g | g ∈ F₁ ∧ g ∈ Vs ∧ ∀ t ∈ T, δ t g = 0}

variable {F₁ : Subfield R} {Vs : Subring R} {δ : ι → R → R} {x : ι → k} {p : ℕ}

theorem comm_iter (H : Hyp F₁ Vs δ x p) (t i : ι) (n : ℕ) :
    ∀ f ∈ F₁, δ t ((δ i)^[n] f) = (δ i)^[n] (δ t f) := by
  induction n with
  | zero => intro f _; rfl
  | succ n ih =>
    intro f hf
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      H.hc t i _ (d_iter_mem (H.hD i) n hf), ih f hf]

theorem iter_V (H : Hyp F₁ Vs δ x p) (i : ι) (n : ℕ) :
    ∀ f ∈ F₁, f ∈ Vs → (δ i)^[n] f ∈ Vs := by
  induction n with
  | zero => intro f _ h; exact h
  | succ n ih =>
    intro f hf hv
    rw [Function.iterate_succ_apply']
    exact H.hV i _ (d_iter_mem (H.hD i) n hf) (ih f hf hv)

theorem iter_G (H : Hyp F₁ Vs δ x p) (i : ι) (n : ℕ) {T : Set ι} {g : R}
    (hg : g ∈ Gk F₁ Vs δ T) : (δ i)^[n] g ∈ Gk F₁ Vs δ T := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨d_iter_mem (H.hD i) n h1, iter_V H i n g h1 h2, fun t ht => ?_⟩
  rw [comm_iter H t i n g h1, h3 t ht, d_iter_zero (H.hD i)]

theorem iter_sub (H : Hyp F₁ Vs δ x p) (i : ι) (n : ℕ) :
    ∀ a ∈ F₁, ∀ b ∈ F₁, (δ i)^[n] (a - b) = (δ i)^[n] a - (δ i)^[n] b := by
  induction n with
  | zero => intro a _ b _; rfl
  | succ n ih =>
    intro a ha b hb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih a ha b hb, d_sub (H.hD i) (d_iter_mem (H.hD i) n ha) (d_iter_mem (H.hD i) n hb)]

theorem derivation_iterate_const_mul (H : Hyp F₁ Vs δ x p) (i : ι) (n : ℕ) {c : R} (hc : c ∈ F₁) (hc0 : δ i c = 0) :
    ∀ a ∈ F₁, (δ i)^[n] (c * a) = c * (δ i)^[n] a := by
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a ha
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih a ha,
      derOn_const_mul (H.hD i) hc hc0 (d_iter_mem (H.hD i) n ha)]

theorem d_pow_zero {S : Subfield R} {d : R → R} (h : DerOn S d) {a : R} (ha : a ∈ S) (h0 : d a = 0)
    (n : ℕ) : d (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, derOn_one h]
  | succ n ih => rw [pow_succ, (h _ (S.pow_mem ha n) a ha).2.2, ih, h0]; ring

end PadicSections.G.IteratedDerivationKernel
