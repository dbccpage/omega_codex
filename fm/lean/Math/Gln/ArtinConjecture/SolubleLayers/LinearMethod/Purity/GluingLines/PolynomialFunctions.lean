import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.Defs
namespace ArtinSoluble.L.Purity₂.GluingLines
open Polynomial Filter
variable {k ι κ V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] {u v : V → k}

namespace IsPolynomialOnLines
theorem const (c : k) : IsPolynomialOnLines fun _ : V => c := fun _ _ => ⟨C c, by simp⟩
theorem lin (l : V →ₗ[k] k) : IsPolynomialOnLines fun x => l x := fun a b => ⟨C (l a) + C (l b) * X, fun t => by simp; ring⟩
theorem add (h : IsPolynomialOnLines u) (g : IsPolynomialOnLines v) : IsPolynomialOnLines fun x => u x + v x := fun a b =>
  let ⟨P, p⟩ := h a b; let ⟨Q, q⟩ := g a b; ⟨P + Q, by simp [p, q]⟩
theorem sub (h : IsPolynomialOnLines u) (g : IsPolynomialOnLines v) : IsPolynomialOnLines fun x => u x - v x := fun a b =>
  let ⟨P, p⟩ := h a b; let ⟨Q, q⟩ := g a b; ⟨P - Q, by simp [p, q]⟩
theorem mul (h : IsPolynomialOnLines u) (g : IsPolynomialOnLines v) : IsPolynomialOnLines fun x => u x * v x := fun a b =>
  let ⟨P, p⟩ := h a b; let ⟨Q, q⟩ := g a b; ⟨P * Q, by simp [p, q]⟩
theorem sum (s : Finset ι) {u : ι → V → k} (h : ∀ i, IsPolynomialOnLines (u i)) : IsPolynomialOnLines fun x => ∑ i ∈ s, u i x := fun a b => by
  choose P p using fun i => h i a b
  exact ⟨∑ i ∈ s, P i, by simp [p, eval_finsetSum]⟩
theorem apply (i : ι) : IsPolynomialOnLines fun x : ι → k => x i := lin (LinearMap.proj i : (ι → k) →ₗ[k] k)
theorem comp (h : IsPolynomialOnLines u) (l : V' →ₗ[k] V) : IsPolynomialOnLines fun x => u (l x) := fun a b => by simpa using h (l a) (l b)
theorem shift (h : IsPolynomialOnLines u) (y : V) : IsPolynomialOnLines fun x => u (x + y) := fun a b => by simpa [add_right_comm] using h (a + y) b

theorem cofinite (h : IsPolynomialOnLines u) {a} (ne : u a ≠ 0) (b) : ∀ᶠ t : k in cofinite, u (a + t • b) ≠ 0 := by
  obtain ⟨P, p⟩ := h a b
  have : P ≠ 0 := fun e => ne (by simpa [e] using p 0)
  simpa [p] using finite_setOf_isRoot this

variable [Infinite k]

theorem between (h : IsPolynomialOnLines u) (g : IsPolynomialOnLines v) {a b} (ha : u a ≠ 0) (hb : v (a + b) ≠ 0) : ∃ t : k, u (a + t • b) ≠ 0 ∧ v (a + t • b) ≠ 0 := by
  obtain ⟨t, x, y⟩ := ((h.cofinite ha b).and ((sub_left_injective (b := (1 : k))).tendsto_cofinite.eventually (g.cofinite hb b))).exists
  exact ⟨t, x, by convert y using 2; module⟩
end IsPolynomialOnLines

section
variable [Infinite k]

variable (k V) in
def zariskiGeneralPointFilter : Filter V where
  sets := {s | ∃ u : V → k, IsPolynomialOnLines u ∧ (∃ x, u x ≠ 0) ∧ ∀ x, u x ≠ 0 → x ∈ s}
  univ_sets := ⟨_, .const 1, ⟨0, one_ne_zero⟩, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨u, a, b, c⟩ h => ⟨u, a, b, fun x e => h (c x e)⟩
  inter_sets := fun ⟨u, a, ⟨x, b⟩, c⟩ ⟨v, a', ⟨y, b'⟩, c'⟩ =>
    let ⟨_, s, t⟩ := a.between a' b (b := y - x) (by simpa)
    ⟨_, a.mul a', ⟨_, mul_ne_zero s t⟩, fun x e => ⟨c x (left_ne_zero_of_mul e), c' x (right_ne_zero_of_mul e)⟩⟩

instance : (zariskiGeneralPointFilter k V).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, _, ⟨x, b⟩, c⟩ => ⟨x, c x b⟩

theorem IsPolynomialOnLines.ev (h : IsPolynomialOnLines u) {x} (ne : u x ≠ 0) : ∀ᶠ y in zariskiGeneralPointFilter k V, u y ≠ 0 := ⟨u, h, ⟨x, ne⟩, fun _ => id⟩

theorem IsPolynomialOnLines.ev_ne (h : IsPolynomialOnLines u) (g : IsPolynomialOnLines v) {x} (ne : u x ≠ v x) : ∀ᶠ y in zariskiGeneralPointFilter k V, u y ≠ v y :=
  ((h.sub g).ev (sub_ne_zero.2 ne)).mono fun _ => sub_ne_zero.1

theorem IsPolynomialOnLines.eq (h : IsPolynomialOnLines u) (g : IsPolynomialOnLines v) (e : ∀ᶠ y in zariskiGeneralPointFilter k V, u y = v y) (x) : u x = v x := by
  by_contra ne
  obtain ⟨y, a, b⟩ := (e.and (h.ev_ne g ne)).exists
  exact b a
end

namespace IsMultiAffine₂
variable [DecidableEq ι] {D E : (ι → k) → k}

theorem add (h : IsMultiAffine₂ D) (g : IsMultiAffine₂ E) : IsMultiAffine₂ fun t => D t + E t := fun t q u => by linear_combination h t q u + g t q u
theorem sub (h : IsMultiAffine₂ D) (g : IsMultiAffine₂ E) : IsMultiAffine₂ fun t => D t - E t := fun t q u => by linear_combination h t q u - g t q u
theorem const_mul (h : IsMultiAffine₂ D) (c : k) : IsMultiAffine₂ fun t => c * D t := fun t q u => by linear_combination c * h t q u
theorem shift (h : IsMultiAffine₂ D) (y) : IsMultiAffine₂ fun t => D (y + t) := fun t q u => by simpa [add_assoc] using h (y + t) q u
theorem perm (h : IsMultiAffine₂ D) (τ : Equiv.Perm ι) : IsMultiAffine₂ fun t => D (t ∘ τ) := fun t q u => by
  simpa [Pi.add_comp, Pi.single_comp_equiv] using h (t ∘ τ) (τ.symm q) u

theorem lp [Fintype ι] (h : IsMultiAffine₂ D) : IsPolynomialOnLines D := by
  have : ∀ (s : Finset ι) y, IsPolynomialOnLines fun t : ι → k => D (y + ∑ i ∈ s, Pi.single i (t i)) := fun s => by
    induction s using Finset.induction with
    | empty => exact fun y => by simpa using IsPolynomialOnLines.const _
    | insert q s n ih =>
      intro y
      convert (ih y).add ((IsPolynomialOnLines.apply q).mul ((ih (y + Pi.single q 1)).sub (ih y))) using 2 with t
      rw [Finset.sum_insert n, add_right_comm y (Pi.single q 1), ← h]; congr 1; abel
  simpa [Finset.univ_sum_single] using this .univ 0
end IsMultiAffine₂

open Matrix in
theorem det_sum {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [Fintype κ] [DecidableEq κ] (φ : κ → m → k) (e : κ → n → k)
    (G : Matrix n m k) : (1 + (∑ i, vecMulVec (φ i) (e i)) * G).det = (1 + of fun i j => e i ⬝ᵥ G *ᵥ φ j).det := by
  have : ∑ i, vecMulVec (φ i) (e i) = (of φ)ᵀ * of e := by ext; simp [Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]
  rw [this, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_assoc]; rfl

end ArtinSoluble.L.Purity₂.GluingLines
