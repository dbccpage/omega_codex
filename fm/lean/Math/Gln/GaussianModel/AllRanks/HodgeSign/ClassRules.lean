import Gln.GaussianModel.AllRanks.HodgeSign.RegularDivisors
import Gln.GaussianModel.AllRanks.Limit.TameClasses

namespace Grand.HodgeSignConclusion

open Limit

section

variable {P ι : Type} [Divisors P] {R : ι → ℝ} {u v : ι → P → ℝ} {σ : ℝ → ℝ → ℝ} {𝓢 : Space P R}

variable (P R) in
def mild : Space P R := ⟨BoundedTame R, .zero, .add, .mul⟩

variable (R) in
abbrev Mild (u : ι → P → ℝ) : Prop := (mild P R).Mem u

theorem tame_of_dominates {H u : P → ℝ} (h : Dominates H u) : Tame u := h.tame

theorem mild_const {u : P → ℝ} (h : Tame u) : Mild R fun _ => u := h.bounded

namespace Space.Mem

theorem op (hu : Mild R u) (hv : Mild R v) (h : IsOp σ) : Mild R fun i p => σ (u i p) (v i p) :=
  BoundedTame.operation (u := fun a i => ![u i, v i] a) (fun i => h.isOperation (u i) (v i)) (.const 2) (Fin.forall_fin_two.2 ⟨hu, hv⟩)

theorem sized (hu : Mild R u) : Sized R u := thin_majorant_iff.2 (BoundedTame.size hu)

theorem tame (hu : Mild R u) (i) : Tame (u i) := BoundedTame.tame hu i

protected theorem mild : Reg 𝓢 u → Mild R u := fun ⟨a, _, b, c⟩ => BoundedTame.of_dominates c (thin_majorant_iff.1 b.2) (thin_majorant_iff.1 a)

theorem fibre {A : ι → Type} [∀ i, Fintype (A i)] {u : (Σ i, A i) → P → ℝ} (h : Mild (fun a : Σ i, A i => R a.1) u)
    (hA : Bounded R fun i => (Fintype.card (A i) : ℝ)) : Mild R fun i p => ∑ a, u ⟨i, a⟩ p := BoundedTame.sum_many hA h

end Space.Mem

end

variable {n : ℕ} {P ι : Type} [Classes n P] {R : ι → ℝ} {u v : P → ℝ} {X : ι → Class P} {c : ι → ℂ}

theorem cl_eq (hu : Tame u) : cls u = Classes.of u := hu.cls_eq

theorem cl_add (hu : Tame u) (hv : Tame v) : (cls fun p => u p + v p) = cls u + cls v := cls_add hu hv

theorem cl_sub (hu : Tame u) (hv : Tame v) : (cls fun p => u p - v p) = cls u - cls v := cls_sub hu hv

theorem cl_smul (_ : Tame u) (c : ℝ) : (cls fun p => c * u p) = (c : ℂ) • cls u := cls_real_mul c u

theorem cl_sum {A : Type} {s : Finset A} {u : A → P → ℝ} (hu : ∀ a, Tame (u a)) : (cls fun p => ∑ a ∈ s, u a p) = ∑ a ∈ s, cls (u a) := cls_sum fun a _ => hu a

theorem star_cl (u : P → ℝ) : star (cls u) = cls u := star_cls u

theorem bounded_smul (hc : Bounded R c) (h : Bounded R X) : Bounded R fun i => c i • X i := hc.smul h

theorem negligible_smul (hc : Bounded R c) (h : Negligible R X) : Negligible R fun i => c i • X i := hc.smul_negligible h

theorem bounded_num (h : Bounded R X) : Bounded R fun i => num (X i) := h.num

theorem negligible_num (h : Negligible R X) : Negligible R fun i => num (X i) := h.num

theorem Space.Mem.bounded {u : ι → P → ℝ} (h : Mild R u) : Bounded R fun i => cls (u i) := BoundedTame.cls h

theorem negligible_prod {k : ℕ} (u : Fin k → ι → P → ℝ) (S : Fin k → ι → Set P) (h : ∀ j, Mild R (u j) ∧ Thin R (S j) 0 (u j))
    (c : ∀ i p, ∃ j, p ∈ S j i) : Negligible R fun i => ∏ j, cls (u j i) := negligible_prod_cls (fun j => (h j).1) (fun j => thin_zero_iff.1 (h j).2) c

end Grand.HodgeSignConclusion
