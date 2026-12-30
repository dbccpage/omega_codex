import Mathlib

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open Polynomial

def poly (s : Multiset ℂ) : ℂ[X] := (s.map fun a => X - C a).prod

def times (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (a * ·)

theorem aeval_times {A : Type} [CommRing A] [Algebra ℂ A] {x y : A} {s t} (a : aeval x (poly s) = 0) (b : aeval y (poly t) = 0) : aeval (x * y) (poly (times s t)) = 0 := by
  simp only [poly, times, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, aeval_X, aeval_C, Multiset.map_bind, Multiset.prod_bind, map_mul] at a b ⊢
  refine zero_dvd_iff.1 (a ▸ Multiset.prod_dvd_prod_of_dvd _ _ fun c _ => ?_)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have e := (Ideal.Quotient.eq (I := .span {x - algebraMap ℂ A c})).2 (Ideal.mem_span_singleton_self _)
  replace b := congrArg (Ideal.Quotient.mk (.span {x - algebraMap ℂ A c})) b
  simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, map_mul, map_zero] at b ⊢
  simp only [e, ← mul_sub, Multiset.prod_map_mul, b, mul_zero]

def pairing (u : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ := lsum fun j => .mulRight ℂ (u j)

theorem pairing_apply (u h) : pairing u h = ∑ j ∈ h.support, h.coeff j * u j := rfl

@[simp] theorem pairing_monomial (u j c) : pairing u (monomial j c) = c * u j := by simp [pairing]

theorem pairing_dvd {u : ℕ → ℂ} {h H : ℂ[X]} (z : ∀ a, pairing (fun j => u (a + j)) h = 0) (l : h ∣ H) : pairing u H = 0 := by
  obtain ⟨q, rfl⟩ := l
  induction q using Polynomial.induction_on' with
  | add _ _ a b => simp [mul_add, a, b]
  | monomial a c =>
    refine .trans ?_ (mul_eq_zero_of_right c (z a))
    clear z
    induction h using Polynomial.induction_on' with
    | add _ _ a b => simp only [add_mul, mul_add, map_add, a, b]
    | monomial j e => simp [monomial_mul_monomial, add_comm]; ring

theorem pairing_times {u : ℕ → ℕ → ℂ} {s t} (x : ∀ a b, pairing (fun j => u (a + j) b) (poly s) = 0) (y : ∀ a b, pairing (fun j => u a (b + j)) (poly t) = 0) :
    pairing (fun j => u j j) (poly (times s t)) = 0 := by
  let A := AddMonoidAlgebra ℂ (ℕ × ℕ)
  obtain ⟨Λ, e⟩ : ∃ Λ : A →ₗ[ℂ] ℂ, ∀ i c, Λ (.single i c) = c * u i.1 i.2 := ⟨(AddMonoidAlgebra.basis _ ℂ).constr ℂ fun i => u i.1 i.2, fun i c => by
    rw [show (.single i c : A) = c • AddMonoidAlgebra.basis _ ℂ i by simp, map_smul, Module.Basis.constr_basis]; rfl⟩
  let I : Ideal A := ⟨⟨⟨{p | ∀ q, Λ (q * p) = 0}, fun a b q => by simp [mul_add, a q, b q]⟩, by simp⟩, fun c _ a q => by simpa [mul_assoc] using a (q * c)⟩
  have key (i g : ℕ × ℕ) c (h : ℂ[X]) : Λ (.single i c * aeval (.single g 1 : A) h) = c * pairing (fun j => u (i.1 + j * g.1) (i.2 + j * g.2)) h := by
    induction h using Polynomial.induction_on' with
    | add _ _ a b => simp only [mul_add, map_add, a, b]
    | monomial j b =>
      rw [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, map_smul, e]; simp; ring
  have mem (g : ℕ × ℕ) {h : ℂ[X]} (z : ∀ a b, pairing (fun j => u (a + j * g.1) (b + j * g.2)) h = 0) : aeval (Ideal.Quotient.mkₐ ℂ I (.single g 1)) h = 0 := by
    rw [aeval_algHom_apply]
    refine Ideal.Quotient.eq_zero_iff_mem.2 fun q => ?_
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp [add_mul, a, b]
    | single i c => rw [key, z, mul_zero]
  have := aeval_times (mem (1, 0) (by simpa using x)) (mem (0, 1) (by simpa using y))
  rw [← map_mul, aeval_algHom_apply, AddMonoidAlgebra.single_mul_single, one_mul] at this
  simpa using (key ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.1 this (.single 0 1))

end FormsAsCovers.Summit.Fibres
