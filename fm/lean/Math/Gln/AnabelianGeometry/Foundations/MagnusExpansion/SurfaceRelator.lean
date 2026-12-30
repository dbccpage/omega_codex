import Gln.AnabelianGeometry.Foundations.MagnusExpansion.LetterOperator

namespace PadicSections
namespace MagnusFiltration
namespace NilpotentLetterRelator

open Classical WordCoefficientFiltration FirstLetterOperator

theorem truncatedInvOneAdd_inv {A : Type} [Ring A] (n : ℕ) {x : A} (hx : x ^ n = 0) :
    (1 + x) * truncatedInvOneAdd n x = 1 ∧ truncatedInvOneAdd n x * (1 + x) = 1 := by
  have h0 : (-x) ^ n = 0 := by rw [neg_pow, hx, mul_zero]
  constructor
  · have := mul_neg_geom_sum (-x) n
    rw [sub_neg_eq_add, h0, sub_zero] at this
    exact this
  · have := geom_sum_mul_neg (-x) n
    rw [sub_neg_eq_add, h0, sub_zero] at this
    exact this

def uu {A : Type} [Ring A] (n : ℕ) (x : A) (hx : x ^ n = 0) : Aˣ :=
  ⟨1 + x, truncatedInvOneAdd n x, (truncatedInvOneAdd_inv n hx).1, (truncatedInvOneAdd_inv n hx).2⟩

theorem val_list_prod {A : Type} [Ring A] (l : List Aˣ) :
    ((l.prod : Aˣ) : A) = (l.map (fun u : Aˣ => (u : A))).prod := by
  induction l with
  | nil => simp
  | cons u l ih => simp [ih]

theorem truncatedInvOneAdd_map {A : Type} [Ring A] {X : Type} (χ : FreeAlgebra ℤ X →+* A) (n : ℕ)
    (a : FreeAlgebra ℤ X) : χ (truncatedInvOneAdd n a) = truncatedInvOneAdd n (χ a) := by
  simp [truncatedInvOneAdd, map_sum, map_pow, map_neg]

theorem comm_val {A : Type} [Ring A] (n : ℕ) {x y : A} (hx : x ^ n = 0) (hy : y ^ n = 0) :
    ((uu n x hx * uu n y hy * (uu n x hx)⁻¹ * (uu n y hy)⁻¹ : Aˣ) : A) =
      (1 + x) * (1 + y) * truncatedInvOneAdd n x * truncatedInvOneAdd n y := rfl

theorem comm_val' {A : Type} [Ring A] (n : ℕ) {x y : A} (hx : x ^ n = 0) (hy : y ^ n = 0) :
    ((uu n x hx * uu n y hy * (uu n x hx)⁻¹ * (uu n y hy)⁻¹ : Aˣ) : A) =
      1 + (x * y - y * x) * (truncatedInvOneAdd n x * truncatedInvOneAdd n y) := by
  rw [comm_val]
  have e1 := (truncatedInvOneAdd_inv n hx).1
  have e2 := (truncatedInvOneAdd_inv n hy).1
  calc (1 + x) * (1 + y) * truncatedInvOneAdd n x * truncatedInvOneAdd n y
      = (1 + y) * ((1 + x) * truncatedInvOneAdd n x) * truncatedInvOneAdd n y + (x * y - y * x) * (truncatedInvOneAdd n x * truncatedInvOneAdd n y) := by
        noncomm_ring
    _ = 1 + (x * y - y * x) * (truncatedInvOneAdd n x * truncatedInvOneAdd n y) := by rw [e1, mul_one, e2]

theorem ring_lemma {A : Type} [Ring A] (g n : ℕ) (χ : FreeAlgebra ℤ (SL (g + 1)) →+* A)
    (hnil : ∀ a, χ (FreeAlgebra.ι ℤ a) ^ n = 0) :
    χ (truncatedSurfaceRelator (g + 1) n) = 1 ↔
      (1 + χ (FreeAlgebra.ι ℤ (ay g))) * (1 + χ (FreeAlgebra.ι ℤ (ax g))) =
        χ (TailCommutatorProduct g n) * ((1 + χ (FreeAlgebra.ι ℤ (ax g))) * (1 + χ (FreeAlgebra.ι ℤ (ay g)))) := by
  let U : SL (g + 1) → Aˣ := fun a => uu n (χ (FreeAlgebra.ι ℤ a)) (hnil a)
  let cu : Fin (g + 1) → Aˣ := fun i => U (i, true) * U (i, false) * (U (i, true))⁻¹ * (U (i, false))⁻¹
  have hf : ∀ i : Fin (g + 1), χ ((1 + FreeAlgebra.ι ℤ (i, true)) * (1 + FreeAlgebra.ι ℤ (i, false)) *
      truncatedInvOneAdd n (FreeAlgebra.ι ℤ (i, true)) * truncatedInvOneAdd n (FreeAlgebra.ι ℤ (i, false))) = (cu i : A) := by
    intro i
    simp only [map_mul, map_add, map_one, truncatedInvOneAdd_map]
    rfl
  have hK : ∀ i : Fin (g + 1), χ (1 + K g n i) = (cu i : A) := by
    intro i
    simp only [K, map_add, map_one, map_mul, map_sub, truncatedInvOneAdd_map]
    exact (comm_val' n (hnil _) (hnil _)).symm
  obtain ⟨W, hWd⟩ : ∃ W : Aˣ, W = (List.ofFn fun i : Fin g => cu i.succ).prod := ⟨_, rfl⟩
  have hWv : (W : A) = (List.ofFn fun i : Fin g => (cu i.succ : A)).prod := by
    rw [hWd, val_list_prod, List.map_ofFn]; rfl
  have hW : χ (TailCommutatorProduct g n) = (W : A) := by
    rw [TailCommutatorProduct, map_list_prod, List.map_ofFn, hWv]
    congr 1
    exact List.ofFn_inj.mpr (funext fun i => hK i.succ)
  have hS : χ (truncatedSurfaceRelator (g + 1) n) = (cu 0 : A) * (W : A) := by
    rw [truncatedSurfaceRelator, List.ofFn_succ, List.prod_cons, map_mul, hf, map_list_prod, List.map_ofFn, hWv]
    congr 2
    exact List.ofFn_inj.mpr (funext fun i => hf i.succ)
  have hyx : (1 + χ (FreeAlgebra.ι ℤ (ay g))) * (1 + χ (FreeAlgebra.ι ℤ (ax g))) =
      ((U (ay g) * U (ax g) : Aˣ) : A) := rfl
  have hxy : (1 + χ (FreeAlgebra.ι ℤ (ax g))) * (1 + χ (FreeAlgebra.ι ℤ (ay g))) =
      ((U (ax g) * U (ay g) : Aˣ) : A) := rfl
  rw [hS, hyx, hxy, hW, ← Units.val_mul, ← Units.val_mul, Units.val_eq_one, Units.val_inj]
  change U (ax g) * U (ay g) * (U (ax g))⁻¹ * (U (ay g))⁻¹ * W = 1 ↔
    U (ay g) * U (ax g) = W * (U (ax g) * U (ay g))
  constructor
  · intro h
    rw [eq_inv_of_mul_eq_one_right h]; group
  · intro h
    have hW' : W = U (ay g) * U (ax g) * (U (ax g) * U (ay g))⁻¹ := by rw [h]; group
    rw [hW']; group

end NilpotentLetterRelator
end MagnusFiltration
end PadicSections
