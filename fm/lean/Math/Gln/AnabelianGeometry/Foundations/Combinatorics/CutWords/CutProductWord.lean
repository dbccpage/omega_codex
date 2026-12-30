import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.LatticeEndomorphismFamilies

noncomputable section

namespace PadicSections
namespace G
namespace CutProductWord

open WordOperatorStatements

theorem foldl_mul {M : Type} [Monoid M] {n : ℕ} (f : Fin n → M) :
    ∀ (l : List (Fin n)) (P ep : M), l.foldl (fun P i => f i * P) (P * ep) =
      l.foldl (fun P i => f i * P) P * ep := by
  intro l
  induction l with
  | nil => intro P ep; rfl
  | cons i l ih =>
    intro P ep
    simp only [List.foldl_cons]
    rw [← mul_assoc, ih]

theorem cutProd_eq_cutProd_one_mul {M : Type} [Monoid M] (n : ℕ) (Q : Fin (n + 1) → M) (k : Fin n → M)
    (σ : Fin n ≃ Fin n) (ep : M) : cutProd n Q k σ ep = cutProd n Q k σ 1 * ep := by
  unfold cutProd
  rw [mul_one]
  exact foldl_mul (fun i : Fin n => Q i.succ * k (σ i)) _ _ _

theorem cutProd_word {α M : Type} [Monoid M] (R : List α → M)
    (hR : ∀ a b, R (a ++ b) = R b * R a) (n : ℕ) (Q : Fin (n + 1) → M) (k : Fin n → M)
    (σ : Fin n ≃ Fin n) (rw : Fin (n + 1) → List α) (uk : Fin n → List α)
    (hQ : ∀ i, Q i = R (rw i)) (hk : ∀ j, k j = R (uk j)) :
    cutProd n Q k σ 1 = R (rw 0 ++ (List.ofFn fun i => uk (σ i) ++ rw i.succ).flatten) := by
  have key : ∀ (l : List (Fin n)) (a : List α),
      l.foldl (fun P i => Q i.succ * k (σ i) * P) (R a) =
        R (a ++ (l.map fun i => uk (σ i) ++ rw i.succ).flatten) := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons i l ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
      rw [hQ, hk, ← hR, ← hR, ih]
      congr 1
      simp [List.append_assoc]
  unfold cutProd
  rw [mul_one, hQ 0, key, List.ofFn_eq_map]

end CutProductWord
end G
end PadicSections
