import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PairingBasic

namespace PadicSections
namespace G

section
variable {X k : Type} [AddCommGroup X] [Field k]

def nsmulTorsionSubgroup (X : Type) [AddCommGroup X] (N : ℕ) : AddSubgroup X where
  carrier := {x | N • x = 0}
  zero_mem' := smul_zero _
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_neg, ha, neg_zero]

def subIdOnTorsion (P : X →+ X) (N : ℕ) : nsmulTorsionSubgroup X N →+ nsmulTorsionSubgroup X N :=
  ((P - AddMonoidHom.id X).comp (nsmulTorsionSubgroup X N).subtype).codRestrict _ fun y => by
    have hy : N • (y : X) = 0 := y.2
    show N • (P y - y) = 0
    rw [smul_sub, ← map_nsmul, hy, map_zero, sub_zero]

theorem pairing_eigenvector_sub_eq_one {P : X →+ X} {N q : ℕ} {e : X → X → k} (hN : 1 ≤ N)
    (hc : Nat.Coprime q N)
    (h1 : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (h2 : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    (h3 : ∀ x y : X, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹)
    (h4 : ∀ x y : X, N • x = 0 → N • y = 0 → e (P x) (P y) = e x y ^ q)
    {x y : X} (hx : N • x = 0) (hy : N • y = 0) (hPx : P x = q • x) :
    e x (P y - y) = 1 := by
  have hPy : N • P y = 0 := by rw [← map_nsmul, hy, map_zero]
  have hny : N • (-y) = 0 := by rw [smul_neg, hy, neg_zero]
  have ha : e x (P y) = e x y := by
    have h := h4 x y hx hy
    rw [hPx, pairing_nsmul_left₂ hN h1 h2 hx hPy] at h
    exact rootOfUnity_eq_of_pow_coprime_eq hN hc (h1 _ _ hx hPy) (h1 _ _ hx hy) h
  have hsub : N • (P y - y) = 0 := by rw [smul_sub, hPy, hy, sub_zero]
  rw [h3 _ _ hsub hx, sub_eq_add_neg, h2 _ _ _ hPy hny hx, pairing_neg_left hN h1 h2 hy hx,
    h3 _ _ hx hPy, ha, h3 _ _ hx hy, inv_inv, inv_mul_cancel₀ (pairing_ne_zero₂ hN h1 hx hy), inv_one]

end

end G
end PadicSections
