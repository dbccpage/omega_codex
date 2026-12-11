/-!
# Defect transfer and the constant 3

Source: PO-000 E8. A distance taking values in `Nat` and obeying the triangle
inequality transfers the defect of a map `P`. If `P` is 2-Lipschitz, the
transfer constant is `1 + 2 = 3`. The 2-Lipschitz bound is the product-retraction
input of the paper. This module derives the constant from that bound. It does
not construct a seminormed group or a tensor product.

AuthorityEffect: None.

Terms: the distance, the map `P`, and the Lipschitz bound are supplied.
-/

namespace Aleph.LipschitzDefect

structure Dist (E : Type) where
  dist : E → E → Nat
  triangle : ∀ a b c, dist a c ≤ dist a b + dist b c
  symm : ∀ a b, dist a b = dist b a

def defect {E : Type} (D : Dist E) (P : E → E) (x : E) : Nat :=
  D.dist x (P x)

theorem defect_transfer {E : Type} (D : Dist E) (P : E → E) (ρ σ : E) (L : Nat)
    (hLip : D.dist (P ρ) (P σ) ≤ L * D.dist ρ σ) :
    defect D P σ ≤ defect D P ρ + (1 + L) * D.dist ρ σ := by
  have h1 : D.dist σ (P ρ) ≤ D.dist σ ρ + D.dist ρ (P ρ) := D.triangle σ ρ (P ρ)
  have h2 : D.dist σ (P σ) ≤ D.dist σ (P ρ) + D.dist (P ρ) (P σ) := D.triangle σ (P ρ) (P σ)
  have hstep : D.dist σ (P σ) ≤ D.dist σ ρ + D.dist ρ (P ρ) + D.dist (P ρ) (P σ) :=
    Nat.le_trans h2 (Nat.add_le_add_right h1 _)
  rw [D.symm σ ρ] at hstep
  have htail : D.dist ρ σ + D.dist ρ (P ρ) + D.dist (P ρ) (P σ) ≤
      D.dist ρ σ + D.dist ρ (P ρ) + L * D.dist ρ σ :=
    Nat.add_le_add_left hLip _
  have hmul : D.dist ρ σ + L * D.dist ρ σ = (1 + L) * D.dist ρ σ := by
    have hleft : D.dist ρ σ + L * D.dist ρ σ = 1 * D.dist ρ σ + L * D.dist ρ σ :=
      congrArg (fun z => z + L * D.dist ρ σ) (Nat.one_mul (D.dist ρ σ)).symm
    rw [hleft, ← Nat.add_mul]
  have horder : D.dist ρ σ + defect D P ρ + L * D.dist ρ σ =
      defect D P ρ + (1 + L) * D.dist ρ σ := by
    rw [← hmul, Nat.add_assoc, Nat.add_left_comm (D.dist ρ σ) (defect D P ρ)]
  exact Nat.le_trans (Nat.le_trans hstep htail) (Nat.le_of_eq horder)

/-- The product-retraction constant: a 2-Lipschitz map transfers with factor 3. -/
theorem transfer_K_three {E : Type} (D : Dist E) (P : E → E) (ρ σ : E)
    (hLip : D.dist (P ρ) (P σ) ≤ 2 * D.dist ρ σ) :
    defect D P σ ≤ defect D P ρ + 3 * D.dist ρ σ := by
  have h := defect_transfer D P ρ σ 2 hLip
  simpa [Nat.mul_comm] using h

#print axioms defect_transfer
#print axioms transfer_K_three

end Aleph.LipschitzDefect
