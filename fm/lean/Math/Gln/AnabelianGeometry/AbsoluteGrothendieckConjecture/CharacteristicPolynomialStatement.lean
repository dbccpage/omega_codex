import Mathlib

open Polynomial

namespace AbsoluteGrothendieck

def ultrametricUnitBallSubring (F : Type*) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa using ha

def unitBallNormLeIdeal (F : Type*) [NormedField F] [IsUltrametricDist F] (ε : NNReal) :
    Ideal (ultrametricUnitBallSubring F) where
  carrier := {x | ‖(x : F)‖ ≤ ε}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max (a : F) b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    have hc : ‖(c : F)‖ ≤ 1 := c.2
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hx

def charpolyStableLatticeIndependent : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (ε : NNReal) (δ : F →+ F) (C : Subfield F) (m : ℕ) (U : (Fin m → F) →+ (Fin m → F)),
    (∀ f g : F, δ (f * g) = δ f * g + f * δ g) →
    (∀ f : F, ‖δ f‖ ≤ ε * ‖f‖) →
    (∀ c ∈ C, δ c = 0) →
    (∀ f : F, f ≠ 0 → ∃ c ∈ C, ‖c‖ = ‖f‖) →
    (∀ (f : F) (v : Fin m → F), U (f • v) = δ f • v + f • U v) →
    ∀ (b₁ b₂ : Module.Basis (Fin m) F (Fin m → F))
      (A₁ A₂ : Matrix (Fin m) (Fin m) (ultrametricUnitBallSubring F)),
    (∀ j, U (b₁ j) = ∑ i, (A₁ i j : F) • b₁ i) →
    (∀ j, U (b₂ j) = ∑ i, (A₂ i j : F) • b₂ i) →
    A₁.charpoly.map (Ideal.Quotient.mk (unitBallNormLeIdeal F ε)) =
      A₂.charpoly.map (Ideal.Quotient.mk (unitBallNormLeIdeal F ε))

def twoLatticesSatisfiable : Prop :=
  ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F) (_ : CompleteSpace F)
    (ε : NNReal) (δ : F →+ F) (C : Subfield F) (U : (Fin 1 → F) →+ (Fin 1 → F))
    (b₁ b₂ : Module.Basis (Fin 1) F (Fin 1 → F)) (A₁ A₂ : Matrix (Fin 1) (Fin 1) (ultrametricUnitBallSubring F)),
    ε < 1 ∧
    (∀ f g : F, δ (f * g) = δ f * g + f * δ g) ∧
    (∀ f : F, ‖δ f‖ ≤ ε * ‖f‖) ∧
    (∀ c ∈ C, δ c = 0) ∧
    (∀ f : F, f ≠ 0 → ∃ c ∈ C, ‖c‖ = ‖f‖) ∧
    (∀ (f : F) (v : Fin 1 → F), U (f • v) = δ f • v + f • U v) ∧
    (∀ j, U (b₁ j) = ∑ i, (A₁ i j : F) • b₁ i) ∧
    (∀ j, U (b₂ j) = ∑ i, (A₂ i j : F) • b₂ i) ∧
    ∃ i j, 1 < ‖b₁.repr (b₂ j) i‖

end AbsoluteGrothendieck
