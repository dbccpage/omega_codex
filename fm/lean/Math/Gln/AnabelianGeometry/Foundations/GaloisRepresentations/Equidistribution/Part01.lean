import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
def BigG : Prop := ∀ (E G : Type) [Field E] [Group G] (N : Subgroup G) [N.Normal] (g : G) (n : ℕ) (d c : Fin n → ℕ) (H : Fin n → Subgroup G)
  (ρ : (i : Fin n) → G → Matrix (Fin (d i)) (Fin (d i)) E) (F : MvPolynomial ((i : Fin n) × Fin (d i) × Fin (d i)) E),
  (∀ i, 1 ≤ c i ∧ N ≤ H i ∧ g ^ c i ∈ H i ∧ ∀ x ∈ H i, ∀ y ∈ H i, ρ i (x * y) = ρ i x * ρ i y) →
  (∀ P : MvPolynomial ((i : Fin n) × Fin (c i) × Fin (d i) × Fin (d i)) E,
    (∀ h ∈ N, MvPolynomial.eval (fun x => ρ x.1 (g ^ (x.2.1 : ℕ) * h * (g ^ (x.2.1 : ℕ))⁻¹) x.2.2.1 x.2.2.2) P = 0) →
    ∀ s : (i : Fin n) → Fin (c i) → Matrix (Fin (d i)) (Fin (d i)) E, (∀ i b, (s i b).det = 1) → MvPolynomial.eval (fun x => s x.1 x.2.1 x.2.2.1 x.2.2.2) P = 0) →
  (∃ s : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) E, (∀ i, (s i).det = 1) ∧ MvPolynomial.eval (fun x => (s x.1 * ρ x.1 (g ^ c x.1)) x.2.1 x.2.2) F ≠ 0) →
  ∃ h ∈ N, MvPolynomial.eval (fun x => ρ x.1 ((h * g) ^ c x.1) x.2.1 x.2.2) F ≠ 0
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
