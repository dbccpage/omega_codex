import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLTower.GoodLevel

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

section
variable (l : ℕ) [Fact l.Prime] {F H : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (q : F →* H) (δ : F)
def ResidueSumZero : Prop := ∀ (V : Subgroup H) (B : Finset F) (n : ℕ) (ρ : F → ZMod (l ^ n)), IsOpen (V : Set H) → Tr ⊤ (V.comap q) B →
  ((∃ χ : F → ZMod (l ^ n), IsContinuousCharacterOn₂ (V.comap q) χ ∧ ∀ c ∈ B, χ (c⁻¹ * δ * c) = ρ c) ↔ ∑ c ∈ B, ρ c = 0)
def IsPuncturedTower (ψ : H ≃ₜ* H) (Q : ℕ) : Prop := CgProL l F ∧ Continuous q ∧ Function.Surjective q ∧ q.ker = PuncturedLineSections.Ncl {δ} ∧
  (∀ V : Subgroup F, IsOpen (V : Set F) → ∃ (n : ℕ) (x : Fin n → V), CgFreeOn l x) ∧ ResidueSumZero l q δ ∧
  ∃ (ψ' : F ≃ₜ* F) (c : F), (∀ g : F, q (ψ' g) = ψ (q g)) ∧ ψ' δ = c * δ ^ Q * c⁻¹
def IsCupProduct (V : Subgroup H) (χ χ' : H → ℤ_[l]) (s : ℤ_[l]) : Prop := ∃ (e : F → ℤ_[l]) (B : Finset F), ContinuousOn e (V.comap q : Set F) ∧
  (∀ g ∈ V.comap q, ∀ g' ∈ V.comap q, e (g * g') = e g + e g' + χ (q g) * χ' (q g')) ∧ Tr ⊤ (V.comap q) B ∧ s = ∑ c ∈ B, e (c⁻¹ * δ * c)
end
def U1 : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (q : F →* H) (δ : F) (ψ : H ≃ₜ* H) (Q : ℕ), IsPuncturedTower l q δ ψ Q → CentralLiftsOnNonOpenSubgroups l H ∧ ∀ (V : Subgroup H) (χ : H → ZMod l), IsOpen (V : Set H) → IsContinuousCharacterOn₂ V χ →
  ∃ χ' : H → ℤ_[l], IsContinuousCharacterOn₂ V χ' ∧ ∀ g ∈ V, PadicInt.toZMod (χ' g) = χ g
def U2 : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (q : F →* H) (δ : F) (ψ : H ≃ₜ* H) (Q : ℕ), IsPuncturedTower l q δ ψ Q → ∀ (V : Subgroup H) (χ χ' : H → ℤ_[l]), IsOpen (V : Set H) → IsContinuousCharacterOn₂ V χ → IsContinuousCharacterOn₂ V χ' →
  (∃! s : ℤ_[l], IsCupProduct l q δ V χ χ' s) ∧ IsCupProduct l q δ V χ χ 0 ∧
  ((∃ g ∈ V, IsUnit (χ g)) → ∃ (χ'' : H → ℤ_[l]) (s : ℤ_[l]), IsContinuousCharacterOn₂ V χ'' ∧ IsCupProduct l q δ V χ χ'' s ∧ IsUnit s)
def U3 : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (q : F →* H) (δ : F) (ψ : H ≃ₜ* H) (Q : ℕ), IsPuncturedTower l q δ ψ Q → ∀ (V V₁ : Subgroup H) (B : Finset H) (κ κ₁ χ : H → ℤ_[l]) (s : ℤ_[l]), IsOpen (V : Set H) → V ≤ V₁ → Tr V₁ V B →
  IsContinuousCharacterOn₂ V κ → IsContinuousCharacterOn₂ V₁ κ₁ → IsContinuousCharacterOn₂ V₁ χ → (∀ v : H, (∀ c ∈ B, c⁻¹ * v * c ∈ V) → κ₁ v = ∑ c ∈ B, κ (c⁻¹ * v * c)) →
  IsCupProduct l q δ V κ χ s → IsCupProduct l q δ V₁ κ₁ χ s
def U4 : Prop := PuncturedLineSections.ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (q : F →* H) (δ : F) (ψ : H ≃ₜ* H) (Q : ℕ), IsPuncturedTower l q δ ψ Q → ∃ b : Subgroup H → H → H → ℤ_[l], IntersectionForms l ψ Q b
def ProLResidueImplication : Prop := U1 → U2
def ResidueFirstImplication : Prop := U2 → U3
def ResidueSecondImplication : Prop := U1 → U2 → U3 → U4

end ProLTower
end G
end PadicSections
