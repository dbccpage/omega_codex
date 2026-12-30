import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
section
variable {C G B : Type} [NormedField C] [Group G] [CommRing B] [Algebra C B] [MulSemiringAction G B]

def IsCoboundary (M : Subgroup G) (U : Subalgebra C B) (c : G → B) : Prop :=
  ∃ x ∈ U, ∀ γ ∈ M, γ • x - x = c γ

structure HasRatio [TopologicalSpace G] (α : G → C) (M : Subgroup G) (β : G → C) (w : B) : Prop where
  isCharacter : IsCharacter M β
  smul_eq : ∀ γ ∈ M, γ • w = w
  isCoboundary : IsCoboundary M (⊤ : Subalgebra C B) fun γ => β γ • 1 - α γ • w

end

structure Tower (C P B : Type) [NormedField C] [Group P] [TopologicalSpace P] [NormedCommRing B]
    [NormedAlgebra C B] [MulSemiringAction P B] where
  t : Bˣ
  U : Subalgebra C B
  V : Subalgebra C B
  α₀ : P → C
  α₁ : P → C
  continuous_smul (x : B) : Continuous fun γ : P => γ • x
  smul_mem_U (γ : P) : ∀ x ∈ U, γ • x ∈ U
  smul_mem_V (γ : P) : ∀ x ∈ V, γ • x ∈ V
  isCharacter : IsCharacter ⊤ α₀
  hasRatio : HasRatio α₀ ⊤ α₁ (t : B)
  connected : ∃ K > 0, ∀ u ∈ U, ∀ v ∈ V, ∃ c : C, ‖u - c • 1‖ ≤ K * ‖u - v‖
  split (x : B) : ∃ u ∈ U, u - x ∈ V
  ax : ∃ K > 0, ∀ (M : Subgroup P) (x : B), ∀ δ > 0, (∀ γ ∈ M, ‖γ • x - x‖ ≤ δ) →
    ∃ y, (∀ γ ∈ M, γ • y = y) ∧ ‖x - y‖ ≤ K * δ
  tate (M : OpenNormalSubgroup P) : ∃ K > 0, ∀ w x : B, ∀ δ > 0, (∀ γ ∈ M, γ • w = w) →
    (∀ γ ∈ M, ‖γ • x - x - α₀ γ • w‖ ≤ δ) → ‖w‖ ≤ K * δ
  exists_ratio (M : OpenNormalSubgroup P) (β : P → C) : IsCharacter M.toSubgroup β →
    ∃ w ∈ U, ↑t⁻¹ * w ∈ V ∧ HasRatio α₀ M.toSubgroup β w
  kernel (M : OpenNormalSubgroup P) (β : P → C) : HasRatio α₀ M.toSubgroup β (0 : B) →
    IsCoboundary M.toSubgroup U (β · • 1) ∧ IsCoboundary M.toSubgroup V (β · • 1)
  growth (a b : P → C) : IsCharacter ⊤ a → IsCharacter ⊤ b → ∃ K > 0, ∀ N : OpenNormalSubgroup P,
    ∃ M ≤ N, ∃ ρ > 0, (∀ γ ∈ M, ‖a γ‖ ≤ ρ ∧ ‖b γ‖ ≤ ρ) ∧ ∀ β (w : B) δ,
      HasRatio α₀ M.toSubgroup β w → (∀ γ ∈ M, ‖β γ‖ ≤ δ * ρ) → ‖w‖ ≤ K * δ

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
