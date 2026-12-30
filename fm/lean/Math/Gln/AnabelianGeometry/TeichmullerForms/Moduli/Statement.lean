import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Markings
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Transfer
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime] {g : ℕ} {P : ProfiniteGrp.{0}}

namespace GenericCurve
variable (𝒳 : GenericCurve g P)

structure HasPrymLevels : Prop where
  index : ∀ m, ∃ N₀, ∀ N ≤ N₀, ∀ (M : 𝒳.LocalModel N) e, m ≤ M.chart.index e
  exists_characteristic : ∀ N₀ : OpenNormalSubgroup P, ∃ N ≤ N₀, (∀ α : P ≃ₜ* P, ∀ γ ∈ N, α γ ∈ N) ∧
    ∃ A : PeriodMap p 𝒳.F, 𝒳.IsCompactLevel N A.X A.t

variable {p 𝒳} in
theorem HasPrymLevels.exists_periodMap (h : 𝒳.HasPrymLevels p) (N₀ : OpenNormalSubgroup P) :
    ∃ N ≤ N₀, ∃ A : PeriodMap p 𝒳.F, 𝒳.IsCompactLevel N A.X A.t :=
  (h.exists_characteristic N₀).imp fun _ h => ⟨h.1, h.2.2⟩

def HasBaseLevels : Prop :=
  ∀ N₀, ∃ N ≤ N₀, ∃ A : PeriodMap p 𝒳.F, 𝒳.IsCompactLevel N A.X A.t ∧ A.FiniteClasses 𝒳.interior ∧
    ∃ S : Finset 𝒳.F, (S : Set 𝒳.F) ⊆ A.X ∧ ∀ X₀ : Subfield 𝒳.F, (S : Set 𝒳.F) ⊆ X₀ → IsGalois X₀ 𝒳.F →
      ∃ ρ₀ : (𝒳.F ≃ₐ[X₀] 𝒳.F) →* Matrix (Fin A.genus ⊕ Fin A.genus) (Fin A.genus ⊕ Fin A.genus) ℤ_[p],
        Continuous ρ₀ ∧ ∀ σ y, σ (A.θ y) = A.θ (Siegel.act (ρ₀ σ) y)

end GenericCurve

def CanonicalIsAmple : Prop :=
  ∀ (F : Type) [Field F] [Algebra Qbar F] (d : ℕ) (C : Coordinates F d) (A : PeriodMap p F),
    (∀ i, C.x i ∈ A.X) → ∃ c > 0, ∀ B : PeriodMap p F, A.X ≤ B.X →
      (∀ z : Point F, z.stalk B.X B.t = z.stalk B.X A.t) → ∃ m > 0, ∃ e, IsLinearSystem B.X e ∧
        ∀ z : Point F, Submodule.span z.ring (e * A.t ^ m) =
          .span z.ring ((C.jacobian · ^ (c * m)) '' {y | ∀ i, y i ∈ z.stalk B.X B.t})

end MainClauses.AnabelianReciprocity.Forms.Moduli
