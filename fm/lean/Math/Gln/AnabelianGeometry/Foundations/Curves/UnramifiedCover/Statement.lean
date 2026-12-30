import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def UnramifiedGaloisIsCover : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (F E : Type) [Field F] [Field E] [Algebra k F] [Algebra k E] (ι : F →ₐ[k] E)
    (G : Type) [Group G] [Fintype G] (σ : G →* (E ≃ₐ[k] E)), Function.Injective σ →
    (∀ x : E, (∀ g, σ g x = x) ↔ x ∈ ι.range) →
    (∀ (W : B.HPlace k E) (V : B.HPlace k F) (t : F), W.1.comap ι.toRingHom = V.1 → B.IsUnif V t →
      B.IsUnif W (ι t)) →
  ∀ (M₀ : CurveModelData k Ω F) (M : CurveModelData k Ω E), M₀.ok → M.ok →
    ∃ (j : M₀.C.F →ₐ[Ω] M.C.F) (ρ : G →* (M.C.F ≃ₐ[Ω] M.C.F)), Cov M₀.C M.C j ρ ∧
      (∀ y : F, j (M₀.j y) = M.j (ι y)) ∧ ∀ (g : G) (x : E), ρ g (M.j x) = M.j (σ g x)

end PadicSections.G.Mv
