import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.ContinuousDeckTransformation

noncomputable section

open Matrix

namespace PadicSections
namespace V

def SurfaceGroupCornerExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
    [IsTopologicalGroup Fg] (x : Fin g × Bool → Fg), IsPresented p Fg x {surfaceWord g} → 2 ≤ g →
    ∀ ab : Fg → B.S9T p g, Continuous ab → (∀ a b, ab (a * b) = ab a + ab b) →
      (∀ i, ab (x i) = Pi.single i 1) →
    ∃ Cr : B.ContinuousAutomorphismCorner p g Fg ab,
      Submodule.span ℤ_[p] (Set.range fun uv : B.S9T p g × B.S9T p g => Cr.ad uv.1 uv.2) = ⊤ ∧
      ∀ (k : Type) [Field k] [CharZero k] (α' : B.AbsGaloisGroup k →* MulAut Fg)
      (ρ : B.AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]), Continuous ρ →
      (∀ γ, B.IsBicontinuousMulAut (α' γ)) → (∀ γ f, ab (α' γ f) = ρ γ *ᵥ ab f) →
      (∀ U : Subgroup Fg, U.Normal → IsOpen (U : Set Fg) →
        IsOpen {γ : B.AbsGaloisGroup k | ∀ f, f⁻¹ * α' γ f ∈ U}) →
      B.InnerCornersFormSubmoduleCts Cr α' ρ

def DeckAutomorphismLifts : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), 5 ≤ p → B.IsGenus L FL (g : ℤ) → 2 ≤ g →
    ∀ x : Fin g × Bool → TowGrp L F E p, IsPresented p (TowGrp L F E p) x {surfaceWord g} →
    ∀ ab : TowGrp L F E p → B.S9T p g, Continuous ab → (∀ a b, ab (a * b) = ab a + ab b) →
      (∀ i, ab (x i) = Pi.single i 1) →
    ∀ (V₀ : B.HPlace L FL) (W₀ : ValuationSubring (TowerField₂ L F E p))
      (s₀ : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)),
      V₀.deg = 1 → TowOver p V₀ W₀ → TowIsSec (FL := FL) p s₀ W₀ →
    ∀ α : B.AbsGaloisGroup L →* MulAut (TowGrp L F E p), K.S3ActBy s₀ α →
    ∀ (n : ℕ) (δ : B.ConstantPreservingAut₃ (AlgebraicClosure L) F) (δL : FL ≃+* FL), Nat.Coprime n p →
      (∀ z, δ.σ (algebraMap (AlgebraicClosure L) F z) = algebraMap (AlgebraicClosure L) F z) →
      (∀ a : FL, δ.σ (algebraMap FL F a) = algebraMap FL F (δL a)) → δ.σ ^ n = 1 →
    ∃ (δt : TowerField₂ L F E p ≃+* TowerField₂ L F E p) (δF : MulAut (TowGrp L F E p))
      (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
      (∀ f : F, δt (algebraMap F (TowerField₂ L F E p) f) = algebraMap F (TowerField₂ L F E p) (δ.σ f)) ∧
      δt ^ n = 1 ∧ (∀ σ a, (δF σ) a = δt (σ (δt.symm a))) ∧
      B.IsBicontinuousMulAut δF ∧ δF ^ n = 1 ∧ (∀ f, ab (δF f) = M *ᵥ ab f) ∧
      (∀ z : TowGrp L F E p, (∀ f, z * f = f * z) → z = 1) ∧
      ∃ ξ : B.AbsGaloisGroup L → TowGrp L F E p, Continuous (fun γ => ab (ξ γ)) ∧
        ∀ γ f, α γ (δF f) = ξ γ * δF (α γ f) * (ξ γ)⁻¹

end V
end PadicSections

end
