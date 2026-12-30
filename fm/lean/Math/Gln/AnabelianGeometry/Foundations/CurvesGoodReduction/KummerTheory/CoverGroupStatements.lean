import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.SectionsActionCocycle
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.SurfaceGroupData
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.SurfaceGroupAbelianization

noncomputable section

open Matrix

namespace PadicSections
namespace V

def DeckAutomorphismDescends : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : B.AbsGaloisGroup k → B.ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : B.ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (q m : ℕ) (pts : ℕ → B.HPlace k FYk), B.NumberFieldCoverData p k FYk FY act δ q m pts →
    ∃ δL : FYk ≃+* FYk, ∀ a : FYk, δ.σ (algebraMap FYk FY a) = algebraMap FYk FY (δL a)

def KummerDictionary₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : B.AbsGaloisGroup k → B.ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : B.ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (q m : ℕ) (pts : ℕ → B.HPlace k FYk), B.NumberFieldCoverWithPoints p k FYk FY act δ q m pts →
    ∀ g : ℕ, B.IsGenus k FYk (g : ℤ) →
    ∀ x : Fin g × Bool → TowGrp k FY (AlgebraicClosure FY) p,
      IsPresented p (TowGrp k FY (AlgebraicClosure FY) p) x {surfaceWord g} →
    ∀ ab : TowGrp k FY (AlgebraicClosure FY) p → B.S9T p g, Continuous ab →
      (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
    ∀ (V₀ : B.HPlace k FYk) (W₀ : ValuationSubring (TowerField₂ k FY (AlgebraicClosure FY) p))
      (s₀ : B.AbsGaloisGroup k →* (TowerField₂ k FY (AlgebraicClosure FY) p ≃+* TowerField₂ k FY (AlgebraicClosure FY) p))
      (W : ℕ → ValuationSubring (TowerField₂ k FY (AlgebraicClosure FY) p))
      (s : ℕ → B.AbsGaloisGroup k →* (TowerField₂ k FY (AlgebraicClosure FY) p ≃+* TowerField₂ k FY (AlgebraicClosure FY) p))
      (α : B.AbsGaloisGroup k →* MulAut (TowGrp k FY (AlgebraicClosure FY) p))
      (c : ℕ → B.AbsGaloisGroup k → TowGrp k FY (AlgebraicClosure FY) p),
      TowSt_Pts k FYk FY (AlgebraicClosure FY) p V₀ W₀ s₀ pts W s α c →
    ∀ ρ : B.AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p],
      (∀ γ f, ab (α γ f) = ρ γ *ᵥ ab f) →
    ∀ (δt : TowerField₂ k FY (AlgebraicClosure FY) p ≃+* TowerField₂ k FY (AlgebraicClosure FY) p)
      (δF : MulAut (TowGrp k FY (AlgebraicClosure FY) p))
      (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
      (∀ f : FY, δt (algebraMap FY (TowerField₂ k FY (AlgebraicClosure FY) p) f) =
        algebraMap FY (TowerField₂ k FY (AlgebraicClosure FY) p) (δ.σ f)) →
      (∀ σ a, (δF σ) a = δt (σ (δt.symm a))) → (∀ f, ab (δF f) = M *ᵥ ab f) →
      (∀ z : TowGrp k FY (AlgebraicClosure FY) p, (∀ f, z * f = f * z) → z = 1) →
    ∃ φ : B.TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p]),
      B.IsTateBasis p φ ∧ (∀ γ, B.ActsBy p φ (act γ) (ρ γ)) ∧ B.ActsBy p φ δ M ∧
      B.KummerDictionary p g k FYk FY act δ pts (TowGrp k FY (AlgebraicClosure FY) p) α c ab ρ M q m δF φ

def WeilPairingTateBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k] (FYk FY : Type) [Field FYk]
    [Field FY] [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : B.AbsGaloisGroup k → B.ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : B.ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (q m : ℕ) (pts : ℕ → B.HPlace k FYk), B.NumberFieldCoverWithPoints p k FYk FY act δ q m pts →
    ∀ (g : ℕ) (φ : B.TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p]))
      (ρ : B.AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
      (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : B.AbsGaloisGroup k →* ℤ_[p]ˣ),
      B.CutTate p g k FY act δ φ ρ Dt χ →
    ∃ Bm : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p), B.CutWeil p g k FY φ Bm ∧
      (∀ v, v ≠ 0 → ∃ y, v ⬝ᵥ (Bm *ᵥ y) ≠ 0) ∧
      (∀ γ v y, (B.PadicAlgClMatrix (ρ γ) *ᵥ v) ⬝ᵥ (Bm *ᵥ (B.PadicAlgClMatrix (ρ γ) *ᵥ y)) =
        B.L9_toΩ (χ γ : ℤ_[p]) * (v ⬝ᵥ (Bm *ᵥ y))) ∧
      ∀ v y, (B.PadicAlgClMatrix Dt *ᵥ v) ⬝ᵥ (Bm *ᵥ (B.PadicAlgClMatrix Dt *ᵥ y)) = v ⬝ᵥ (Bm *ᵥ y)

def CyclotomicCharacterContinuous : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [NumberField k],
    ∃ χ : B.AbsGaloisGroup k →* ℤ_[p]ˣ, Continuous (fun γ => (χ γ : ℤ_[p])) ∧
      ∀ (γ : B.AbsGaloisGroup k) (n : ℕ) (z : AlgebraicClosure k), z ^ (p ^ n) = 1 → ∃ e : ℕ,
        ((e : ℤ_[p]) - (χ γ : ℤ_[p])) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧ γ z = z ^ e

def CoverGroupDataImplication : Prop :=
  TowerSectionsExist → TowerSectionActionContinuous → TowerSectionCocycleDefined → TowerResidueActionAlmostAll → TowerKrullTopology →
    TowerKummerDivisibility → TowerGroupProPSurfacePresentation → K.ProPSurfaceGroupAbelianization → SurfaceGroupCornerExists → DeckAutomorphismLifts →
    DeckAutomorphismDescends → KummerDictionary₂ → WeilPairingTateBasis → CyclotomicCharacterContinuous → B.CoverPresentedGroupExists

end V
end PadicSections

end
