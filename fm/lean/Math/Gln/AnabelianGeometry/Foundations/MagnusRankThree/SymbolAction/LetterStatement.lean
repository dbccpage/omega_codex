import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeSymbolDigitStatements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationCharacteristic

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.SurfaceMagnusMaps

def InducedEndLetterStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g),
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F)
    (hF : IsPresented p F x {surfaceWord g}),
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])), S2Adapted p g (by omega) κ →
  ∀ (w r : ℕ) (hwr : r + 1 ≤ w),
  ∀ gen : SL g → F, (∀ a, κ (ab (gen a)) = Pi.single a 1) →
  ∀ sg : ℕ → F → IntWordComb (SL g),
    (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r (by omega) κ x m f (sg m f)) →
  ∀ φ : MulAut F, Continuous φ → ∀ (v j : ℕ) (u : Fin 3 → ℤ) (M : Matrix (SL g) (SL g) ℤ),
    r ≤ v → v ≤ w + j →
    (∀ a, (gen a)⁻¹ * φ (gen a) ∈ SurfaceMagnusStep p g w x (w + v) ∧
      sg (w + v) ((gen a)⁻¹ * φ (gen a)) -
        ((p : ℤ) ^ v • normalFormDerivation p r g (by omega) κ M (Finsupp.single [a] 1) +
          (p : ℤ) ^ j • wordBracket (rankThreeLetter g hg) u (Finsupp.single [a] 1)) ∈
        WordWeightFiltration p (fun _ : SL g => w) (w + v + r)) →
  ∀ (L : ℕ), w + v + r ≤ L → ∀ (φL : F →* (SurfaceWordRing p g w L)ˣ) (hφL : Good p g w x L φL),
    (∀ k y, y ∈ J p g w L k →
      CharacteristicSteps.theta p (by omega : 1 ≤ w) x hF L φL hφL φ y - y ∈ J p g w L (k + v)) ∧
    ∀ a, CharacteristicSteps.theta p (by omega : 1 ≤ w) x hF L φL hφL φ
        (SurfaceWordRing.mk p g w L (s3back p L g κ (FreeAlgebra.ι ℤ a))) -
      SurfaceWordRing.mk p g w L (s3back p L g κ (FreeAlgebra.ι ℤ a)) -
      ((p : ℤ) ^ v • ∑ b, M b a • SurfaceWordRing.mk p g w L (s3back p L g κ (FreeAlgebra.ι ℤ b)) +
        (p : ℤ) ^ j • ((∑ k, u k • SurfaceWordRing.mk p g w L (s3back p L g κ (FreeAlgebra.ι ℤ (rankThreeLetter g hg k)))) *
          SurfaceWordRing.mk p g w L (s3back p L g κ (FreeAlgebra.ι ℤ a)) -
          SurfaceWordRing.mk p g w L (s3back p L g κ (FreeAlgebra.ι ℤ a)) *
          (∑ k, u k • SurfaceWordRing.mk p g w L (s3back p L g κ (FreeAlgebra.ι ℤ (rankThreeLetter g hg k)))))) ∈
      J p g w L (w + v + r)

end MagnusRankThree
end PadicSections
