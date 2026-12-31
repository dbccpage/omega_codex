import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeNormalFormStatements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoFiltrationStatements

namespace PadicSections
namespace MagnusFiltration

open Matrix

def IsSymbolModDigits (p g w r : ℕ) [Fact p.Prime] (hg : 1 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) {F : Type} [Group F] [TopologicalSpace F]
    (x : SL g → F) (m : ℕ) (f : F) (s : IntWordComb (SL g)) : Prop :=
  s ∈ rankThreeSymbolSubgroup g hg ∧ s ∈ WordWeightFiltration p (fun _ => w) m ∧
    ∀ φ : F →* (SurfaceWordRing p g w (m + r))ˣ, IsOpen (φ.ker : Set F) →
      (∀ i, ((φ (x i) : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) =
        1 + SurfaceWordRing.mk p g w (m + r) (FreeAlgebra.ι ℤ i)) →
      ((φ f : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) =
        1 + SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra s))

def RankThreeSymbolExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g),
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])), S2Adapted p g (by omega) κ →
  ∀ (w r : ℕ), r + 1 ≤ w →
  ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, ∃ s, IsSymbolModDigits p g w r (by omega) κ x m f s

def AdaptedLetterLifts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g),
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])), S2Adapted p g (by omega) κ →
  ∀ (w r : ℕ), r + 1 ≤ w →
  ∀ a, ∃ f, κ (ab f) = Pi.single a 1 ∧ IsSymbolModDigits p g w r (by omega) κ x w f (Finsupp.single [a] 1)

def RankThreeSymbolFiltration : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g),
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])), S2Adapted p g (by omega) κ →
  ∀ (w r : ℕ), r + 1 ≤ w →
  ∀ sg : ℕ → F → IntWordComb (SL g),
    (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r (by omega) κ x m f (sg m f)) →
    (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, ∀ f' ∈ SurfaceMagnusStep p g w x m,
      sg m (f * f') - (sg m f + sg m f') ∈ WordWeightFiltration p (fun _ : SL g => w) (m + r)) ∧
    (∀ m m', w ≤ m → m ≤ m' → m' ≤ m + r → ∀ f ∈ SurfaceMagnusStep p g w x m,
      (sg m f ∈ WordWeightFiltration p (fun _ : SL g => w) m' ↔ f ∈ SurfaceMagnusStep p g w x m')) ∧
    (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x (m + 1), sg m f - sg (m + 1) f ∈ WordWeightFiltration p (fun _ : SL g => w) (m + r)) ∧
    (∀ u : Fin 3 → ℤ, ∀ m, w ≤ m → ∀ μ : ℤ, (p : ℤ) ^ (m - w) ∣ μ →
      ∃ f ∈ SurfaceMagnusStep p g w x m, sg m f - μ • letterSpanElement (rankThreeLetter g hg) u ∈ WordWeightFiltration p (fun _ : SL g => w) (m + r)) ∧
    (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, ∀ a, ∃ z : ℤ_[p],
      ((sg m f [a] : ℤ) : ℤ_[p]) - κ (ab f) a = (p : ℤ_[p]) ^ (m - w + r) * z)

def ActionThroughLifts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 3 ≤ g),
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])), S2Adapted p g (by omega) κ →
  ∀ (w r : ℕ), r + 1 ≤ w →
  ∀ gen : SL g → F, (∀ a, κ (ab (gen a)) = Pi.single a 1) →
  ∀ sg : ℕ → F → IntWordComb (SL g),
    (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, IsSymbolModDigits p g w r (by omega) κ x m f (sg m f)) →
    (∀ m m', w ≤ m → w ≤ m' → ∀ f ∈ SurfaceMagnusStep p g w x m, ∀ f' ∈ SurfaceMagnusStep p g w x m',
      sg (m + m') (f * f' * f⁻¹ * f'⁻¹) -
        (s3mulN p r g (by omega) κ (sg m f) (sg m' f') - s3mulN p r g (by omega) κ (sg m' f') (sg m f)) ∈
        WordWeightFiltration p (fun _ : SL g => w) (m + m' + r)) ∧
    (∀ φ : MulAut F, Continuous φ → ∀ v, (∀ a, (gen a)⁻¹ * φ (gen a) ∈ SurfaceMagnusStep p g w x (w + v)) →
      ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + v)) ∧
    (∀ φ : MulAut F, Continuous φ → ∀ (v j : ℕ) (u : Fin 3 → ℤ) (M : Matrix (SL g) (SL g) ℤ),
      r ≤ v → v ≤ w + j →
      (∀ a, (gen a)⁻¹ * φ (gen a) ∈ SurfaceMagnusStep p g w x (w + v) ∧
        sg (w + v) ((gen a)⁻¹ * φ (gen a)) -
          ((p : ℤ) ^ v • normalFormDerivation p r g (by omega) κ M (Finsupp.single [a] 1) +
            (p : ℤ) ^ j • wordBracket (rankThreeLetter g hg) u (Finsupp.single [a] 1)) ∈ WordWeightFiltration p (fun _ : SL g => w) (w + v + r)) →
      ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + v) ∧
        sg (m + v) (f⁻¹ * φ f) -
          ((p : ℤ) ^ v • normalFormDerivation p r g (by omega) κ M (sg m f) + (p : ℤ) ^ j • wordBracket (rankThreeLetter g hg) u (sg m f)) ∈
          WordWeightFiltration p (fun _ : SL g => w) (m + v + r)) ∧
    (∀ φ : MulAut F, Continuous φ → (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + 1)) →
      ∀ n a, (gen a)⁻¹ * (φ ^ p ^ n) (gen a) ∈ SurfaceMagnusStep p g w x (w + n) ∧
        sg (w + n) ((gen a)⁻¹ * (φ ^ p ^ n) (gen a)) -
          wordLengthPart 1 (sg (w + n) ((gen a)⁻¹ * (φ ^ p ^ n) (gen a))) ∈ WordWeightFiltration p (fun _ : SL g => w) (w + n + r))

def RankThreeSurfaceImplication : Prop :=
  RankThreeAdaptedLetters → RankThreeLinearData → RankThreeNormalForms → SurfaceStepFiltration → RankThreeSymbolExists → AdaptedLetterLifts → RankThreeSymbolFiltration →
    ActionThroughLifts → RankThreeSurfaceWords

end MagnusFiltration
end PadicSections
