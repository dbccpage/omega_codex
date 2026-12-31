import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeSymbolDigitStatements

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration

def RankThreeSymbolCommutator : Prop :=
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
        WordWeightFiltration p (fun _ : SL g => w) (m + m' + r))

def RankThreeGeneratorRaising : Prop :=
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
    (∀ φ : MulAut F, Continuous φ → ∀ v, (∀ a, (gen a)⁻¹ * φ (gen a) ∈ SurfaceMagnusStep p g w x (w + v)) →
      ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + v))

def DerivationBracketAction : Prop :=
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
    (∀ φ : MulAut F, Continuous φ → ∀ (v j : ℕ) (u : Fin 3 → ℤ) (M : Matrix (SL g) (SL g) ℤ),
      r ≤ v → v ≤ w + j →
      (∀ a, (gen a)⁻¹ * φ (gen a) ∈ SurfaceMagnusStep p g w x (w + v) ∧
        sg (w + v) ((gen a)⁻¹ * φ (gen a)) -
          ((p : ℤ) ^ v • normalFormDerivation p r g (by omega) κ M (Finsupp.single [a] 1) +
            (p : ℤ) ^ j • wordBracket (rankThreeLetter g hg) u (Finsupp.single [a] 1)) ∈ WordWeightFiltration p (fun _ : SL g => w) (w + v + r)) →
      ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + v) ∧
        sg (m + v) (f⁻¹ * φ f) -
          ((p : ℤ) ^ v • normalFormDerivation p r g (by omega) κ M (sg m f) + (p : ℤ) ^ j • wordBracket (rankThreeLetter g hg) u (sg m f)) ∈
          WordWeightFiltration p (fun _ : SL g => w) (m + v + r))

def RaisingAutPowers : Prop :=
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
    (∀ φ : MulAut F, Continuous φ → (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + 1)) →
      ∀ n a, (gen a)⁻¹ * (φ ^ p ^ n) (gen a) ∈ SurfaceMagnusStep p g w x (w + n) ∧
        sg (w + n) ((gen a)⁻¹ * (φ ^ p ^ n) (gen a)) -
          wordLengthPart 1 (sg (w + n) ((gen a)⁻¹ * (φ ^ p ^ n) (gen a))) ∈ WordWeightFiltration p (fun _ : SL g => w) (w + n + r))

theorem liftsConjugationAction_of_commutator_raising_bracket_powers (h1 : RankThreeSymbolCommutator) (h2 : RankThreeGeneratorRaising) (h3 : DerivationBracketAction) (h4 : RaisingAutPowers) :
    ActionThroughLifts := by
  intro p _ hp g hg F _ _ x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg
  exact ⟨h1 p hp g hg F x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg,
    h2 p hp g hg F x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg,
    h3 p hp g hg F x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg,
    h4 p hp g hg F x hF ab hab hadd hx κ hκ w r hwr gen hgen sg hsg⟩

end MagnusRankThree
end PadicSections
