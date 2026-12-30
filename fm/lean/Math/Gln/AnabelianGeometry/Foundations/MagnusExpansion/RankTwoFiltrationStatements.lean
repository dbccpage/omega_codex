import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoAdaptedLetters

namespace PadicSections
namespace MagnusFiltration

open Matrix

def SAddSqR (p g : ℕ) (c : FreeAlgebra ℤ (SL g)) : Prop :=
  ∀ (R : Type) [Ring R], ((p : R) ^ 2 = 0) → ∀ s t : SL g → R, (∀ i j, Commute (s i) (t j)) →
    FreeAlgebra.lift ℤ s (standardSymplecticElement ℤ g) = 0 → FreeAlgebra.lift ℤ t (standardSymplecticElement ℤ g) = 0 →
    FreeAlgebra.lift ℤ (s + t) c = FreeAlgebra.lift ℤ s c + FreeAlgebra.lift ℤ t c

def RankTwoWordDataAdditive : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ) (hg : 2 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])), S2Adapted p g hg κ →
  ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod p) A) (D : WordData p A (SL g))
    (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A)
    (der : Matrix (SL g) (SL g) (ZMod p) → A →ₗ[ZMod p] A),
    D.x true = (⟨1, hg⟩, true) ∧ D.x false = (⟨1, hg⟩, false) ∧ IsUniversalSymplecticQuotient p g ψ ∧
    (∀ a, D.l a = ψ (letterCombination p (κ.symm (Pi.single a 1)))) ∧
    (∀ n (e : List (SL g)), D.pr n (ψ (freeAlgebraWord e)) = if e.length = n then ψ (freeAlgebraWord e) else 0) ∧
    (∀ n (c : FreeAlgebra ℤ (SL g)), 1 ≤ n → SHomog n c → SAddSqR p g c → ψ (freeAlgebraReduction p c) ∈ D.Lie) ∧
    (∀ M a, der M (D.l a) = ∑ b, M b a • D.l b) ∧
    (∀ M n f, D.pr n (der M f) = der M (D.pr n f)) ∧
    (∀ (c : ZMod p) n f, D.pr n (der (c • 1) f) = (c * n) • D.pr n f) ∧
    (∀ (M : Matrix (SL g) (SL g) (ZMod p)) (t : A) (Δ : A →ₗ[ZMod p] A),
      (∀ a b, Δ (a * b) = Δ a * b + a * Δ b) →
      (∀ a, Δ (D.l a) = der M (D.l a) + (t * D.l a - D.l a * t)) →
      ∀ f, Δ f = der M f + (t * f - f * t))

def SurfaceStepFiltration : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (w : ℕ), 1 ≤ w →
    (∀ n, ∃ φ : F →* (SurfaceWordRing p g w n)ˣ, IsOpen (φ.ker : Set F) ∧
      ∀ i, ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1 + SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) ∧
    (∀ n (φ φ' : F →* (SurfaceWordRing p g w n)ˣ), IsOpen (φ.ker : Set F) → IsOpen (φ'.ker : Set F) →
      (∀ i, ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1 + SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) →
      (∀ i, ((φ' (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1 + SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) →
      φ = φ') ∧
    (∀ m, (SurfaceMagnusStep p g w x m).Normal ∧ IsOpen (SurfaceMagnusStep p g w x m : Set F) ∧
      IsClosed (SurfaceMagnusStep p g w x m : Set F) ∧
      ∀ φ : MulAut F, Continuous φ → ∀ f ∈ SurfaceMagnusStep p g w x m, φ f ∈ SurfaceMagnusStep p g w x m) ∧
    Antitone (SurfaceMagnusStep p g w x) ∧ (∀ m, m ≤ w → SurfaceMagnusStep p g w x m = ⊤) ∧
    (⨅ m, SurfaceMagnusStep p g w x m) = ⊥ ∧
    (∀ a b, ⁅SurfaceMagnusStep p g w x a, SurfaceMagnusStep p g w x b⁆ ≤ SurfaceMagnusStep p g w x (a + b)) ∧
    (∀ v : SL g → ℤ_[p], ∃ f, ab f = v) ∧
    (∀ k, k ≤ w → ∀ f, (∃ y : SL g → ℤ_[p], ab f = (p : ℤ_[p]) ^ k • y) →
      f ∈ SurfaceMagnusStep p g w x (w + k)) ∧
    ∀ (Y : Type) [Finite Y] (y : Y → F),
      Submodule.span (ZMod p) (Set.range fun b i => PadicInt.toZMod (ab (y b) i)) = ⊤ →
      ∀ φ : MulAut F, Continuous φ → ∀ v, (∀ b, (y b)⁻¹ * φ (y b) ∈ SurfaceMagnusStep p g w x (w + v)) →
        ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + v)

end MagnusFiltration
end PadicSections
