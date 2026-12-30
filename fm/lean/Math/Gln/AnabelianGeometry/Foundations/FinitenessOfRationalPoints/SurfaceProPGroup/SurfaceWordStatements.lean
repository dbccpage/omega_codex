import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Statements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.Statement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.Statement

namespace PadicSections
namespace B

open Matrix

def SurfaceGroupWordData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 4 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : Fin g × Bool → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (Fin g × Bool → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (e : Fin 3 → (Fin g × Bool → ℤ_[p])),
    LinearIndependent (ZMod p) (fun k i => PadicInt.toZMod (e k i)) →
  ∀ (w r : ℕ), r + 1 ≤ w →
  ∃ (Λ : WeightedWordData p w) (Φ : WordSymbolFiltration Λ r F)
    (κ : (Fin g × Bool → ℤ_[p]) ≃ₗ[ℤ_[p]] (Λ.E → ℤ_[p])) (gen : Λ.E → F)
    (mulN : WordCombination₃ Λ.E →+ WordCombination₃ Λ.E →+ WordCombination₃ Λ.E) (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E),
    (∀ a, Λ.wt a = w) ∧
    (∀ m, (Φ.S m).Normal ∧ IsOpen (Φ.S m : Set F) ∧ IsClosed (Φ.S m : Set F) ∧
      ∀ φ : MulAut F, Continuous φ → ∀ f ∈ Φ.S m, φ f ∈ Φ.S m) ∧
    (⨅ m, Φ.S m) = ⊥ ∧
    (∀ m m', w ≤ m → w ≤ m' → ⁅Φ.S m, Φ.S m'⁆ ≤ Φ.S (m + m')) ∧
    (∀ k, κ (e k) = Pi.single (Λ.x k) 1) ∧
    (∀ a, κ (ab (gen a)) = Pi.single a 1) ∧
    (∀ a, Φ.sg w (gen a) = Finsupp.single [a] 1) ∧
    (∀ m, w ≤ m → ∀ f ∈ Φ.S m, ∀ a, ∃ z : ℤ_[p],
      ((Φ.sg m f [a] : ℤ) : ℤ_[p]) - κ (ab f) a = (p : ℤ_[p]) ^ (m - w + r) * z) ∧
    (∀ m m', ∀ f ∈ Fil p Λ.wt m, ∀ f' ∈ Fil p Λ.wt m', mulN f f' ∈ Fil p Λ.wt (m + m')) ∧
    (∀ (k : Fin 3) a,
      mulN (Finsupp.single [Λ.x k] 1) (Finsupp.single [a] 1) = Finsupp.single [Λ.x k, a] 1 ∧
      mulN (Finsupp.single [a] 1) (Finsupp.single [Λ.x k] 1) = Finsupp.single [a, Λ.x k] 1) ∧
    (∀ m m', w ≤ m → w ≤ m' → ∀ f ∈ Φ.S m, ∀ f' ∈ Φ.S m',
      Φ.sg (m + m') (f * f' * f⁻¹ * f'⁻¹) -
        (mulN (Φ.sg m f) (Φ.sg m' f') - mulN (Φ.sg m' f') (Φ.sg m f)) ∈
        Fil p Λ.wt (m + m' + r)) ∧
    (∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a)) ∧
    (∀ M n, ∀ f ∈ Fil p Λ.wt n, der M f ∈ Fil p Λ.wt n) ∧
    (∀ M d f, Homog d f → Homog d (der M f)) ∧
    (∀ M M' f, der (M + M') f = der M f + der M' f) ∧
    (∀ (c : ℤ) M f, der (c • M) f = c • der M f) ∧
    (∀ φ : MulAut F, Continuous φ → ∀ v, (∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + v)) →
      ∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + v)) ∧
    (∀ φ : MulAut F, Continuous φ → ∀ (v j : ℕ) (u : Fin 3 → ℤ) (M : Matrix Λ.E Λ.E ℤ),
      r ≤ v → v ≤ w + j →
      (∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + v) ∧
        Φ.sg (w + v) ((gen a)⁻¹ * φ (gen a)) -
          ((p : ℤ) ^ v • der M (Finsupp.single [a] 1) +
            (p : ℤ) ^ j • wordBracket₂ Λ.x u (Finsupp.single [a] 1)) ∈ Fil p Λ.wt (w + v + r)) →
      ∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + v) ∧
        Φ.sg (m + v) (f⁻¹ * φ f) -
          ((p : ℤ) ^ v • der M (Φ.sg m f) + (p : ℤ) ^ j • wordBracket₂ Λ.x u (Φ.sg m f)) ∈
          Fil p Λ.wt (m + v + r)) ∧
    (∀ φ : MulAut F, Continuous φ → (∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + 1)) →
      ∀ n a, (gen a)⁻¹ * (φ ^ p ^ n) (gen a) ∈ Φ.S (w + n) ∧
        Φ.sg (w + n) ((gen a)⁻¹ * (φ ^ p ^ n) (gen a)) -
          prj 1 (Φ.sg (w + n) ((gen a)⁻¹ * (φ ^ p ^ n) (gen a))) ∈ Fil p Λ.wt (w + n + r))

def PureGroupTheoremOfRankThree : Prop := RankThreeCocycleTheorem → ConjugateOfConjugateModFiltration.{0, 0} → SurfaceGroupWordData → ThmCPure

end B
end PadicSections
