import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.Main

namespace PadicSections
namespace Y

open B

def PDivisibleSubsequenceConclusion (p : ℕ) (k : Type) [Field k] (FYk FY : Type) [Field FYk] [Field FY] [Algebra k FYk]
    [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY] (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ) (pts : ℕ → HPlace k FYk) (FZ : Type) [Field FZ]
    [Algebra (AlgebraicClosure k) FZ] [Algebra FZ FY] (zs : HPlace (AlgebraicClosure k) FZ) : Prop :=
  ∀ y : ℕ → HPlace (AlgebraicClosure k) FY, (∀ i (a : FYk), algebraMap FYk FY a ∈ (y i).1 ↔ a ∈ (pts i).1) →
  ∀ τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY, τ'.σ = δ.σ ^ (q ^ (m - 1)) →
  ∀ φ : ℕ → ℕ, StrictMono φ → (∀ a : ℕ, ∃ i₀, ∀ i, i₀ ≤ i →
    ∃ b : PicardZero (AlgebraicClosure k) FY,
      (∀ γ : AbsGaloisGroup k, (∀ x ∈ Pic0Tors (AlgebraicClosure k) FY p,
          PicardZero.push placeDegreeAutInvariant_holds (act γ) x = x) →
        PicardZero.push placeDegreeAutInvariant_holds (act γ) b = b) ∧
      ∀ D : DegreeZeroDivisors (AlgebraicClosure k) FY, (D : HDiv (AlgebraicClosure k) FY) =
          Finsupp.single (HPlace.push τ' (y (φ i))) 1 - Finsupp.single (y (φ i)) 1 →
        p ^ a • b = q • (QuotientAddGroup.mk D : PicardZero (AlgebraicClosure k) FY)) →
    ∃ Q : HPlace (AlgebraicClosure k) FY, Q.1.comap (algebraMap FZ FY) = zs.1 ∧
      ∃ n : ℕ, 1 ≤ n ∧
        n • (Finsupp.single (HPlace.push τ' Q) (1 : ℤ) - Finsupp.single Q 1) ∈
          Prin (AlgebraicClosure k) FY

theorem S8C_picardPointsLemma_of (p : ℕ) (k : Type) [Field k] (FYk FY : Type) [Field FYk] [Field FY]
    [Algebra k FYk] [Algebra (AlgebraicClosure k) FY] [Algebra FYk FY]
    (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY) (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ)
    (pts : ℕ → HPlace k FYk) (FZ : Type) [Field FZ] [Algebra (AlgebraicClosure k) FZ]
    [Algebra FZ FY] (zs : HPlace (AlgebraicClosure k) FZ)
    (hLB : ∀ τ' : ConstantPreservingAut₃ (AlgebraicClosure k) FY, τ'.σ = δ.σ ^ (q ^ (m - 1)) →
      LemmaB (AlgebraicClosure k) FZ FY τ' zs)
    (hP : PDivisibleSubsequenceConclusion p k FYk FY act δ q m pts FZ zs) : PicardPointsLemma p k FYk FY act δ q m pts := by
  intro y hy τ' hτ' φ hφ hyp
  obtain ⟨Q, hQ, n, hn, hprin⟩ := hP y hy τ' hτ' φ hφ hyp
  exact hLB τ' hτ' Q hQ n hn hprin

end Y
end PadicSections
