import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.Statement

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

def IsotrivialFrobeniusAutomorphism : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] [CharP k p], p.Prime → IsAlgClosed k →
    IsFunField k F → ¬ IsNonIsotrivial k F → ∃ (s : ConstantPreservingAut₃ k F) (N : ℕ), 1 ≤ N ∧
      ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ p ^ N)

def CastelnuovoGenusBound : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
  ∀ (g l : ℕ) (x u : F) (D E : HDiv k F), IsGenus k F g → 1 ≤ l → 0 ≤ D → 0 ≤ E →
    D.deg = l → E.deg = l → x ∈ LSp D → u ∈ LSp E →
    LinearIndependent k (fun a : ℕ × Fin l => x ^ a.1 * u ^ (a.2 : ℕ)) → g ≤ (l - 1) ^ 2

def NonIsotrivialOfMovedBranchPoint : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] [CharP k p], p.Prime → IsAlgClosed k →
    IsFunField k F → ∀ (R : Set (HPlace k F)) (x : F) (t : k), R.Finite →
    (∀ s : ConstantPreservingAut₃ k F, ∀ W ∈ R, HPlace.push s W ∈ R) → x ∉ Set.range (algebraMap k F) →
    (∀ W, W ∉ R → W.1.valuation x = 1 ∧ W.1.valuation (x - 1) = 1 ∧
      W.1.valuation (x - algebraMap k F t) = 1) →
    (∀ N : ℕ, 1 ≤ N → t ^ p ^ N ≠ t) → IsotrivialFrobeniusAutomorphism → IsNonIsotrivial k F

def SuperellipticCurveExample : Prop :=
  CastelnuovoGenusBound → ∀ p l : ℕ, p.Prime → l.Prime → l ≠ p →
  ∃ (K : Type) (_ : Field K) (_ : CharP K p) (k : Type) (_ : Field k) (_ : Algebra K k)
    (_ : IsAlgClosure K k) (F : Type) (_ : Field F) (_ : Algebra k F) (A : Type)
    (_ : Field A) (_ : Algebra F A) (F₀ : Subfield F) (g : ℕ) (R : Set (HPlace k F)) (x : F) (t : k),
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧ PadicSections.G.twBase k F A l ∧
    ZarhinThetaJacobians.Kf (k := k) K F₀ ∧ IsGenus k F g ∧ 2 ≤ g ∧ R.Finite ∧
    (∀ s : ConstantPreservingAut₃ k F, ∀ W ∈ R, HPlace.push s W ∈ R) ∧ x ∉ Set.range (algebraMap k F) ∧
    (∀ W, W ∉ R → W.1.valuation x = 1 ∧ W.1.valuation (x - 1) = 1 ∧
      W.1.valuation (x - algebraMap k F t) = 1) ∧
    (∀ N : ℕ, 1 ≤ N → t ^ p ^ N ≠ t)

end PadicSections.G.Mv
