import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Sums

noncomputable section

namespace PadicSections.G.MinpolyDegreeBoundStatements

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.ValuationBoundedElements Polynomial

def BoundedUnderConjugation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    (σ : k →ₐ[MvRatFuncZMod p d] k) (E : ℕ) (y : k), Bd p d k E y → Bd p d k E (σ y)

def BoundedPolynomialTotalDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    (a : Ap p d) (D : ℕ), Bd p d k D (mvPolynomialToExtensionField p d k a) → a.totalDegree ≤ D

def FixedElementPowerInBase : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    [IsAlgClosure (MvRatFuncZMod p d) k] (c : k), (∀ σ : k ≃ₐ[MvRatFuncZMod p d] k, σ c = c) →
    ∃ n : ℕ, c ^ (p ^ n) ∈ (algebraMap (MvRatFuncZMod p d) k).range

def PolynomialIsPowerOfMinpoly : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    [IsAlgClosure (MvRatFuncZMod p d) k] (t : k) (P : (MvRatFuncZMod p d)[X]), P ≠ 0 →
    (∀ z : k, (P.map (algebraMap (MvRatFuncZMod p d) k)).IsRoot z → aeval z (minpoly (MvRatFuncZMod p d) t) = 0) →
    ∃ c : MvRatFuncZMod p d, ∃ s : ℕ, P = C c * minpoly (MvRatFuncZMod p d) t ^ s

def ExistsPrimitiveMultiple : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (f : (MvRatFuncZMod p d)[X]), f ≠ 0 →
    ∃ m : (Ap p d)[X], m.IsPrimitive ∧ ∃ l : MvRatFuncZMod p d, l ≠ 0 ∧
      m.map (algebraMap (Ap p d) (MvRatFuncZMod p d)) = C l * f

def DGauss : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (m Q : (Ap p d)[X]) (a : MvRatFuncZMod p d) (s B : ℕ),
    m.IsPrimitive → 0 < s → a ≠ 0 →
    Q.map (algebraMap (Ap p d) (MvRatFuncZMod p d)) = C a * (m.map (algebraMap (Ap p d) (MvRatFuncZMod p d))) ^ s →
    (∀ j, (Q.coeff j).totalDegree ≤ s * B) → ∀ j, (m.coeff j).totalDegree ≤ B

end PadicSections.G.MinpolyDegreeBoundStatements
