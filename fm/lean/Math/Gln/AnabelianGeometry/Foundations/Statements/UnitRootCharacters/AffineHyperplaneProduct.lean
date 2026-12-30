import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Statement

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def xiM {F L W : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup W] [Module F W] (θ : W →ₗ[F] L) (μ : Module.Dual F W) : L := ∏ᶠ (w : W) (_ : μ w = 1), θ w
def AffineHyperplaneProductFirst : Prop := ∀ (F L W : Type) [Field F] [Finite F] [Field L] [Algebra F L] [AddCommGroup W] [Module F W] [Finite W] (θ : W →ₗ[F] L), Function.Injective θ →
  ∃ σ : Module.Dual F W →ₗ[F] L, ∀ μ, μ ≠ 0 → σ μ * xiM θ μ = 1
def AffineHyperplaneProductSecond : Prop := ∀ (F L W : Type) [Field F] [Finite F] [Field L] [Algebra F L] [AddCommGroup W] [Module F W] [Finite W] (θ : W →ₗ[F] L) (U : Submodule F W) (μ : Module.Dual F U),
  Function.Injective θ → μ ≠ 0 → ∑ᶠ (ν : Module.Dual F W) (_ : ν ∘ₗ U.subtype = μ), xiM θ ν = xiM (θ ∘ₗ U.subtype) μ ^ Nat.card (W ⧸ U)
def AffineHyperplaneProductProperty : Prop := ∀ (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] (P : ℕ) (X Y : L), 1 ≤ P → P < Fintype.card F → (∀ c : F, X + c • Y ≠ 0) →
  ∑ c : Fˣ, algebraMap F L (c : F) ^ (Fintype.card F - P) / (X + (c : F) • Y) = (-1) ^ P * Y ^ (P - 1) / X ^ P / (1 - (Y / X) ^ (Fintype.card F - 1))
def CWf : Prop := ∀ (F R : Type) [Field F] [Fintype F] [CommRing R] [Algebra F R] (n : ℕ) (P : MvPolynomial (Fin n) R), P.totalDegree < (Fintype.card F - 1) * n →
  ∑ x : Fin n → F, MvPolynomial.eval (fun i => algebraMap F R (x i)) P = 0
def GenIrr : Prop := ∀ (k : Type) [Field k] (m n : ℕ) (T₀ : Matrix (Fin n) (Fin n) k) (T : Fin m → Matrix (Fin n) (Fin n) k), 1 ≤ n → Submodule.span k (Set.range T) = ⊤ →
  Irreducible (T₀.map (MvPolynomial.C (σ := Fin m)) + ∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) k) • (T i).map (MvPolynomial.C (σ := Fin m))).charpoly
def Cyc : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (a f : ℕ → R), (1 - Matrix.of fun i j : Fin n => (if (i : ℕ) = j + 1 then a j else 0) + if (i : ℕ) = 0 then f j else 0).det =
  1 - ∑ i ∈ Finset.range n, f i * ∏ j ∈ Finset.range i, a j
def AffineHyperplaneProductReduction : Prop := AffineHyperplaneProductFirst → AffineHyperplaneProductSecond

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
