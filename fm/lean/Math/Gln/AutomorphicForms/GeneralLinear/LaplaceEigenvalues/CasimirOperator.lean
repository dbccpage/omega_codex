import Gln.AutomorphicForms.GeneralLinear.Background.ClassicalLaplacian
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LaplaceEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def om {n : ℕ} (f : GL (Fin n) ℝ → ℂ) (x : GL (Fin n) ℝ) : ℂ := ∑ a, ∑ b, wd [(a, b), (b, a)] f x

def St_sq : Prop := ∀ l : Multiset ℂ, l.map (fun z => -conj z) = l → ∃ x : ℝ, (l.map (· ^ 2)).sum = (x : ℂ) ∧ x ≤ ((l.map re).map (· ^ 2)).sum
def CasimirCommutesRightTranslation : Prop := ∀ (n : ℕ) (f : GL (Fin n) ℝ → ℂ) (x y : GL (Fin n) ℝ), IsSmoothOnRealGroup f → om (fun z => f (z * y)) x = om f (x * y)
def InfinitesimalCharacterLaplaceEigenvalue : Prop := ∀ (n : ℕ) (f : GL (Fin n) ℝ → ℂ) l, InfAt (MonoidHom.id _) f l → LapAt (MonoidHom.id _) f (laplaceEigenvalue n l)
def LaplaceEigenvalueReductionAlongMap : Prop := ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) ℝ →* H) (Φ : H → ℂ) (c : ℂ), LapAt j Φ c ↔ ∀ g, LapAt (MonoidHom.id _) (fun h => Φ (g * j h)) c
def LaplaceEigenspaceTranslationStable : Prop := ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) ℝ →* H) (c : ℂ), ∃ P : Submodule ℂ (H → ℂ),
  (∀ Φ, Φ ∈ P ↔ LapAt j Φ c) ∧ ∀ Φ ∈ P, ∀ y, (fun g => Φ (y * g)) ∈ P ∧ ((∀ x, Commute y (j x)) → (fun g => Φ (g * y)) ∈ P)

def RealConvolutionPreserves : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (n : ℕ) (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (Φ Φ' : G k n → ℂ) β, Continuous Φ → Cpt β → ContDiff ℝ (⊤ : ℕ∞) β → Cnv volume (infinitePlaceEmbedding _ e) β Φ Φ' →
  ∀ c, LapAt (infinitePlaceEmbedding _ e) Φ c → LapAt (infinitePlaceEmbedding _ e) Φ' c
def LaplaceEigenfunctionEnergyEstimate : Prop := ∀ (n : ℕ) (C : ℝ), 0 < n → ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (u : G k n → ℂ) (c : ℂ),
  HasBoundedAutomorphicDerivatives (infinitePlaceEmbedding _ e) u → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) u → LapAt (infinitePlaceEmbedding _ e) u c → ‖c‖ ≤ C → ∀ p, n2 (wj (infinitePlaceEmbedding _ e) [p] u) ≤ A * n2 u
def LaplaceEigenfunctionApproximation : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (n : ℕ) (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (φ : G k n → ℂ) (c : ℂ), IsBoundedAutomorphicScalarFixed φ → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) φ → LapAt (infinitePlaceEmbedding _ e) φ c → ∃ (u : ℕ → G k n → ℂ) (B : ℝ),
  (∀ i, HasBoundedAutomorphicDerivatives (infinitePlaceEmbedding _ e) (u i) ∧ IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) (u i) ∧ LapAt (infinitePlaceEmbedding _ e) (u i) c ∧ ∀ g, ‖u i g‖ ≤ B) ∧ ∀ g, Tendsto (u · g) atTop (𝓝 (φ g))
def EigenfunctionTranslateLipschitzBound : Prop := ∀ (n : ℕ) (C : ℝ), 0 < n → ∃ c₀ δ₀ : ℝ, 0 ≤ c₀ ∧ 0 < δ₀ ∧ ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (φ : G k n → ℂ) (c : ℂ) (δ : ℝ)
  (h : GL (Fin n) ℝ), IsBoundedAutomorphicScalarFixed φ → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) φ → LapAt (infinitePlaceEmbedding _ e) φ c → ‖c‖ ≤ C → δ ≤ δ₀ → (∀ a b, |(h.val - 1) a b| ≤ δ) →
    n2 (fun g => φ (g * infinitePlaceEmbedding _ e h) - φ g) ≤ c₀ * δ ^ 2 * n2 φ
def UniformTranslationNeighbourhood : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (n : ℕ) M (C : ℝ), 0 < n → ∃ U ∈ 𝓝 (1 : G k n), ∀ (φ : G k n → ℂ) (c : (k →+* ℂ) → ℂ), IsBoundedAutomorphicScalarFixed φ →
  Lev Set.univ M φ → (∀ (w : InfinitePlace k) (e : w.Completion ≃+* ℝ), IsSpecialOrthogonalInvariant (infinitePlaceEmbedding w e) φ) → (∀ (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), LapAt (infinitePlaceEmbedding _ e) φ (c τ) ∧ ‖c τ‖ ≤ C) →
    ∀ y ∈ U, n2 (fun g => φ (g * y) - φ g) ≤ n2 φ

def St_Lap : Prop := ClassicalForms.LastLap
def CuspidalLaplaceEigenvalueBound : Prop := ∀ (P : Prop) (H : ℕ → Prop), ClassicalForms.MaassJacquetShalikaBound → ClassicalForms.ClOf P (ClassicalForms.ImpliesPurelyImaginary fun n _ => H n) → ClassicalForms.LapGe P H

end GeneralLinearForms.LaplaceEigenvalues
