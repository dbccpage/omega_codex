import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootFunctional
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.PrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SphericalVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]

def bK (o : GL (Fin n) 𝕜) : ℂ := if dd 𝕜 = 1 then 1 + cc o.val.det else 1
def FxK (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) : Prop := ∀ o : GL (Fin n) 𝕜, IsUnitaryGL o → (dd 𝕜 = 1 → o.val.det = 1) → ∀ g, φ (g * j o) = φ g
def mK (ν : Measure (GL (Fin n) 𝕜)) (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (g : H) : ℂ := ∫ o, bK o * φ (g * j o) ∂ν
def FxL [MeasurableSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (L : List CharacterEntry) : Prop := ∃ f₀ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, FxK (MonoidHom.id _) f₀ ∧ Wf μ 1 L f₀ ≠ 0

def CompactWeightProperties : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)), NuK ν → Continuous (bK : GL (Fin n) 𝕜 → ℂ) ∧ (∀ o : GL (Fin n) 𝕜, IsUnitaryGL o → ‖bK o‖ ≤ 2 ∧ (bK o ≠ 0 → dd 𝕜 = 1 → o.val.det = 1)) ∧
  (∀ κ o : GL (Fin n) 𝕜, IsUnitaryGL κ → (dd 𝕜 = 1 → κ.val.det = 1) → bK (κ * o) = bK o ∧ bK (o * κ) = bK o) ∧ ∫ o, bK o ∂ν ≠ 0
def WeightedMeanInInducedSpace : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜) (L : List CharacterEntry) (ν : Measure (GL (Fin n) 𝕜)), IsSelfDualMeasure μ → c ≠ 0 → NuK ν → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L,
  mK ν (MonoidHom.id _) f ∈ NormalisedPrincipalSeries L ∧ FxK (MonoidHom.id _) (mK ν (MonoidHom.id _) f) ∧ ∀ g, Wf μ c L (mK ν (MonoidHom.id _) f) g = ∫ o, bK o * Wf μ c L f (g * o) ∂ν
def SphericalVectorValueAtOne : Prop := ∀ (n : ℕ) (L : List CharacterEntry), ∀ f₀ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L, FxK (MonoidHom.id _) f₀ → (f₀ 1 = 0 → f₀ = 0) ∧ (f₀ 1 ≠ 0 → ∀ i j : Fin n, (L.getD i 0).1 % 2 = (L.getD j 0).1 % 2)
def St_beta : Prop := ∀ (μ : Measure ℝ) (z : ℂ), IsSelfDualMeasure μ → 0 < z.re → Integrable (fun y : ℝ => ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(z + 1) / 2)) μ ∧ ∫ y : ℝ, ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(z + 1) / 2) ∂μ = Gammaℝ z / Gammaℝ (z + 1)
def SimpleRootFunctionalOnFixedVector : Prop := ∀ (μ : Measure ℝ) (n : ℕ) (p q : Fin n) (ρ : ℝ → ℝ) (L : List CharacterEntry), IsSelfDualMeasure μ → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → (L.getD p 0).1 % 2 = (L.getD q 0).1 % 2 → 0 < (L.getD p 0 - L.getD q 0).2.re →
  ∀ f₀ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L, FxK (MonoidHom.id _) f₀ → Ell μ p q ρ (L.getD p 0 - L.getD q 0) f₀ = iL ℝ (L.getD p 0 - L.getD q 0 + (0, 1)) * f₀ 1
def SphericalIdentityContinuation : Prop := ∀ (μ : Measure ℝ) (n : ℕ) (p q : Fin n) (ρ : ℝ → ℝ) (L : List CharacterEntry), IsSelfDualMeasure μ → p.val + 1 = q.val → IsNormalizedRadialCutoff μ ρ → (L.getD p 0).1 % 2 = (L.getD q 0).1 % 2 →
  ∀ f₀ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L, FxK (MonoidHom.id _) f₀ → Ell μ p q ρ (L.getD p 0 - L.getD q 0) f₀ = iL ℝ (L.getD p 0 - L.getD q 0 + (0, 1)) * f₀ 1
def SphericalVectorsAdjacentEntries : Prop := ∀ (μ : Measure ℝ) (A B : List CharacterEntry) (x x' : CharacterEntry), IsSelfDualMeasure μ → IsLinkedBelow ℝ x x' → ¬ FxL μ (A.length + B.length + 2) (A ++ x :: x' :: B)

end GeneralLinearForms.SphericalVectors
