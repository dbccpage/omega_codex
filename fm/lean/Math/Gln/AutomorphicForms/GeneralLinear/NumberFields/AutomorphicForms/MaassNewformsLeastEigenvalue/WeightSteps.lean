import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.WeightStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.ParameterSteps

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry NormalisedPrincipalSeries IsUnitaryGL IsSelfDualMeasure Wf NuK)
open GeneralLinearForms.ArchimedeanParameters (HasPrincipalSeriesWhittakerModel)
open GeneralLinearForms.ClassicalMaassForms (CompletionRealEquiv)
open GeneralLinearForms.GodementJacquet (ip)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full Level)

variable {n m k : ℕ} {H : Type} [Group H]
def St_sort : Prop := ∀ [AdeleTopologyProperties ℚ] (m : ℕ) (F : CuspEigenformOfRank ℚ m) (X : Setup F), 0 < m → (∀ z ∈ X.l, z.re = 0) → ∀ L (𝒰 : Submodule ℂ (AdelicBoundedContinuous ℚ (m + 1))), X.L.Perm L → HasPrincipalSeriesWhittakerModel X.μ X.A 1 (fun _ => X.L) 𝒰 → HasPrincipalSeriesWhittakerModel X.μ X.A 1 (fun _ => L) 𝒰
def St_low : Prop := ∀ (μ : Measure ℝ) n k (L : List CharacterEntry), IsSelfDualMeasure μ → k ≤ n → (∀ i < n, (L.getD i 0).2.re = 0 ∧ (Odd (L.getD i 0).1 ↔ n ≤ i + k)) →
  letI U := fun k => {S : Fam (GL (Fin n) ℝ) n k | IsFam (MonoidHom.id _) S ∧ ∀ x, S x ∈ NormalisedPrincipalSeries L}
  (∀ k' ≠ k, ∀ S ∈ U k', S = 0) ∧ ∃ S ∈ U k, (∃ x, Wf μ 1 L (S x) ≠ 0) ∧ ∀ S' ∈ U k, ∃ c : ℂ, S' = c • S
def mean (ν : Measure (GL (Fin n) ℝ)) (j : GL (Fin n) ℝ →* H) (y : Fin k → Fin n → ℝ) (ξ : H → ℂ) (x : Fin k → Fin n → ℝ) (g : H) : ℂ :=
  ∫ o, ((Matrix.of fun a b => x a ⬝ᵥ o.val *ᵥ y b).det : ℝ) * ξ (g * j o) ∂ν
def St_mean : Prop := ∀ [AdeleTopologyProperties ℚ] (m : ℕ) (F : CuspEigenformOfRank ℚ m) (X : Setup F), 0 < m → ∀ (ν : Measure (GL (Fin (m + 1)) ℝ)) k (y : Fin k → Fin (m + 1) → ℝ), NuK ν →
  (∀ L, ∀ s ∈ NormalisedPrincipalSeries L, ∃ S : Fam _ (m + 1) k, IsFam (MonoidHom.id _) S ∧ ∀ x, S x ∈ NormalisedPrincipalSeries L ∧ Wf X.μ 1 L (S x) = mean ν (MonoidHom.id _) y (Wf X.μ 1 L s) x) ∧
  ∀ ξ, F.V ξ → (∀ x, ∃ u : AdelicBoundedContinuous ℚ (m + 1), ⇑u = mean ν (infinitePlaceEmbedding _ X.er) y ξ x ∧ IsCuspidalFunction₂ ⇑u ∧ co 1 0 ⇑u = mean ν (infinitePlaceEmbedding _ X.er) y (co 1 0 ξ) x) ∧ ∀ 𝔫, ∀ Ψ ∈ Forms F k 𝔫,
    ∑ I : Fin k → Fin (m + 1), ip (mean ν (infinitePlaceEmbedding _ X.er) y ξ fun a => Pi.single (I a) 1) (Ψ fun a => Pi.single (I a) 1) = k.factorial * ip ξ (Ψ y)
def St_weight : Prop := ∀ [AdeleTopologyProperties ℚ] (m : ℕ) (F : CuspEigenformOfRank ℚ m) (X : Setup F), 0 < m → (∀ z ∈ X.l, z.re = 0) → HasWeight F X.𝔠 (X.L.countP fun x => Odd x.1)
def St_lift : Prop := Weights ∧ (AdelicTransferComparison.Transfers → OfShifts ∧ MaassPowers)

end GeneralLinearForms.Least
