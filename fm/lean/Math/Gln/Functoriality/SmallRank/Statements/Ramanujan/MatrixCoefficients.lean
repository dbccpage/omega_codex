import Gln.Functoriality.SmallRank.Statements.Ramanujan.Temperedness
open NumberField MeasureTheory Matrix Filter
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def IsHeckeEigenformAlmostEverywhere (φ : G F n → ℂ) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v φ a
def HasSquareIntegrableCoefficientAt (v : Pl F) (φ : G F n → ℂ) : Prop :=
  ∃ μ : Measure (G F n ⧸ RationalTimesCentre F n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G F n) _ μ ∧
    ∀ ν : Measure (GeneralLinearGroup.det : GL (Fin n) (v.adicCompletion F) →* _).ker, ν.IsHaarMeasure →
      MemLp (fun h => ∫ y, φ (y.out⁻¹ * finitePlaceEmbedding v h.1) * star (φ y.out⁻¹) ∂μ) 2 ν
end
def RamanujanTemperedOfSquareIntegrableCoefficient : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, IsHeckeEigenformAlmostEverywhere f.φ → (∃ v, HasSquareIntegrableCoefficientAt v f.φ) → f.Tempered
def TemperedOfTemperedAtOnePlace : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, IsHeckeEigenformAlmostEverywhere f.φ → (∃ v, IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) → f.Tempered
def HeckeUEigenvalueBound : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, ∀ v i c, 0 < i → i < f.n → IsUOperatorEigenfunction v i f.φ c →
  ‖c‖ ≤ √(q v) ^ (i * (f.n - i)) * q v ^ (i * (1 / 2 - 1 / (2 * (f.n / 2 : ℕ))) : ℝ)
end CyclicBaseChange
