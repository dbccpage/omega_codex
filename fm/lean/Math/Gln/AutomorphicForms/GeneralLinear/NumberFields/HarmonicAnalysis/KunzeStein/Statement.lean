import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement
open NumberField NumberField.InfinitePlace.Completion Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal InnerProductSpace Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein

def Itself {k K : Type} [Field k] [NumberField k] [Field K] [TopologicalSpace K] {n : ℕ} (j : GL (Fin n) K →* G k n) : Prop :=
  (∀ φ, IsCuspForm φ → (∀ᶠ v in cofinite, ∃ a, Sat v φ a) → (IsTemperedAtPlace j φ ↔ HasAlmostSquareIntegrableCoefficient j φ)) ∧
  ((∀ φ, IsCuspForm φ → (∀ᶠ v in cofinite, ∃ a, Sat v φ a) → IsTemperedAtPlace j φ) → ∀ φ, IsCuspForm φ → HasAlmostSquareIntegrableCoefficient j φ)
def End : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), 0 < n → (∀ v : Pl k, Itself (finitePlaceEmbedding (n := n) v)) ∧
  (∀ (w : InfinitePlace k) hw, Itself (infinitePlaceEmbedding (n := n) w (ringEquivRealOfIsReal hw))) ∧
  ∀ (w : InfinitePlace k) hw, Itself (infinitePlaceEmbedding (n := n) w (ringEquivComplexOfIsComplex hw))
def Plain (k : Type) [Field k] [NumberField k] : Prop := ∀ f : Form k, (∀ v, HasAlmostSquareIntegrableCoefficient (finitePlaceEmbedding v) f.φ) ∧
  (∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) f.φ) ∧ ∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) f.φ

end GeneralLinearForms.KunzeStein
