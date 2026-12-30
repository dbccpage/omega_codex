import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
open MeasureTheory Matrix LocalCorrespondence.LF
noncomputable section
namespace LocalCorrespondence
variable {x : LF} {n : ℕ}
def Irr.HasMatrixCoefficientsInLp (σ : Irr x n) (S : Set ℝ) : Prop := ∃ B : σ.V →ₗ[ℂ] σ.V →ₗ⋆[ℂ] ℂ,
  (∀ g a b, B (σ.π g a) (σ.π g b) = B a b) ∧ (∀ a b, B a b = star (B b a)) ∧ (∀ a, a ≠ 0 → 0 < (B a a).re) ∧
  ∀ ν : Measure (GeneralLinearGroup.det : x.G n →* x.Kˣ).ker, ν.IsHaarMeasure → ∀ p ∈ S, ∀ a b,
    MemLp (fun h => B (σ.π h.1 a) b) (ENNReal.ofReal p) ν
def Discrete (r : Rec) : Prop := ∀ x n (σ : Irr x n), 0 < n → (σ.HasMatrixCoefficientsInLp {2} ↔ (r x n σ).IsEssentiallyDiscreteParameter 0)
def Tempered (r : Rec) : Prop := ∀ x n (σ : Irr x n), σ.HasMatrixCoefficientsInLp (Set.Ioi 2) ↔ (r x n σ).IsTemperedParameter
def Harmonic : Prop := ∀ a ε r, IsLocalLanglandsData a ε r → Discrete r ∧ Tempered r
end LocalCorrespondence
end
