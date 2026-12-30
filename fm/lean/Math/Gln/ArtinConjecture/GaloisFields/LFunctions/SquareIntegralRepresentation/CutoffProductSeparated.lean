import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.BoundedContinuousFactors
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false
variable {B : Base}

def lengthCutoffWeight (Y : ℝ) (μ : B.P →₀ ℕ) : ℂ := (η₀ (Real.log (len μ / Y)) : ℂ) / fact μ

theorem numReg_eq (Y : ℝ) (SY : Finset (B.P →₀ ℕ)) (hSY : ∀ μ ∉ SY, η₀ (Real.log (len μ / Y)) = 0)
    (a a' : B.P → ℂ) : numReg a (st a') Y = ∑ μ ∈ SY, lengthCutoffWeight Y μ * mono a μ * conj (mono a' μ) := by
  unfold numReg lengthTruncatedExponential
  rw [finsum_eq_sum_of_support_subset _ (s := SY)]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    have : pw a (st a') = fun p => a p * conj (a' p) := by
      funext p; unfold pw st; rw [bar_bar]
    rw [this, mono_mul, mono_conj]; unfold lengthCutoffWeight; ring
  · intro μ hμ
    by_contra h
    apply hμ
    show (η₀ (Real.log (len μ / Y)) : ℂ) * mono (pw a (st a')) μ / fact μ = 0
    rw [hSY μ h]; simp

abbrev I4 (P : Places) := (P.P →₀ ℕ) × (P.P →₀ ℕ) × (P.P →₀ ℕ) × (P.P →₀ ℕ)

def dF (SY : Finset (B.P →₀ ℕ)) : Finset (I4 B.toPlaces) := SY ×ˢ SY ×ˢ SY ×ˢ SY
def fourfoldCutoffWeight (Y : ℝ) (e : I4 B.toPlaces) : ℂ := lengthCutoffWeight Y e.1 * lengthCutoffWeight Y e.2.1 * lengthCutoffWeight Y e.2.2.1 * lengthCutoffWeight Y e.2.2.2
def dS₁ (e : I4 B.toPlaces) : Shape B.toPlaces := (0, e.2.2.2 + e.2.2.1, e.2.1 + e.1)
def dS₂ (e : I4 B.toPlaces) : Shape B.toPlaces := (0, e.2.2.2 + e.2.1, e.2.2.1 + e.1)

theorem sum_mul_sum_mul_sum_mul_sum {α : Type} (f g h k : α → ℂ) (s : Finset α) :
    (∑ a ∈ s, f a) * (∑ b ∈ s, g b) * (∑ c ∈ s, h c) * (∑ d ∈ s, k d) =
      ∑ d ∈ s, ∑ c ∈ s, ∑ b ∈ s, ∑ a ∈ s, f a * g b * h c * k d := by
  simp only [Finset.sum_mul, Finset.mul_sum]

theorem mon_zero_first (A Aφ Aψ : B.P → ℂ) (x y : B.P →₀ ℕ) : mon A Aφ Aψ (0, x, y) = mono Aφ x * mono Aψ y := by
  unfold mon; simp only [mono_zero, one_mul]

theorem flatPairing_sep (Y : ℝ) (SY : Finset (B.P →₀ ℕ)) (hSY : ∀ μ ∉ SY, η₀ (Real.log (len μ / Y)) = 0)
    (A Aφ Aψ A' Aφ' Aψ' : B.P → ℂ) :
    numReg Aφ (st Aφ') Y * numReg Aφ (st Aψ') Y * numReg Aψ (st Aφ') Y * numReg Aψ (st Aψ') Y =
      separatedWeight (dF SY) (fourfoldCutoffWeight Y) dS₁ dS₂ A Aφ Aψ A' Aφ' Aψ' := by
  rw [numReg_eq Y SY hSY, numReg_eq Y SY hSY, numReg_eq Y SY hSY, numReg_eq Y SY hSY]
  unfold separatedWeight dF
  rw [sum_mul_sum_mul_sum_mul_sum]
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun e _ => ?_
  simp only [fourfoldCutoffWeight, dS₁, dS₂, mon_zero_first, mono_add, map_mul]
  ring

end ArtinGaloisProofs.A6Flat
