import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreExpansion.Coordinates
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

section G0M
variable {R : Type} [CommRing R]

def IsEvenLaurentSeries (f : LaurentSeries R) : Prop := ∀ n : ℤ, Odd n → f.coeff n = 0
def IsOddLaurentSeries (f : LaurentSeries R) : Prop := ∀ n : ℤ, Even n → f.coeff n = 0

theorem finsum_int_eq_zero_of_forall {f : ℤ → R} (h : ∀ i, f i = 0) : ∑ᶠ i, f i = 0 := by
  rw [show f = fun _ => 0 from funext h]; exact finsum_zero

theorem isEvenLaurent_mul {f g : LaurentSeries R} (hf : IsEvenLaurentSeries f) (hg : IsEvenLaurentSeries g) : IsEvenLaurentSeries (f * g) := by
  intro n hn
  rw [laurent_coeff_mul_eq_finsum]
  refine finsum_int_eq_zero_of_forall fun i => ?_
  rcases Int.even_or_odd i with h | h
  · rw [hg _ (hn.sub_even h), mul_zero]
  · rw [hf _ h, zero_mul]

theorem isEvenLaurent_odd_mul_odd {f g : LaurentSeries R} (hf : IsOddLaurentSeries f) (hg : IsOddLaurentSeries g) : IsEvenLaurentSeries (f * g) := by
  intro n hn
  rw [laurent_coeff_mul_eq_finsum]
  refine finsum_int_eq_zero_of_forall fun i => ?_
  rcases Int.even_or_odd i with h | h
  · rw [hf _ h, zero_mul]
  · rw [hg _ (hn.sub_odd h), mul_zero]

theorem isOddLaurent_even_mul_odd {f g : LaurentSeries R} (hf : IsEvenLaurentSeries f) (hg : IsOddLaurentSeries g) : IsOddLaurentSeries (f * g) := by
  intro n hn
  rw [laurent_coeff_mul_eq_finsum]
  refine finsum_int_eq_zero_of_forall fun i => ?_
  rcases Int.even_or_odd i with h | h
  · rw [hg _ (hn.sub h), mul_zero]
  · rw [hf _ h, zero_mul]

theorem isOddLaurent_odd_mul_even {f g : LaurentSeries R} (hf : IsOddLaurentSeries f) (hg : IsEvenLaurentSeries g) : IsOddLaurentSeries (f * g) := by
  rw [mul_comm]; exact isOddLaurent_even_mul_odd hg hf

theorem isEvenLaurent_add {f g : LaurentSeries R} (hf : IsEvenLaurentSeries f) (hg : IsEvenLaurentSeries g) : IsEvenLaurentSeries (f + g) :=
  fun n hn => by rw [HahnSeries.coeff_add, hf n hn, hg n hn, add_zero]

theorem isOddLaurent_add {f g : LaurentSeries R} (hf : IsOddLaurentSeries f) (hg : IsOddLaurentSeries g) : IsOddLaurentSeries (f + g) :=
  fun n hn => by rw [HahnSeries.coeff_add, hf n hn, hg n hn, add_zero]

theorem isEvenLaurent_algebraMap (r : R) : IsEvenLaurentSeries (algebraMap R (LaurentSeries R) r) := fun n hn => by
  rw [laurent_algebraMap_eq_C, laurent_C_eq_single, HahnSeries.coeff_single, if_neg (by rintro rfl; exact Int.not_odd_zero hn)]

theorem isEvenLaurent_pow {f : LaurentSeries R} (hf : IsEvenLaurentSeries f) (k : ℕ) : IsEvenLaurentSeries (f ^ k) := by
  induction k with
  | zero => rw [pow_zero, ← map_one (algebraMap R (LaurentSeries R))]; exact isEvenLaurent_algebraMap 1
  | succ k ih => rw [pow_succ]; exact isEvenLaurent_mul ih hf

theorem isEvenLaurent_aeval {f : LaurentSeries R} (hf : IsEvenLaurentSeries f) (P : Polynomial R) :
    IsEvenLaurentSeries (Polynomial.aeval f P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact isEvenLaurent_add hp hq
  | monomial n a => rw [Polynomial.aeval_monomial]; exact isEvenLaurent_mul (isEvenLaurent_algebraMap a) (isEvenLaurent_pow hf n)

theorem isOddLaurent_derivation_of_even {f : LaurentSeries R} (hf : IsEvenLaurentSeries f) : IsOddLaurentSeries (LaurentSeriesDerivation f) := fun n hn => by
  rw [laurentSeriesDerivation_apply, laurent_coeff_derivative₂, hf _ (hn.add_one), mul_zero]

theorem isEvenLaurent_derivation_of_odd {f : LaurentSeries R} (hf : IsOddLaurentSeries f) : IsEvenLaurentSeries (LaurentSeriesDerivation f) := fun n hn => by
  rw [laurentSeriesDerivation_apply, laurent_coeff_derivative₂, hf _ (hn.add_one), mul_zero]

theorem residue_eq_zero_of_isEvenLaurent {f : LaurentSeries R} (hf : IsEvenLaurentSeries f) : f.coeff (-1) = 0 := hf _ (by decide)

variable (c : R)

def LegendreCoordinateRing : Subalgebra R (LaurentSeries R) := Algebra.adjoin R {LegendreXSeries c, LegendreYSeries c}

def LegendreCubic : Polynomial R := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C c)

theorem legendreY_sq_eq_aeval_cubic : LegendreYSeries c ^ 2 = Polynomial.aeval (LegendreXSeries c) (LegendreCubic c) := by
  rw [legendreSeries_equation, LegendreCubic]
  simp [laurent_algebraMap_eq_C]

theorem legendreX_mem_coordinateRing : LegendreXSeries c ∈ LegendreCoordinateRing c := Algebra.subset_adjoin (by simp)
theorem legendreY_mem_coordinateRing : LegendreYSeries c ∈ LegendreCoordinateRing c := Algebra.subset_adjoin (by simp)

theorem aeval_legendreX_mem_coordinateRing (P : Polynomial R) : Polynomial.aeval (LegendreXSeries c) P ∈ LegendreCoordinateRing c := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (legendreX_mem_coordinateRing c) n)

theorem exists_normalForm_of_mem_coordinateRing {g : LaurentSeries R} (hg : g ∈ LegendreCoordinateRing c) :
    ∃ P Q : Polynomial R, g = Polynomial.aeval (LegendreXSeries c) P + Polynomial.aeval (LegendreXSeries c) Q * LegendreYSeries c := by
  induction hg using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl
    · exact ⟨Polynomial.X, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨Polynomial.C r, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨P₁, Q₁, rfl⟩ := ha
    obtain ⟨P₂, Q₂, rfl⟩ := hb
    exact ⟨P₁ + P₂, Q₁ + Q₂, by simp only [map_add]; ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P₁, Q₁, rfl⟩ := ha
    obtain ⟨P₂, Q₂, rfl⟩ := hb
    refine ⟨P₁ * P₂ + Q₁ * Q₂ * LegendreCubic c, P₁ * Q₂ + P₂ * Q₁, ?_⟩
    simp only [map_add, map_mul]
    linear_combination (Polynomial.aeval (LegendreXSeries c) Q₁ * Polynomial.aeval (LegendreXSeries c) Q₂) * legendreY_sq_eq_aeval_cubic c

end G0M
end PadicSections.G.LocalCurveModels
