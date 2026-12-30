import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunction.UnitAndRootStatements
noncomputable section
open Classical Filter PowerSeries
namespace PadicSections.G.LocalCurveModels

section A
variable {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr 0 S K)

def PowerSeriesDiscCoeffs (φ : PowerSeries S) : LaurentCoefficientFamily 0 S := fun _ i => if 0 ≤ i then coeff i.toNat φ else 0

def HasBoundedCoeffs (φ : PowerSeries S) : Prop := ∃ M : ℝ, ∀ n, ‖coeff n φ‖ ≤ M

def LaurentOfPowerSeries (φ : PowerSeries S) : K := L.of (PowerSeriesDiscCoeffs φ)

theorem coeff_laurentOfPowerSeries {φ : PowerSeries S} (h : HasBoundedCoeffs φ) : L.co (LaurentOfPowerSeries L φ) = PowerSeriesDiscCoeffs φ := by
  obtain ⟨M, hM⟩ := h
  have hex : ∃ x, L.co x = PowerSeriesDiscCoeffs φ := by
    refine (L.rg _).2 ⟨⟨max M 0, fun j i => ?_⟩, fun j => ?_⟩
    · unfold PowerSeriesDiscCoeffs; split_ifs
      · exact (hM _).trans (le_max_left _ _)
      · simp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_lt_atBot (0 : ℤ)] with i hi
      simp [PowerSeriesDiscCoeffs, not_le.2 hi]
  exact epsilon_spec hex

theorem ext_of_coeff_eq {x y : K} (h : L.co x = L.co y) : x = y := by
  have : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 (fun j i => by simp [map_sub, h])
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

def PowerSeriesOfLaurent (x : K) : PowerSeries S := mk fun n => L.co x 0 n

theorem hasBoundedCoeffs_powerSeriesOfLaurent (x : K) : HasBoundedCoeffs (PowerSeriesOfLaurent L x) :=
  ⟨‖x‖, fun n => by rw [PowerSeriesOfLaurent, coeff_mk]; exact (L.nr x ‖x‖ (norm_nonneg _)).1 le_rfl 0 _⟩

theorem laurentOfPowerSeries_powerSeriesOfLaurent {x : K} (hx : HasNoPolarPart L x) : LaurentOfPowerSeries L (PowerSeriesOfLaurent L x) = x := by
  apply ext_of_coeff_eq L
  rw [coeff_laurentOfPowerSeries L (hasBoundedCoeffs_powerSeriesOfLaurent L x)]
  funext j i
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
  unfold PowerSeriesDiscCoeffs PowerSeriesOfLaurent
  split_ifs with hi
  · rw [coeff_mk, Int.toNat_of_nonneg hi]
  · exact (hx i (not_le.1 hi)).symm

theorem hasNoPolarPart_laurentOfPowerSeries (φ : PowerSeries S) (h : HasBoundedCoeffs φ) : HasNoPolarPart L (LaurentOfPowerSeries L φ) := by
  intro n hn
  rw [coeff_laurentOfPowerSeries L h]; simp [PowerSeriesDiscCoeffs, not_le.2 hn]

theorem norm_laurentOfPowerSeries_le (φ : PowerSeries S) (h : HasBoundedCoeffs φ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : ∀ n, ‖coeff n φ‖ ≤ ρ) : ‖LaurentOfPowerSeries L φ‖ ≤ ρ := by
  refine (L.nr _ ρ hρ).2 (fun j i => ?_)
  rw [coeff_laurentOfPowerSeries L h]; unfold PowerSeriesDiscCoeffs; split_ifs
  · exact hb _
  · simpa using hρ

end A
end PadicSections.G.LocalCurveModels
