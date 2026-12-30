import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.UnitsAwayFromPoint
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section SdC
variable {B L : Type} [NormedField B] [Field L] [Algebra B L]
  (Ow : Submodule B L) (s : L → PowerSeries B) (t : L) (V : B → HPlace B L)

def IsLocalSeriesExpansion : Prop :=
  (1 : L) ∈ Ow ∧ s 1 = 1 ∧ t ∈ Ow ∧ s t = PowerSeries.X ∧
  (∀ h ∈ Ow, ∀ h' ∈ Ow, h * h' ∈ Ow ∧ s (h + h') = s h + s h' ∧ s (h * h') = s h * s h') ∧
  (∀ (c : B), ∀ h ∈ Ow, s (c • h) = c • s h) ∧
  (∀ h ∈ Ow, ∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n (s h)‖ ≤ C) ∧
  (∀ z : B, ‖z‖ < 1 → IsUnif (V z) (t - algebraMap B L z)) ∧
  ∀ h ∈ Ow, ∀ z : B, ‖z‖ < 1 → ∀ (n : ℕ) (g : ℕ → B), (∃ C : ℝ, ∀ m, ‖g m‖ ≤ C) →
      s h = (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ n * PowerSeries.mk g →
      (V z).1.valuation h ≤ (V z).1.valuation (t - algebraMap B L z) ^ n

variable {Ow s t V}

theorem series_parameter_sub_const (hH : IsLocalSeriesExpansion Ow s t V) (z : B) : t - algebraMap B L z ∈ Ow ∧
    s (t - algebraMap B L z) = PowerSeries.X - algebraMap B (PowerSeries B) z := by
  obtain ⟨h1, hs1, ht, hst, hmul, hsm, -⟩ := hH
  have e : t - algebraMap B L z = t + (-z) • (1 : L) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_smul, sub_eq_add_neg]
  have hm : (-z) • (1 : L) ∈ Ow := Ow.smul_mem _ h1
  rw [e]
  refine ⟨Ow.add_mem ht hm, ?_⟩
  rw [(hmul _ ht _ hm).2.1, hsm _ _ h1, hs1, hst, Algebra.algebraMap_eq_smul_one, neg_smul, sub_eq_add_neg]

theorem series_pow₂ (hH : IsLocalSeriesExpansion Ow s t V) {h : L} (hh : h ∈ Ow) (n : ℕ) : h ^ n ∈ Ow ∧ s (h ^ n) = s h ^ n := by
  obtain ⟨h1, hs1, -, -, hmul, -⟩ := hH
  induction n with
  | zero => simpa using And.intro h1 hs1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ⟨(hmul _ ih.1 _ hh).1, by rw [(hmul _ ih.1 _ hh).2.2, ih.2]⟩

theorem series_prod_linear_pow (hH : IsLocalSeriesExpansion Ow s t V) (T : Finset B) (kk : B → ℕ) :
    (∏ z ∈ T, (t - algebraMap B L z) ^ kk z) ∈ Ow ∧
      s (∏ z ∈ T, (t - algebraMap B L z) ^ kk z) = ∏ z ∈ T, (PowerSeries.X - algebraMap B (PowerSeries B) z) ^ kk z := by
  induction T using Finset.induction_on with
  | empty => simpa using And.intro hH.1 hH.2.1
  | @insert z T hz ih =>
    rw [Finset.prod_insert hz, Finset.prod_insert hz]
    have hpi := series_parameter_sub_const hH z
    have hp := series_pow₂ hH hpi.1 (kk z)
    have hm := hH.2.2.2.2.1 _ hp.1 _ ih.1
    exact ⟨hm.1, by rw [hm.2.2, hp.2, hpi.2, ih.2]⟩
end SdC
end PadicSections.G.LocalCurveModels
