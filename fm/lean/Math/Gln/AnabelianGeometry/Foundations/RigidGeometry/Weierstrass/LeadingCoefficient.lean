import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.MonicDivision
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.LeadingTerm
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.InverseSeries
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime]

theorem tendsto_coeff_mul_zero {f g : PowerSeries ℂ_[l]} (hf : Tendsto (fun n => PowerSeries.coeff n f) atTop (nhds 0))
    (hg : Tendsto (fun n => PowerSeries.coeff n g) atTop (nhds 0)) :
    Tendsto (fun n => PowerSeries.coeff n (f * g)) atTop (nhds 0) := by
  have hf' : PowerSeries.IsRestricted 1 f := (PowerSeries.isRestricted_iff' 1 f).2
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hf))
  have hg' : PowerSeries.IsRestricted 1 g := (PowerSeries.isRestricted_iff' 1 g).2
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hg))
  have := (PowerSeries.isRestricted_iff' 1 (f * g)).1 (PowerSeries.isRestricted.mul 1 hf' hg')
  simp only [one_pow, mul_one] at this
  exact tendsto_zero_iff_norm_tendsto_zero.2 this

theorem coeff_mul_mem_field (k : FinitePadicSubfield l) {f g : PowerSeries ℂ_[l]} (hf : ∀ n, PowerSeries.coeff n f ∈ k.1)
    (hg : ∀ n, PowerSeries.coeff n g ∈ k.1) (n : ℕ) : PowerSeries.coeff n (f * g) ∈ k.1 := by
  rw [PowerSeries.coeff_mul]
  exact sum_mem (fun p _ => k.1.mul_mem (hf _) (hg _))

theorem norm_coeff_mul_le₂ {f g : PowerSeries ℂ_[l]} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ A) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ B) (n : ℕ) :
    ‖PowerSeries.coeff n (f * g)‖ ≤ A * B := by
  rw [PowerSeries.coeff_mul]
  exact ultrametric_norm_sum_le_of_forall_le _ _ _ (mul_nonneg hA hB) (fun p _ => by
    rw [norm_mul]; exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hA)

theorem exists_last_max_norm_of_tendsto_zero (f : ℕ → ℂ_[l]) (hf0 : Tendsto f atTop (nhds 0)) (hne : ∃ n, f n ≠ 0) :
    ∃ d, f d ≠ 0 ∧ (∀ n, ‖f n‖ ≤ ‖f d‖) ∧ ∀ n, d < n → ‖f n‖ < ‖f d‖ := by
  obtain ⟨n1, hn1⟩ := hne
  have hc : 0 < ‖f n1‖ := norm_pos_iff.2 hn1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hf0 _ hc
  set S := Finset.range (max N (n1 + 1)) with hS
  have hn1S : n1 ∈ S := Finset.mem_range.2 (by omega)
  obtain ⟨x, hxS, hx⟩ := Finset.exists_max_image S (fun n => ‖f n‖) ⟨n1, hn1S⟩
  have hout : ∀ n, n ∉ S → ‖f n‖ < ‖f n1‖ := fun n hn => by
    have := hN n (by rw [hS, Finset.mem_range] at hn; omega)
    rwa [dist_zero_right] at this
  have hle : ∀ n, ‖f n‖ ≤ ‖f x‖ := fun n => by
    by_cases hn : n ∈ S
    · exact hx n hn
    · exact ((hout n hn).le).trans (hx n1 hn1S)
  set T := S.filter (fun n => ‖f n‖ = ‖f x‖) with hT
  have hTne : T.Nonempty := ⟨x, Finset.mem_filter.2 ⟨hxS, rfl⟩⟩
  set d := T.max' hTne with hd
  have hdT := Finset.max'_mem T hTne
  rw [← hd] at hdT
  have hdx : ‖f d‖ = ‖f x‖ := (Finset.mem_filter.1 hdT).2
  have hpos : 0 < ‖f x‖ := lt_of_lt_of_le hc (hx n1 hn1S)
  refine ⟨d, fun h => by rw [h, norm_zero] at hdx; linarith, fun n => hdx ▸ hle n, fun n hn => ?_⟩
  rw [hdx]
  by_cases hnS : n ∈ S
  · refine lt_of_le_of_ne (hle n) (fun h => ?_)
    have : n ∈ T := Finset.mem_filter.2 ⟨hnS, h⟩
    have := Finset.le_max' T n this
    rw [← hd] at this
    omega
  · exact lt_of_lt_of_le (hout n hnS) (hx n1 hn1S)
end
end PadicSections.G.LocalCurveModels
