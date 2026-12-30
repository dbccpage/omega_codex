import Mathlib
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourPairFactorBound

def Dec (Ω : Set ℂ) (f : ℂ → ℂ) (z₀ r : ℂ) : Prop :=
  ∃ (G : ℂ → ℂ) (Z : Finset ℂ), AnalyticOnNhd ℂ G Ω ∧ ∀ z ∈ Ω, z ∉ Z → f z = G z + r / (z - z₀)

theorem decomposition_zero_of_analyticOnNhd {Ω : Set ℂ} {f N : ℂ → ℂ} (Z : Finset ℂ) (hN : AnalyticOnNhd ℂ N Ω)
    (h : ∀ z ∈ Ω, z ∉ Z → f z = N z) (z₀ : ℂ) : Dec Ω f z₀ 0 :=
  ⟨N, Z, hN, fun z hz hZ => by rw [h z hz hZ]; simp⟩

theorem analyticOnNhd_dslope_of_mem {Ω : Set ℂ} {N : ℂ → ℂ} {p : ℂ} (hN : AnalyticOnNhd ℂ N Ω) (hp : p ∈ Ω) :
    AnalyticOnNhd ℂ (dslope N p) Ω := by
  have hU : IsOpen {x | AnalyticAt ℂ N x} := isOpen_analyticAt ℂ N
  have hΩU : Ω ⊆ {x | AnalyticAt ℂ N x} := fun x hx => hN x hx
  have hd : DifferentiableOn ℂ N {x | AnalyticAt ℂ N x} :=
    fun x hx => (hx : AnalyticAt ℂ N x).differentiableAt.differentiableWithinAt
  have hd' : DifferentiableOn ℂ (dslope N p) {x | AnalyticAt ℂ N x} :=
    (differentiableOn_dslope (hU.mem_nhds (hΩU hp))).2 hd
  exact (hd'.analyticOnNhd hU).mono hΩU

theorem dec_pole {Ω : Set ℂ} {f N : ℂ → ℂ} {p : ℂ} (Z : Finset ℂ) (hN : AnalyticOnNhd ℂ N Ω) (hp : p ∈ Ω)
    (h : ∀ z ∈ Ω, z ∉ Z → f z = N z / (z - p)) : Dec Ω f p (N p) := by
  refine ⟨dslope N p, insert p Z, analyticOnNhd_dslope_of_mem hN hp, fun z hz hZ => ?_⟩
  rw [Finset.mem_insert, not_or] at hZ
  rw [h z hz hZ.2, dslope_of_ne _ hZ.1, slope_def_field]
  have : z - p ≠ 0 := sub_ne_zero.2 hZ.1
  field_simp
  ring

variable {Fm : Type} (DD : Fm → Fm → ℂ → ℂ)
def DLx (p q : Fm) (z : ℂ) : ℂ := if p = q then DD p q z * (z + 1) / z else DD p q z
def PP (l m : List (Fm × ℂ)) (w : ℂ) : ℂ :=
  (l.map fun a => (m.map fun b => DLx DD a.1 b.1 (w + a.2 + b.2)).prod).prod

theorem dec_one {Ω : Set ℂ} {f R : ℂ → ℂ} {q : Fm} {c : ℂ} (Z : Finset ℂ)
    (hD : AnalyticOnNhd ℂ (fun w => DD q q (w + c)) Ω) (hR : AnalyticOnNhd ℂ R Ω) (hp : -c ∈ Ω)
    (h : ∀ z ∈ Ω, z ∉ Z → f z = DLx DD q q (z + c) * R z) :
    Dec Ω f (-c) (DD q q 0 * R (-c)) := by
  have hN : AnalyticOnNhd ℂ (fun w => DD q q (w + c) * (w + c + 1) * R w) Ω := by
    intro x hx
    exact ((hD x hx).mul ((analyticAt_id.add analyticAt_const).add analyticAt_const)).mul (hR x hx)
  have := dec_pole (f := f) (insert (-c) Z) hN hp (fun z hz hZ => by
    rw [Finset.mem_insert, not_or] at hZ
    rw [h z hz hZ.2]
    have h0 : z + c ≠ 0 := by intro h0; apply hZ.1; linear_combination h0
    rw [DLx, if_pos rfl, sub_neg_eq_add]; ring)
  simpa using this

theorem dec_two {Ω : Set ℂ} {f X Y : ℂ → ℂ} {p q : Fm} {c c' : ℂ} (Z : Finset ℂ)
    (hD : AnalyticOnNhd ℂ (fun w => DD p p (w + c)) Ω) (hD' : AnalyticOnNhd ℂ (fun w => DD q q (w + c')) Ω)
    (hX : AnalyticOnNhd ℂ X Ω) (hY : AnalyticOnNhd ℂ Y Ω) (hp : -c ∈ Ω) (hp' : -c' ∈ Ω) (hY0 : Y (-c') = 0)
    (h : ∀ z ∈ Ω, z ∉ Z → f z = DLx DD p p (z + c) * DLx DD q q (z + c') * X z * Y z) :
    Dec Ω f (-c) (DD p p 0 * (DD q q (-c + c') * (-c + c' + 1) * dslope Y (-c') (-c) * X (-c))) := by
  have hR : AnalyticOnNhd ℂ (fun w => DD q q (w + c') * (w + c' + 1) * dslope Y (-c') w * X w) Ω := by
    intro x hx
    exact (((hD' x hx).mul ((analyticAt_id.add analyticAt_const).add analyticAt_const)).mul
      (analyticOnNhd_dslope_of_mem hY hp' x hx)).mul (hX x hx)
  refine dec_one DD (f := f) (R := fun w => DD q q (w + c') * (w + c' + 1) * dslope Y (-c') w * X w)
    (insert (-c') Z) hD hR hp (fun z hz hZ => ?_)
  rw [Finset.mem_insert, not_or] at hZ
  rw [h z hz hZ.2]
  have h0 : z + c' ≠ 0 := by intro h0; apply hZ.1; linear_combination h0
  have hs := sub_smul_dslope Y (-c') z
  rw [hY0, sub_zero, smul_eq_mul, sub_neg_eq_add] at hs
  rw [DLx, if_pos rfl, DLx, if_pos rfl]
  rw [← hs]
  field_simp

theorem norm_mul_dslope_le_two_mul {Y : ℂ → ℂ} {p₁ p₂ : ℂ} {β : ℝ} (hβ : 0 ≤ β) (h0 : Y p₂ = 0)
    (hloc : ∀ᶠ w in 𝓝 p₂, ‖Y w‖ ≤ β * ‖w - p₂‖) (h1 : ‖Y p₁‖ ≤ β * min 1 ‖p₁ - p₂‖) :
    ‖(p₁ - p₂ + 1) * dslope Y p₂ p₁‖ ≤ 2 * β := by
  by_cases hp : p₁ = p₂
  · subst hp
    rw [dslope_same, sub_self, zero_add, one_mul]
    have : ‖deriv Y p₁‖ ≤ β := norm_deriv_le_of_lip' hβ (by simpa [h0] using hloc)
    linarith
  · rw [dslope_of_ne _ hp, slope_def_field, h0, sub_zero, norm_mul, norm_div]
    have hd : 0 < ‖p₁ - p₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    have hn : ‖p₁ - p₂ + 1‖ ≤ ‖p₁ - p₂‖ + 1 := by simpa using norm_add_le (p₁ - p₂) 1
    have hq : ‖Y p₁‖ / ‖p₁ - p₂‖ ≤ β * min 1 ‖p₁ - p₂‖ / ‖p₁ - p₂‖ := div_le_div_of_nonneg_right h1 hd.le
    have key : (‖p₁ - p₂‖ + 1) * (β * min 1 ‖p₁ - p₂‖ / ‖p₁ - p₂‖) ≤ 2 * β := by
      rcases le_total 1 ‖p₁ - p₂‖ with h | h
      · rw [min_eq_left h, mul_div_assoc', div_le_iff₀ hd]; nlinarith
      · rw [min_eq_right h, mul_div_assoc, div_self hd.ne', mul_one]; nlinarith
    calc ‖p₁ - p₂ + 1‖ * (‖Y p₁‖ / ‖p₁ - p₂‖) ≤ (‖p₁ - p₂‖ + 1) * (β * min 1 ‖p₁ - p₂‖ / ‖p₁ - p₂‖) :=
          mul_le_mul hn hq (by positivity) (by positivity)
      _ ≤ 2 * β := key

end ArtinGaloisProofs.ContourPairFactorBound
