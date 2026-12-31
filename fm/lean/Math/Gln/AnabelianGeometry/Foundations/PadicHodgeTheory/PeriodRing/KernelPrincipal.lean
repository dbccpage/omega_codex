import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.TeichmullerNormBound
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

section S8
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem exists_norm_mul_norm_uniformizer_pow_le_one (D : BmaxPeriodRing O sh k ϖ q R) (c : k.1) : ∃ m : ℕ, ‖(c : ℂ_[l])‖ * ‖(ϖ : ℂ_[l])‖ ^ m ≤ 1 := by
  have hv := norm_uniformizer_pos_and_lt_one D
  by_cases hc : (c : ℂ_[l]) = 0
  · exact ⟨0, by simp [hc]⟩
  have hc0 : 0 < ‖(c : ℂ_[l])‖ := norm_pos_iff.2 hc
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hc0) hv.2
  refine ⟨m, ?_⟩
  have := mul_lt_mul_of_pos_left hm hc0
  rw [mul_inv_cancel₀ hc0.ne'] at this; exact this.le

theorem theta_kernel_generator_eq_zero (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O) (ht : sh t = ϖ) (X : R)
    (hX : D.al ϖ * X = D.al ϖ - te t) : θ X = 0 := by
  have hv := norm_uniformizer_pos_and_lt_one D
  have hϖ0 : (ϖ : ℂ_[l]) ≠ 0 := norm_pos_iff.1 hv.1
  have h := congrArg θ hX
  rw [map_mul, map_sub, hB.2.1, (hB.1 t).2, ht, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_left hϖ0

theorem theta_eq_zero_iff_generator_dvd (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O) (ht : sh t = ϖ) (X : R)
    (hX : D.al ϖ * X = D.al ϖ - te t) (hXn : ∀ y : R, ‖X * y‖ = ‖y‖) : ∀ y : R, θ y = 0 ↔ X ∣ y := by
  have := D.uf.2.2.2
  have := D.uf.2.2.1
  have hv := norm_uniformizer_pos_and_lt_one D
  have hϖ0 : ϖ ≠ 0 := D.uf.1.1
  have hθX := theta_kernel_generator_eq_zero D te θ hB t ht X hX
  intro y
  constructor
  swap
  · rintro ⟨z, rfl⟩; rw [map_mul, hθX, zero_mul]
  intro hy
  have hiso : Isometry fun u : R => X * u :=
    Isometry.of_dist_eq fun u v => by rw [dist_eq_norm, dist_eq_norm, ← mul_sub, hXn]
  have hcl : IsClosed (Set.range fun u : R => X * u) := hiso.isUniformInducing.isComplete_range.isClosed
  suffices hm : y ∈ closure (Set.range fun u : R => X * u) by
    rw [hcl.closure_eq] at hm
    obtain ⟨z, hz⟩ := hm
    exact ⟨z, hz.symm⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hv.2
  obtain ⟨a, ha, c, hac⟩ := (D.nr y).2.2 (‖(ϖ : ℂ_[l])‖ ^ n) (pow_pos hv.1 n)
  set w := D.al c * a with hw
  have hθw : ‖θ w‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ n := by
    have : θ w = -θ (y - w) := by rw [map_sub, hy]; ring
    rw [this, norm_neg]; exact (hB.2.2 _).trans hac
  obtain ⟨b, hb⟩ := sharp_surjective_of_bmaxPeriodRing D (θ w)
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  have hbO : b ∈ O := by
    rw [T.mem, hb]; exact hθw.trans (pow_le_one₀ hv.1.le hv.2.le)
  have hteb := norm_teichmuller_le_pow D te θ hB t ht n ⟨b, hbO⟩ (by simpa [hb] using hθw)
  set w' := w - ((te ⟨b, hbO⟩ : D.A) : R) with hw'
  have hθw' : θ w' = 0 := by rw [hw', map_sub, (hB.1 _).2]; simp [hb]
  have hdist : ‖y - w'‖ < ε := by
    have e : y - w' = (y - w) + ((te ⟨b, hbO⟩ : D.A) : R) := by rw [hw']; ring
    rw [e]
    exact lt_of_le_of_lt ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hac hteb)) hn
  refine ⟨w', ?_, by rw [dist_eq_norm]; exact hdist⟩
  obtain ⟨m, hm⟩ := exists_norm_mul_norm_uniformizer_pow_le_one D c
  have hpm : ‖((ϖ ^ m : k.1) : ℂ_[l])‖ ≤ 1 := by simp [pow_le_one₀ hv.1.le hv.2.le]
  have hcm : ‖((c * ϖ ^ m : k.1) : ℂ_[l])‖ ≤ 1 := by simpa using hm
  obtain ⟨hA1, -⟩ := D.cst _ hpm
  obtain ⟨hA2, -⟩ := D.cst _ hcm
  let a'' : D.A := ⟨D.al (c * ϖ ^ m), hA2⟩ * ⟨a, ha⟩ - ⟨D.al (ϖ ^ m), hA1⟩ * te ⟨b, hbO⟩
  have ha'' : (a'' : R) = D.al (ϖ ^ m) * w' := by
    simp only [a'', AddSubgroupClass.coe_sub, MulMemClass.coe_mul, hw', hw, map_mul]; ring
  have hθa'' : θ (a'' : R) = 0 := by rw [ha'', map_mul, hθw', mul_zero]
  obtain ⟨s, hs⟩ := exists_eq_uniformizer_sub_teichmuller_mul D te θ hB t ht a'' hθa''
  have hsR : (a'' : R) = D.al ϖ * X * s := by
    rw [hs, MulMemClass.coe_mul, AddSubgroupClass.coe_sub, hX]; rfl
  have hinv : D.al ((ϖ ^ m)⁻¹) * D.al (ϖ ^ m) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), map_one]
  refine ⟨D.al ((ϖ ^ m)⁻¹) * D.al ϖ * s, ?_⟩
  show X * (D.al ((ϖ ^ m)⁻¹) * D.al ϖ * s) = w'
  calc X * (D.al ((ϖ ^ m)⁻¹) * D.al ϖ * s) = D.al ((ϖ ^ m)⁻¹) * (D.al ϖ * X * s) := by ring
    _ = D.al ((ϖ ^ m)⁻¹) * (D.al (ϖ ^ m) * w') := by rw [← hsR, ha'']
    _ = w' := by rw [← mul_assoc, hinv, one_mul]

end S8
end PadicSections.G.HilbertFormsHodgeTate
