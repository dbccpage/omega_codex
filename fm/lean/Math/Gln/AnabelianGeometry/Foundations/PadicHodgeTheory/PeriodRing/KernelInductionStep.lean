import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.KernelGeneratorNorm
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

section S5
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem periodRing_norm_add_eq_of_norm_lt (D : BmaxPeriodRing O sh k ϖ q R) (u v : R) (h : ‖v‖ < ‖u‖) : ‖u + v‖ = ‖u‖ := by
  have := D.uf.2.2.2
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max u v).trans (max_le le_rfl h.le)
  · have h1 := IsUltrametricDist.norm_add_le_max (u + v) (-v)
    rw [add_neg_cancel_right, norm_neg] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · linarith

theorem norm_kernel_generator_mul (te : O →* D.A) (t : O) (X : R) (hX : D.al ϖ * X = D.al ϖ - te t)
    (hxi : ∀ a : D.A, ‖(((PeriodRingUniformizer D - te t) * a : D.A) : R)‖ = ‖(ϖ : ℂ_[l])‖ * ‖(a : R)‖) :
    ∀ y : R, ‖X * y‖ = ‖y‖ := by
  have := D.uf.2.2.2
  have hv := norm_uniformizer_pos_and_lt_one D
  have hA : ∀ a : D.A, ‖X * a‖ = ‖(a : R)‖ := by
    intro a
    have h1 : ‖D.al ϖ * (X * a)‖ = ‖(ϖ : ℂ_[l])‖ * ‖X * a‖ := norm_scalar_mul_periodRing D ϖ _
    have h2 : D.al ϖ * (X * a) = (((PeriodRingUniformizer D - te t) * a : D.A) : R) := by
      rw [← mul_assoc, hX]; simp [PeriodRingUniformizer]
    rw [h2, hxi] at h1
    exact (mul_left_cancel₀ hv.1.ne' h1).symm
  have hw : ∀ (c : k.1) (a : D.A), ‖X * (D.al c * a)‖ = ‖D.al c * a‖ := by
    intro c a
    rw [mul_left_comm, norm_scalar_mul_periodRing, norm_scalar_mul_periodRing, hA]
  intro y
  by_cases hy : y = 0
  · simp [hy]
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hXn := norm_nonneg X
  set ε := ‖y‖ / (‖X‖ + 2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < ‖y‖ := by rw [hε, div_lt_iff₀ (by positivity)]; nlinarith
  have hε2 : ‖X‖ * ε < ‖y‖ := by
    rw [hε, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨a, ha, c, hac⟩ := (D.nr y).2.2 ε hε0
  set w := D.al c * a with hwdef
  have hyw : y = w + (y - w) := by ring
  have hnw : ‖w‖ = ‖y‖ := by
    have := periodRing_norm_add_eq_of_norm_lt D w (y - w) ?_
    · rw [← hyw] at this; exact this.symm
    · have h3 : ‖y‖ ≤ max ‖w‖ ‖y - w‖ := by
        conv_lhs => rw [hyw]
        exact IsUltrametricDist.norm_add_le_max _ _
      rcases le_max_iff.1 h3 with h4 | h4 <;> linarith
  have hXw : ‖X * w‖ = ‖y‖ := by rw [hwdef, hw c ⟨a, ha⟩, ← hwdef, hnw]
  have hsmall : ‖X * (y - w)‖ < ‖X * w‖ := by
    rw [hXw]
    calc ‖X * (y - w)‖ ≤ ‖X‖ * ‖y - w‖ := norm_mul_le _ _
      _ ≤ ‖X‖ * ε := mul_le_mul_of_nonneg_left hac hXn
      _ < ‖y‖ := hε2
  have := periodRing_norm_add_eq_of_norm_lt D (X * w) (X * (y - w)) hsmall
  rw [← mul_add, ← hyw, hXw] at this
  exact this

end S5

section S6
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem ker_theta_division_step (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O) (ht : sh t = ϖ)
    (a : D.A) (ha : θ a = 0) : ∃ x a' : D.A, a = -(PeriodRingUniformizer D - te t) * x + PeriodRingUniformizer D * a' ∧ θ a' = 0 := by
  have hv := norm_uniformizer_pos_and_lt_one D
  have hteP : ∀ b, D.pr (te b) = b := fun b => (hB.1 b).1
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  have hsht : ‖sh (t : B)‖ = ‖(ϖ : ℂ_[l])‖ := by rw [ht]
  have ht0 : (t : B) ≠ 0 := by
    intro h; rw [h, map_zero, norm_zero] at hsht; linarith [hv.1]
  have hϖ0 : (ϖ : ℂ_[l]) ≠ 0 := norm_pos_iff.1 hv.1
  obtain ⟨a1, ha1⟩ := periodRingUniformizer_dvd_of_pr_eq_zero D (a - te (D.pr a)) (by rw [map_sub, hteP, sub_self])
  have hθa : θ a = sh (D.pr a) + ϖ * θ a1 := by
    have : (a : R) = te (D.pr a) + D.al ϖ * a1 := by
      have := congrArg Subtype.val ha1
      rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at this
      simp only [PeriodRingUniformizer] at this
      rw [← this]; ring
    rw [this, map_add, map_mul, (hB.1 _).2, hB.2.1]
  have hb' : ‖sh (D.pr a)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
    have e : sh (D.pr a) = -(ϖ * θ a1) := by rw [ha] at hθa; linear_combination -hθa
    rw [e, norm_neg, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hB.2.2 _).trans (periodRing_norm_coe_le_one D a1))
  have hc : (D.pr a : B) / t ∈ O := by
    rw [T.mem, map_div₀, norm_div, hsht, div_le_one hv.1]; exact hb'
  have hpr : D.pr (a - te t * te ⟨_, hc⟩) = 0 := by
    rw [map_sub, map_mul, hteP, hteP]
    apply Subtype.ext
    simp [mul_div_cancel₀ _ ht0]
  obtain ⟨d, hd⟩ := periodRingUniformizer_dvd_of_pr_eq_zero D _ hpr
  set e := te ⟨_, hc⟩ with he
  have hae : a = -(PeriodRingUniformizer D - te t) * e + PeriodRingUniformizer D * (e + d) := by
    linear_combination hd
  refine ⟨e, e + d, hae, ?_⟩
  have hθξ : θ ((PeriodRingUniformizer D - te t : D.A) : R) = 0 := by
    rw [AddSubgroupClass.coe_sub, map_sub]; simp only [PeriodRingUniformizer]; rw [hB.2.1, (hB.1 t).2, ht, sub_self]
  have h2 := congrArg (fun z : D.A => θ (z : R)) hae
  simp only [AddMemClass.coe_add, MulMemClass.coe_mul, NegMemClass.coe_neg, map_add, map_mul, map_neg, hθξ, ha] at h2
  have h3 : θ (D.al ϖ) = ϖ := hB.2.1 ϖ
  simp only [PeriodRingUniformizer, h3] at h2
  have : (ϖ : ℂ_[l]) * θ ((e + d : D.A) : R) = 0 := by
    simp only [AddMemClass.coe_add, map_add]; linear_combination -h2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hϖ0
  · exact h

end S6
end PadicSections.G.HilbertFormsHodgeTate
