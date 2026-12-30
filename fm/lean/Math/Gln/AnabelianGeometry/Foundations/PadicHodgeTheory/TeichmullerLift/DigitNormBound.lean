import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.ReductionNorm
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3cB
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem norm_sharp_pr_al_eq_one (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (c : k.1) (hc : ‖(c : ℂ_[l])‖ = 1) :
    ∃ h : D.al c ∈ D.A, ‖sh (D.pr ⟨_, h⟩ : B)‖ = 1 := by
  obtain ⟨θ₀, T⟩ := D.uf.2.1
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hci : ‖((c⁻¹ : k.1) : ℂ_[l])‖ = 1 := by simp [norm_inv, hc]
  obtain ⟨h1, -⟩ := D.cst c hc.le
  obtain ⟨h2, -⟩ := D.cst c⁻¹ hci.le
  refine ⟨h1, ?_⟩
  have hp : (⟨_, h1⟩ : D.A) * ⟨_, h2⟩ = 1 := Subtype.ext (by
    show D.al c * D.al c⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one])
  have hq : D.pr ⟨_, h1⟩ * D.pr ⟨_, h2⟩ = 1 := by rw [← map_mul, hp, map_one]
  have hs : sh (D.pr ⟨_, h1⟩ : B) * sh (D.pr ⟨_, h2⟩ : B) = 1 := by
    have := congrArg (fun y : O => sh (y : B)) hq
    simpa using this
  have hn := congrArg norm hs
  rw [norm_mul, norm_one] at hn
  have a1 : ‖sh (D.pr ⟨_, h1⟩ : B)‖ ≤ 1 := (T.mem _).1 (D.pr ⟨_, h1⟩).2
  have a2 : ‖sh (D.pr ⟨_, h2⟩ : B)‖ ≤ 1 := (T.mem _).1 (D.pr ⟨_, h2⟩).2
  nlinarith [norm_nonneg (sh (D.pr ⟨_, h1⟩ : B)), norm_nonneg (sh (D.pr ⟨_, h2⟩ : B))]

theorem LtL_P3c_key (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O)
    (ht : sh t = ϖ) (c : k.1) (hc : ‖(c : ℂ_[l])‖ = 1) (b : O) (a z : R) (ha : a ∈ D.A) (hz : z ∈ D.A)
    (he : a = D.al c * (te b : R) + D.al ϖ * z) (m : ℕ) (hn : ‖a‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (m + 1)) :
    ‖D.al c * (te b : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (m + 1) ∧ ‖z‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
  have := D.uf.2.2.2
  have hv := HilbertFormsHodgeTate.norm_uniformizer_pos_and_lt_one D
  obtain ⟨h1, hu⟩ := norm_sharp_pr_al_eq_one D c hc
  have hA : (⟨a, ha⟩ : D.A) = ⟨_, h1⟩ * te b + HilbertFormsHodgeTate.PeriodRingUniformizer D * ⟨z, hz⟩ :=
    Subtype.ext (by simp [he, HilbertFormsHodgeTate.PeriodRingUniformizer])
  have hpr : D.pr ⟨a, ha⟩ = D.pr ⟨_, h1⟩ * b := by
    rw [hA, map_add, map_mul, map_mul, HilbertFormsHodgeTate.pr_periodRingUniformizer D, zero_mul, add_zero, (hB.1 b).1]
  have h2 := norm_sharp_pr_le_of_norm_le D te θ hB t ht ⟨a, ha⟩ (m + 1) hn
  rw [hpr] at h2
  have h3 : ‖sh (b : B)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (m + 1) := by
    have e : ((D.pr ⟨_, h1⟩ * b : O) : B) = (D.pr ⟨_, h1⟩ : B) * (b : B) := by push_cast; ring
    rw [e, map_mul, norm_mul, hu, one_mul] at h2; exact h2
  have h4 := HilbertFormsHodgeTate.norm_teichmuller_le_pow D te θ hB t ht (m + 1) b h3
  have h5 : ‖D.al c * (te b : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (m + 1) := by
    rw [HilbertFormsHodgeTate.norm_scalar_mul_periodRing D, hc, one_mul]; exact h4
  refine ⟨h5, ?_⟩
  have h6 : D.al ϖ * z = a + -(D.al c * (te b : R)) := by rw [he]; ring
  have h7 : ‖D.al ϖ * z‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (m + 1) := by
    rw [h6]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn ?_); rw [norm_neg]; exact h5
  rw [HilbertFormsHodgeTate.norm_scalar_mul_periodRing D, pow_succ, mul_comm (‖(ϖ : ℂ_[l])‖ ^ m)] at h7
  exact le_of_mul_le_mul_left h7 hv.1

end P3cB
end PadicSections.G.LocalCurveModels
