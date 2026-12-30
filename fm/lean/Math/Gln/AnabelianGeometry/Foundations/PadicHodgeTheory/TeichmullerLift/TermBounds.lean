import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.TruncatedLift
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3O3
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem norm_uniformiser_pow_mul_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (n : ℕ) (c : R) (hc : c ∈ D.A) :
    ‖D.al ϖ ^ (n + 1) * c‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) := by
  rw [integralSubringIsClosed_alN]
  calc ‖(ϖ : ℂ_[l])‖ ^ (n + 1) * ‖c‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) * 1 := by
        gcongr; exact periodRing_norm_integral_le_one D ⟨c, hc⟩
    _ = _ := mul_one _

theorem norm_truncatedWittLift_add_sub_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (n : ℕ)
    (x y : WittVector l O) :
    ‖TruncatedWittLift D te n x + TruncatedWittLift D te n y - TruncatedWittLift D te n (x + y)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) := by
  set L : WittVector l O → WittVector l D.A := fun v => WittVector.mk l (fun i => te (IntegralFrobeniusInvPow D n (v.coeff i)))
  have hz : WittVector.map D.pr (L x + L y - L (x + y)) = 0 := by
    rw [map_sub, map_add, map_pr_mk_teichmuller D te θ hB, map_pr_mk_teichmuller D te θ hB, map_pr_mk_teichmuller D te θ hB, map_add]; ring
  obtain ⟨c, hc, hce⟩ := ghostComponent_eq_uniformiser_pow_mul D n _ (pr_coeff_eq_zero_of_map_pr_eq_zero D hz)
  rw [map_sub, map_add] at hce
  push_cast at hce
  rw [truncatedWittLift_gh, truncatedWittLift_gh, truncatedWittLift_gh] at hce
  rw [hce]
  exact norm_uniformiser_pow_mul_le D n c hc

theorem norm_truncatedWittLift_mul_sub_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (n : ℕ)
    (x y : WittVector l O) :
    ‖TruncatedWittLift D te n x * TruncatedWittLift D te n y - TruncatedWittLift D te n (x * y)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) := by
  set L : WittVector l O → WittVector l D.A := fun v => WittVector.mk l (fun i => te (IntegralFrobeniusInvPow D n (v.coeff i)))
  have hz : WittVector.map D.pr (L x * L y - L (x * y)) = 0 := by
    rw [map_sub, map_mul, map_pr_mk_teichmuller D te θ hB, map_pr_mk_teichmuller D te θ hB, map_pr_mk_teichmuller D te θ hB, map_mul]; ring
  obtain ⟨c, hc, hce⟩ := ghostComponent_eq_uniformiser_pow_mul D n _ (pr_coeff_eq_zero_of_map_pr_eq_zero D hz)
  rw [map_sub, map_mul] at hce
  push_cast at hce
  rw [truncatedWittLift_gh, truncatedWittLift_gh, truncatedWittLift_gh] at hce
  rw [hce]
  exact norm_uniformiser_pow_mul_le D n c hc

theorem prime_pow_mul_teichmuller_mem_and_norm_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (i : ℕ) (b : O) :
    ((l : ℕ) : R) ^ i * ((te b : D.A) : R) ∈ D.A ∧
      ‖((l : ℕ) : R) ^ i * ((te b : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ i := by
  obtain ⟨u, hu, hlu⟩ := exists_prime_eq_uniformiser_mul D
  refine ⟨D.A.mul_mem (D.A.pow_mem (natCast_mem D.A l) i) (te b).2, ?_⟩
  rw [hlu, mul_pow, mul_assoc, integralSubringIsClosed_alN]
  calc ‖(ϖ : ℂ_[l])‖ ^ i * ‖u ^ i * ((te b : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ i * 1 := by
        gcongr; exact periodRing_norm_integral_le_one D ⟨_, D.A.mul_mem (D.A.pow_mem hu i) (te b).2⟩
    _ = _ := mul_one _
end P3O3
end PadicSections.G.LocalCurveModels
