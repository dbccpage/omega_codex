import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.Additivity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3O5
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem wittLiftFun_mul (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (x y : WittVector l O) : WittLiftFun D te (x * y) = WittLiftFun D te x * WittLiftFun D te y := by
  have hU := D.uf.2.2.2
  have hw0 : 0 ≤ ‖(ϖ : ℂ_[l])‖ := norm_nonneg _
  have hw1 : ‖(ϖ : ℂ_[l])‖ < 1 := D.uf.1.2.1
  rw [← sub_eq_zero]
  apply eq_zero_of_norm_le_uniformiser_pow D
  intro n
  set ex := WittLiftFun D te x - TruncatedWittLift D te n x
  set ey := WittLiftFun D te y - TruncatedWittLift D te n y
  set exy := WittLiftFun D te (x * y) - TruncatedWittLift D te n (x * y)
  have hx1 : ‖TruncatedWittLift D te n x‖ ≤ 1 := periodRing_norm_integral_le_one D ⟨_, truncatedWittLift_mem D te n x⟩
  have hy1 : ‖TruncatedWittLift D te n y‖ ≤ 1 := periodRing_norm_integral_le_one D ⟨_, truncatedWittLift_mem D te n y⟩
  have hex : ‖ex‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) := norm_wittLiftFun_sub_truncatedWittLift_le D te n x
  have hey : ‖ey‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) := norm_wittLiftFun_sub_truncatedWittLift_le D te n y
  have hexy : ‖exy‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) := norm_wittLiftFun_sub_truncatedWittLift_le D te n (x * y)
  have hε1 : ‖(ϖ : ℂ_[l])‖ ^ (n + 1) ≤ 1 := pow_le_one₀ hw0 hw1.le
  have e : WittLiftFun D te (x * y) - WittLiftFun D te x * WittLiftFun D te y =
      exy + (-(TruncatedWittLift D te n x * TruncatedWittLift D te n y - TruncatedWittLift D te n (x * y))) +
      (-(TruncatedWittLift D te n x * ey)) + (-(ex * TruncatedWittLift D te n y)) + (-(ex * ey)) := by
    simp only [ex, ey, exy]; ring
  rw [e]
  have b1 : ‖TruncatedWittLift D te n x * ey‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (TruncatedWittLift D te n x), norm_nonneg ey])
  have b2 : ‖ex * TruncatedWittLift D te n y‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (TruncatedWittLift D te n y), norm_nonneg ex])
  have b3 : ‖ex * ey‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (n + 1) :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg ex, norm_nonneg ey])
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hexy ?_)
        rw [norm_neg]; exact norm_truncatedWittLift_mul_sub_le D te θ hB n x y
      · rw [norm_neg]; exact b1
    · rw [norm_neg]; exact b2
  · rw [norm_neg]; exact b3

theorem wittLiftFun_teich (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (b : O) :
    WittLiftFun D te (WittVector.teichmuller l b) = te b := by
  rw [WittLiftFun, tsum_eq_single 0]
  · simp [WittLiftTerm, WittVector.teichmuller_coeff_zero, integralFrobeniusInvPow_zero]
  · intro i hi
    simp [WittLiftTerm, WittVector.teichmuller_coeff_pos _ _ i (Nat.pos_of_ne_zero hi), coe_teichmuller_zero D te θ hB]

theorem wittLiftFun_zero (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) :
    WittLiftFun D te 0 = 0 := by
  rw [WittLiftFun]
  have e : WittLiftTerm D te 0 = fun _ => 0 := by
    funext i; simp [WittLiftTerm, coe_teichmuller_zero D te θ hB]
  rw [e, tsum_zero]

theorem wittLiftFun_one (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) :
    WittLiftFun D te 1 = 1 := by
  have e : (1 : WittVector l O) = WittVector.teichmuller l 1 := (map_one _).symm
  rw [e, wittLiftFun_teich D te θ hB, map_one]
  rfl

theorem wittLiftFun_mem (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (x : WittVector l O) : WittLiftFun D te x ∈ D.A :=
  (integralSubringIsClosed_holds l B O sh k ϖ q R D te θ hB).mem_of_tendsto (summable_witt_terms D te x).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun _N => D.A.sum_mem (fun i _ => (prime_pow_mul_teichmuller_mem_and_norm_le D te i _).1))

theorem integralFrobeniusInvPow_pow_self (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (i : ℕ) (a : O) : IntegralFrobeniusInvPow D i (a ^ (l ^ i)) = a := by
  have hg : ∀ c : B, TiltFrobeniusInv D (c ^ l) = c := fun c => (tilt_pow_prime_bijective D).1 (by simp only; rw [tiltFrobeniusInv_pow])
  apply Subtype.ext
  rw [integralFrobeniusInvPow_coe, SubmonoidClass.coe_pow]
  generalize (a : B) = c
  induction i generalizing c with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, hg]
end P3O5
end PadicSections.G.LocalCurveModels
