import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.TeichmullerNorm
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3dD
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]
variable (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (om : WittVector l O →+* R) (ho : IsWittLiftOfTeichmuller D te om)
include ho

theorem norm_wittLift_frobenius_le (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) :
    ∀ m : ℕ, ∀ x : WittVector l O, ‖om x‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m →
      ‖om (WittVector.frobenius x)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
  have := tiltIntegers_charP D
  have : IsUltrametricDist R := D.uf.2.2.2
  have hw0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast D.uf.1.1)
  have hw1 : ‖(ϖ : ℂ_[l])‖ < 1 := D.uf.1.2.1
  have hlw := norm_prime_le_norm_uniformizer D
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hx
  obtain ⟨w, hw⟩ := exists_witt_eq_teichmuller_add_mul_prime D x
  have hs := wittLift_eq_teichmuller_add_mul_prime D te om ho x w hw
  have hT : WittVector.frobenius (WittVector.teichmuller l (x.coeff 0)) = WittVector.teichmuller l (x.coeff 0 ^ l) := by
    rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def]
  have hsF : om (WittVector.frobenius x) = (te (x.coeff 0) : R) ^ l + om (WittVector.frobenius w) * (l : R) := by
    conv_lhs => rw [hw]
    rw [map_add, map_mul, map_natCast, hT, map_add, map_mul, map_natCast, ho.2.1, map_pow, SubmonoidClass.coe_pow]
  have h1 : ‖(te (x.coeff 0) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
    have := norm_teichmuller_pr_le D te om ho θ hB ⟨om x, ho.1 x⟩ m hx
    rwa [pr_wittLift_eq_coeff_zero D te om ho θ hB x] at this
  have h2 : ‖om w * (l : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
    have e : om w * (l : R) = om x + -(te (x.coeff 0) : R) := by rw [hs]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
    rwa [norm_neg]
  have h3 : ‖(te (x.coeff 0) : R) ^ l‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
    have hA := norm_coe_integral_le_one D (te (x.coeff 0))
    calc ‖(te (x.coeff 0) : R) ^ l‖ ≤ ‖(te (x.coeff 0) : R)‖ ^ l := norm_pow_le' _ (Fact.out : l.Prime).pos
      _ ≤ ‖(te (x.coeff 0) : R)‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hA (Fact.out : l.Prime).one_lt.le
      _ ≤ _ := by rwa [pow_one]
  have h4 : ‖om (WittVector.frobenius w) * (l : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
    by_cases hw0' : om w = 0
    · have : w = 0 := eq_zero_of_wittLift_eq_zero D te om ho θ hB w hw0'
      rw [this, map_zero, map_zero, zero_mul, norm_zero]; positivity
    obtain ⟨j, hj⟩ := exists_norm_eq_uniformiser_pow D ⟨om w, ho.1 w⟩ hw0'
    have hj' : ‖om w‖ = ‖(ϖ : ℂ_[l])‖ ^ j := hj
    rw [norm_mul_natCast_prime D]
    rw [norm_mul_natCast_prime D, hj'] at h2
    rcases lt_or_ge j m with hjm | hjm
    · have := ih j hjm w (le_of_eq hj')
      calc ‖om (WittVector.frobenius w)‖ * ‖((l : ℕ) : ℂ_[l])‖
          ≤ ‖(ϖ : ℂ_[l])‖ ^ j * ‖((l : ℕ) : ℂ_[l])‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ ≤ _ := h2
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hA := norm_coe_integral_le_one D ⟨om (WittVector.frobenius w), ho.1 _⟩
        rw [pow_zero]
        calc ‖om (WittVector.frobenius w)‖ * ‖((l : ℕ) : ℂ_[l])‖ ≤ 1 * 1 :=
              mul_le_mul hA norm_natCast_prime_padicComplex_lt_one₂.le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hle : ‖om w‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m' := by
          rw [hj']; exact pow_le_pow_of_le_one hw0.le hw1.le (by omega)
        have := ih m' (by omega) w hle
        calc ‖om (WittVector.frobenius w)‖ * ‖((l : ℕ) : ℂ_[l])‖
            ≤ ‖(ϖ : ℂ_[l])‖ ^ m' * ‖(ϖ : ℂ_[l])‖ := mul_le_mul this hlw (norm_nonneg _) (by positivity)
          _ = _ := (pow_succ _ _).symm
  rw [hsF]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h3 h4)
end P3dD

theorem wittLiftInjectiveFrobeniusBound_holds : WittLiftInjectiveFrobeniusBound := by
  intro l _ B _ O sh k ϖ q R _ D te θ hB om ho
  refine ⟨eq_zero_of_wittLift_eq_zero D te om ho θ hB, fun x y hy => ?_⟩
  have := tiltIntegers_charP D
  have hyF : y = WittVector.frobenius x := by
    ext n; rw [WittVector.coeff_frobenius_charP, hy]
  subst hyF
  by_cases h0 : om x = 0
  · rw [eq_zero_of_wittLift_eq_zero D te om ho θ hB x h0, map_zero, map_zero]
  obtain ⟨j, hj⟩ := exists_norm_eq_uniformiser_pow D ⟨om x, ho.1 x⟩ h0
  have hj' : ‖om x‖ = ‖(ϖ : ℂ_[l])‖ ^ j := hj
  rw [hj']
  exact norm_wittLift_frobenius_le D te om ho θ hB j x hj'.le
end PadicSections.G.LocalCurveModels
