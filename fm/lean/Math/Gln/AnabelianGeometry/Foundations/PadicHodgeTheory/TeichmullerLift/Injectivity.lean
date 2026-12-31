import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.WittDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P3dB
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem norm_coe_integral_le_one (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (a : D.A) : ‖(a : R)‖ ≤ 1 := by
  have := (D.idl a 0).2 (by simp)
  simpa using this

theorem norm_mul_natCast_prime (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (y : R) : ‖y * (l : R)‖ = ‖y‖ * ‖((l : ℕ) : ℂ_[l])‖ := by
  have h := (D.nr y).1 ((l : ℕ) : k.1)
  have e : (((l : ℕ) : k.1) : ℂ_[l]) = ((l : ℕ) : ℂ_[l]) := by simp
  rw [map_natCast, e] at h
  rw [mul_comm, h, mul_comm]

theorem exists_norm_eq_uniformiser_pow (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (a : D.A) (ha : (a : R) ≠ 0) :
    ∃ j : ℕ, ‖(a : R)‖ = ‖(ϖ : ℂ_[l])‖ ^ j := by
  obtain ⟨i, hi⟩ := (D.nr a).2.1 ha
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · exact ⟨n, by simpa using hi⟩
  · refine ⟨0, ?_⟩
    have h1 := norm_coe_integral_le_one D a
    have hw0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast D.uf.1.1)
    have hw1 : ‖(ϖ : ℂ_[l])‖ ^ n ≤ 1 := pow_le_one₀ hw0.le D.uf.1.2.1.le
    have hp : 0 < ‖(ϖ : ℂ_[l])‖ ^ n := pow_pos hw0 n
    rw [hi, zpow_neg, zpow_natCast] at h1 ⊢
    have : 1 ≤ (‖(ϖ : ℂ_[l])‖ ^ n)⁻¹ := one_le_inv₀ hp |>.2 hw1
    simp only [pow_zero]; linarith

variable (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (om : WittVector l O →+* R) (ho : IsWittLiftOfTeichmuller D te om)
include ho

theorem teichmuller_zero_of_wittLift : te 0 = 0 := by
  apply Subtype.ext
  rw [← ho.2.1 0, WittVector.teichmuller_zero, map_zero]; rfl

theorem wittLift_eq_teichmuller_add_mul_prime (x w : WittVector l O) (hw : x = WittVector.teichmuller l (x.coeff 0) + w * (l : WittVector l O)) :
    om x = (te (x.coeff 0) : R) + om w * (l : R) := by
  conv_lhs => rw [hw]
  rw [map_add, map_mul, map_natCast, ho.2.1]

theorem pr_wittLift_eq_coeff_zero (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (x : WittVector l O) :
    D.pr ⟨om x, ho.1 x⟩ = x.coeff 0 := by
  obtain ⟨w, hw⟩ := exists_witt_eq_teichmuller_add_mul_prime D x
  have e : (⟨om x, ho.1 x⟩ : D.A) = te (x.coeff 0) + ⟨om w, ho.1 w⟩ * (l : D.A) := by
    apply Subtype.ext
    change om x = _
    rw [wittLift_eq_teichmuller_add_mul_prime D te om ho x w hw]
    simp
  rw [e, map_add, map_mul, map_natCast, natCast_prime_tiltIntegers_eq_zero D, mul_zero, add_zero, (hB.1 _).1]

theorem eq_zero_of_wittLift_eq_zero (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) : ∀ x, om x = 0 → x = 0 := by
  have := tiltIntegers_charP D
  have key : ∀ n, ∀ x, om x = 0 → x.coeff n = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [← pr_wittLift_eq_coeff_zero D te om ho θ hB x]
      have : (⟨om x, ho.1 x⟩ : D.A) = 0 := Subtype.ext hx
      rw [this, map_zero]
    | succ n ih =>
      intro x hx
      have h0 : x.coeff 0 = 0 := by
        rw [← pr_wittLift_eq_coeff_zero D te om ho θ hB x]
        have : (⟨om x, ho.1 x⟩ : D.A) = 0 := Subtype.ext hx
        rw [this, map_zero]
      obtain ⟨w, hw⟩ := exists_witt_eq_teichmuller_add_mul_prime D x
      have hs := wittLift_eq_teichmuller_add_mul_prime D te om ho x w hw
      rw [h0, teichmuller_zero_of_wittLift D te om ho] at hs
      simp only [ZeroMemClass.coe_zero, zero_add] at hs
      have hw0 : om w = 0 := by
        have h2 : ‖om w * (l : R)‖ = 0 := by
          rw [← hs, hx]; simp
        rw [norm_mul_natCast_prime D] at h2
        have hl : ‖((l : ℕ) : ℂ_[l])‖ ≠ 0 := by
          rw [norm_ne_zero_iff]; exact_mod_cast (Fact.out : l.Prime).ne_zero
        exact norm_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hl)
      rw [h0, WittVector.teichmuller_zero, zero_add] at hw
      rw [hw, WittVector.mul_charP_coeff_succ, ih w hw0, zero_pow (Fact.out : l.Prime).ne_zero]
  intro x hx
  ext n
  rw [key n x hx]; simp
end P3dB
end PadicSections.G.LocalCurveModels
