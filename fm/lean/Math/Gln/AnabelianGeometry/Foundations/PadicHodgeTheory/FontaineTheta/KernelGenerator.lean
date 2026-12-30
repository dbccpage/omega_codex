import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FontaineTheta.RootOfUnityNorms
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.WittVectorMap
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.WittDecomposition
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.GeometricSeriesNorms
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace LtL_P2_K
open PadicSections.G.SectionDatumSenTheory LtL_P2_A
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem theta_wittLift_teichmuller (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (om : WittVector l O →+* R) (hom : IsWittLiftOfTeichmuller D te om) (b : O) :
    θ (om (WittVector.teichmuller l b)) = sh b := by
  rw [hom.2.1 b]; exact (hB.1 b).2

theorem norm_theta_wittLift_le_one (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (om : WittVector l O →+* R) (hom : IsWittLiftOfTeichmuller D te om) (x : WittVector l O) : ‖θ (om x)‖ ≤ 1 :=
  (hB.2.2 _).trans (HilbertFormsHodgeTate.bmaxPeriodRing_norm_coe_le_one D ⟨_, hom.1 x⟩)

theorem cc0 (x : WittVector l O) : WittVector.constantCoeff x = x.coeff 0 := by
  rfl

theorem norm_sharp_sub_one_sub_sharp_le (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (om : WittVector l O →+* R) (hom : IsWittLiftOfTeichmuller D te om) (a : O) :
    ‖sh (a : B) - 1 - sh ((a : B) - 1)‖ ≤ ‖(l : ℂ_[l])‖ := by
  obtain ⟨w, hw⟩ := exists_witt_eq_teichmuller_add_mul_prime D (WittVector.teichmuller l a - 1)
  have hc : (WittVector.teichmuller l a - 1).coeff 0 = a - 1 := by
    rw [← cc0, map_sub, map_one, cc0, WittVector.teichmuller_coeff_zero]
  rw [hc] at hw
  have e := congrArg (fun z => θ (om z)) hw
  simp only [map_sub, map_one, map_add, map_mul, map_natCast, theta_wittLift_teichmuller D te θ hB om hom] at e
  have e2 : sh (a : B) - 1 - sh ((a : B) - 1) = θ (om w) * (l : ℂ_[l]) := by
    rw [e]; push_cast; ring
  rw [e2, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_theta_wittLift_le_one D te θ hB om hom w)

theorem norm_eq_of_close {l : ℕ} [Fact l.Prime] (a b : ℂ_[l]) (h : ‖b - a‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = b + -(b - a) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact ne_of_gt h), norm_neg,
    max_eq_left h.le]

theorem c0_norm (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (om : WittVector l O →+* R) (hom : IsWittLiftOfTeichmuller D te om) (e1 e2 : O) (he : e1 = e2 ^ l) (ζ ζ₂ : ℂ_[l])
    (h1 : ζ ^ l = 1) (h2 : ζ ≠ 1) (h3 : ζ₂ ^ l = ζ) (hs2 : sh (e2 : B) = ζ₂) :
    ‖(l : ℂ_[l])‖ ≤ ‖sh ((∑ i ∈ Finset.range l, e1 ^ i : O) : B)‖ := by
  have := tiltIntegers_charP D
  have hl0 := (Fact.out : l.Prime).ne_zero
  obtain ⟨hA, hB'⟩ := zeta_r ζ ζ₂ h1 h2 h3
  have hLp := norm_prime_padicComplex_pos l
  have hr : ‖sh ((e2 : B) - 1)‖ = ‖ζ₂ - 1‖ := by
    have hs := norm_sharp_sub_one_sub_sharp_le D te θ hB om hom e2
    rw [hs2] at hs
    exact norm_eq_of_close _ _ (lt_of_le_of_lt hs hB')
  have hsub : e1 - 1 = (e2 - 1) ^ l := by rw [sub_pow_char, one_pow, he]
  have hne : e1 - 1 ≠ 0 := by
    intro h0
    rw [hsub] at h0
    have h0' : e2 - 1 = 0 := pow_eq_zero_iff hl0 |>.mp h0
    have : ((e2 : B) - 1) = 0 := by
      have := congrArg (fun z : O => (z : B)) h0'
      simpa using this
    rw [this, map_zero, norm_zero] at hr
    linarith
  have hsum : ∑ i ∈ Finset.range l, e1 ^ i = (e1 - 1) ^ (l - 1) := by
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul, pow_sub_one_mul hl0, sub_pow_char, one_pow]
  rw [hsum, hsub, ← pow_mul]
  have ec : (((e2 - 1) ^ (l * (l - 1)) : O) : B) = ((e2 : B) - 1) ^ (l * (l - 1)) := by push_cast; rfl
  rw [ec, map_pow, norm_pow, hr]
  exact hA

theorem exists_eq_xi_mul_add_pow_mul (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (om : WittVector l O →+* R) (hom : IsWittLiftOfTeichmuller D te om) (e1 : O) (ζ : ℂ_[l]) (hζ : sh (e1 : B) = ζ)
    (h1 : ζ ^ l = 1) (h2 : ζ ≠ 1)
    (hc0 : ‖(l : ℂ_[l])‖ ≤ ‖sh ((∑ i ∈ Finset.range l, e1 ^ i : O) : B)‖) :
    ∀ (N : ℕ) (x : WittVector l O), ‖θ (om x)‖ ≤ ‖(l : ℂ_[l])‖ ^ N →
      ∃ c y : WittVector l O, x = (∑ i ∈ Finset.range l, (WittVector.teichmuller l e1) ^ i) * c +
        ((l : ℕ) : WittVector l O) ^ N * y := by
  have hLp := norm_prime_padicComplex_pos l
  have hL1 := (norm_prime_padicComplex_lt_one₇ l).le
  obtain ⟨_, hT⟩ := D.uf.2.1
  set ξW := ∑ i ∈ Finset.range l, (WittVector.teichmuller l e1) ^ i with hξW
  set c₀ : O := ∑ i ∈ Finset.range l, e1 ^ i with hc₀
  have hξc : ξW.coeff 0 = c₀ := by
    rw [← cc0, hξW, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, cc0, WittVector.teichmuller_coeff_zero]
  have hθξ : θ (om ξW) = 0 := by
    rw [hξW, map_sum, map_sum]
    simp only [map_pow, theta_wittLift_teichmuller D te θ hB om hom, hζ]
    rw [geom_sum_eq h2, h1, sub_self, zero_div]
  obtain ⟨w', hw'⟩ := exists_witt_eq_teichmuller_add_mul_prime D ξW
  rw [hξc] at hw'
  have hyp375 : (c₀ : B) ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hc0; linarith
  intro N
  induction N with
  | zero => intro x _; exact ⟨0, x, by simp⟩
  | succ N ih =>
    intro x hx
    obtain ⟨w, hw⟩ := exists_witt_eq_teichmuller_add_mul_prime D x
    have ex := congrArg (fun z => θ (om z)) hw
    simp only [map_add, map_mul, map_natCast, theta_wittLift_teichmuller D te θ hB om hom] at ex
    have hx0 : ‖sh (x.coeff 0 : B)‖ ≤ ‖(l : ℂ_[l])‖ := by
      have e : sh (x.coeff 0 : B) = θ (om x) + -(θ (om w) * (l : ℂ_[l])) := by rw [ex]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact hx.trans (pow_le_of_le_one hLp.le hL1 (Nat.succ_ne_zero N))
      · rw [norm_neg, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_theta_wittLift_le_one D te θ hB om hom w)
    set d : B := (x.coeff 0 : B) / (c₀ : B) with hd
    have hdO : d ∈ O := by
      rw [hT.mem, hd, map_div₀, norm_div]
      have hpos : 0 < ‖sh (c₀ : B)‖ := lt_of_lt_of_le hLp hc0
      rw [div_le_one hpos]
      exact hx0.trans hc0
    let dO : O := ⟨d, hdO⟩
    have hcoeffZeroEq : x.coeff 0 = c₀ * dO := by
      apply Subtype.ext
      change (x.coeff 0 : B) = (c₀ : B) * d
      rw [hd]; field_simp
    have htc : WittVector.teichmuller l c₀ = ξW - w' * ((l : ℕ) : WittVector l O) := by
      rw [hw']; ring
    set x' := w - w' * WittVector.teichmuller l dO with hx'
    have hxeq : x = ξW * WittVector.teichmuller l dO + ((l : ℕ) : WittVector l O) * x' := by
      rw [hx', hw, hcoeffZeroEq, map_mul, htc]; ring
    have hb : ‖θ (om x')‖ ≤ ‖(l : ℂ_[l])‖ ^ N := by
      have e := congrArg (fun z => θ (om z)) hxeq
      simp only [map_add, map_mul, map_natCast, hθξ, zero_mul, zero_add] at e
      have h' : ‖(l : ℂ_[l])‖ * ‖θ (om x')‖ ≤ ‖(l : ℂ_[l])‖ * ‖(l : ℂ_[l])‖ ^ N := by
        rw [← norm_mul, ← e, ← pow_succ']; exact hx
      exact le_of_mul_le_mul_left h' hLp
    obtain ⟨c', y', h'⟩ := ih x' hb
    refine ⟨WittVector.teichmuller l dO + ((l : ℕ) : WittVector l O) * c', y', ?_⟩
    rw [hxeq, h']; ring
end LtL_P2_K
end PadicSections.G.LocalCurveModels
