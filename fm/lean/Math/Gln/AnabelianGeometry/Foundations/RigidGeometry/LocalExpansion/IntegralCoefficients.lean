import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.CoefficientUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace LocalExpansionCoefficients
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F}
section E
variable (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (hH : IsDiscParameter M k τ wj tj)
include h1 h2 hCn hH
theorem tV : tj ∈ M.V wj.1 := LtL_D1_PtA.nm h1 hH.it wj.1
theorem tV1 : (M.V wj.1).valuation tj = 1 :=
  LtL_D1_PtA.val_one_of_red (tV h1 h2 hCn hH) (fun h => Voc_unif_ne_zero wj.2 hH.un (by rw [h, map_zero]))
theorem iterate_stp_mem_and_cf_mem {x : F} (hx : IsRegularOverDisc M wj x) (hxV : x ∈ M.V wj.1) :
    ∀ n, (stp h1 h2 hCn hH)^[n] x ∈ M.V wj.1 ∧ cf h1 h2 hCn hH x n ∈ b.O := by
  have step : ∀ y, IsRegularOverDisc M wj y → y ∈ M.V wj.1 → stp h1 h2 hCn hH y ∈ M.V wj.1 ∧ valueAtDiscCentre h1 h2 hCn hH y ∈ b.O := by
    intro y hy hyV
    have h3 := LtL_D1_PtB.step h2 hH.gd (tV1 h1 h2 hCn hH) (discCentre_lies_over h1 h2 hCn hH) (P0_t h1 h2 hCn hH) (d := 1)
      hy (isRegularOverDisc_stp h1 h2 hCn hH hy) (eq_valueAtDiscCentre_add_mul_quotient h1 h2 hCn hH y) (by simpa using hyV)
    simp only [one_mul, map_one] at h3
    exact ⟨h3.2, h3.1⟩
  intro n
  induction n with
  | zero => exact ⟨by simpa using hxV, (step x hx hxV).2⟩
  | succ n ih =>
    have h3 := step _ (itL h1 h2 hCn hH hx n) ih.1
    have hy' : (stp h1 h2 hCn hH)^[n + 1] x ∈ M.V wj.1 := by rw [Function.iterate_succ_apply']; exact h3.1
    exact ⟨hy', (step _ (itL h1 h2 hCn hH hx (n + 1)) hy').2⟩
theorem reduction_eq_taylor_sum_add_remainder {x : F} (hx : IsRegularOverDisc M wj x) (hxV : x ∈ M.V wj.1) (N : ℕ) :
    M.red wj.1 x = ∑ n ∈ Finset.range N, algebraMap κ _ (b.r ⟨_, (iterate_stp_mem_and_cf_mem h1 h2 hCn hH hx hxV n).2⟩) * M.red wj.1 tj ^ n +
      M.red wj.1 tj ^ N * M.red wj.1 ((stp h1 h2 hCn hH)^[N] x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hyV := (iterate_stp_mem_and_cf_mem h1 h2 hCn hH hx hxV N).1
    have hsyV := (iterate_stp_mem_and_cf_mem h1 h2 hCn hH hx hxV (N + 1)).1
    rw [Function.iterate_succ_apply'] at hsyV
    have hcO := (iterate_stp_mem_and_cf_mem h1 h2 hCn hH hx hxV N).2
    have e := eq_valueAtDiscCentre_add_mul_quotient h1 h2 hCn hH ((stp h1 h2 hCn hH)^[N] x)
    have hr : M.red wj.1 ((stp h1 h2 hCn hH)^[N] x) = algebraMap κ _ (b.r ⟨_, hcO⟩) +
        M.red wj.1 tj * M.red wj.1 (stp h1 h2 hCn hH ((stp h1 h2 hCn hH)^[N] x)) := by
      conv_lhs => rw [e]
      change M.red wj.1 (algebraMap Ω F (cf h1 h2 hCn hH x N) + tj * stp h1 h2 hCn hH ((stp h1 h2 hCn hH)^[N] x)) = _
      rw [PowerSeriesOnDisc.red_add (LtL_D1_PtA.const_mem.2 hcO) (mul_mem (tV h1 h2 hCn hH) hsyV), PowerSeriesOnDisc.red_mul (tV h1 h2 hCn hH) hsyV,
        PowerSeriesOnDisc.red_alg hcO (LtL_D1_PtA.const_mem.2 hcO)]
    rw [ih, hr, Finset.sum_range_succ, Function.iterate_succ_apply', pow_succ]
    ring
end E
section F
variable (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (hH : IsDiscParameter M k τ wj tj)
include h1 h2 hCn hH
theorem rs {a : F} (ha : IsRegularOverDisc M wj a) (haV : a ∈ M.V wj.1) (c0 : b.O) (hc0 : c0.1 = cf h1 h2 hCn hH a 0) :
    Val wj.2 (M.red _ a) (b.r c0) := by
  obtain ⟨c, hcW, hQ⟩ := ((h2 l Ω κ F b M).2.2 wj).2.2 a ha (fun w' hw' => by rw [hH.gd.1 w' hw']; exact haV)
  obtain ⟨c', hc', hrc⟩ := hQ _ (discCentre_lies_over h1 h2 hCn hH)
  have e : c0 = c' := Subtype.ext (by rw [hc0, taylorCoeff_zero₃]; exact v0_of h1 h2 hCn hH hc')
  rw [e, hrc]
  exact hcW wj ((h2 l Ω κ F b M).1.refl wj)
theorem bd {a : F} (ha : IsRegularOverDisc M wj a) : ∃ B : ℝ, ∀ n, ‖b.j (cf h1 h2 hCn hH a n)‖ ≤ B := by
  by_cases h0 : a = 0
  · exact ⟨0, fun n => by rw [h0, cf_zero₃]; simp⟩
  obtain ⟨e, he⟩ := (h1 l Ω κ F b M M.t⁻¹ (Or.inr rfl)).2.1 wj.1 a h0
  have hyV : algebraMap Ω F e * a ∈ M.V wj.1 := (ValuationSubring.valuation_le_one_iff _ _).1 he.le
  have he0 : e ≠ 0 := fun h => by rw [h, map_zero, zero_mul, map_zero] at he; exact zero_ne_one he
  have hob := iterate_stp_mem_and_cf_mem h1 h2 hCn hH (isRegularOverDisc_mul₂ h1 h2 hCn hH (isRegularOverDisc_algebraMap h1 h2 hCn hH e) ha) hyV
  have hpos : 0 < ‖b.j e‖ := norm_pos_iff.2 ((map_ne_zero b.j).2 he0)
  refine ⟨‖b.j e‖⁻¹, fun n => ?_⟩
  have h3 := (PowerSeriesOnDisc.bO _).1 (hob n).2
  rw [taylorCoeff_smul h1 h2 hCn hH n e ha, map_mul, norm_mul] at h3
  calc ‖b.j (cf h1 h2 hCn hH a n)‖ = ‖b.j e‖⁻¹ * (‖b.j e‖ * ‖b.j (cf h1 h2 hCn hH a n)‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ ‖b.j e‖⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hpos.le)
    _ = ‖b.j e‖⁻¹ := mul_one _
theorem pt {P : HPlace Ω F} (hP : M.PlaceReducesTo₂ P wj) : ∃ z, ‖b.j z‖ < 1 ∧ Val P tj z ∧ IsUnif P (tj - algebraMap Ω F z) ∧
    ∀ P', M.PlaceReducesTo₂ P' wj → Val P' tj z → P' = P := by
  obtain ⟨z, hz, hv⟩ := t_small hH hP
  obtain ⟨P1, hP1, hu⟩ := key h1 h2 hCn hH hz
  have e : P = P1 := (hP1 P).2 ⟨hP, hv⟩
  exact ⟨z, hz, hv, e ▸ hu, fun P' hP' hv' => ((hP1 P').2 ⟨hP', hv'⟩).trans e.symm⟩
theorem ev {P : HPlace Ω F} {z : Ω} (hP : M.PlaceReducesTo₂ P wj) (hv : Val P tj z) {a : F} {v : Ω} (ha : IsRegularOverDisc M wj a) (hav : Val P a v) :
    HasSum (fun n : ℕ => b.j (cf h1 h2 hCn hH a n) * b.j z ^ n) (b.j v) := by
  obtain ⟨z', hz', hv'⟩ := t_small hH hP
  have e : z' = z := APEv.val_unique hv' hv
  exact LtL_D1_PtB.eval h1 h2 hH.gd hH.it hH.un (discCentre_lies_over h1 h2 hCn hH) (P0_t h1 h2 hCn hH) hP hv (e ▸ hz') (cf h1 h2 hCn hH a)
    (fun N => (stp h1 h2 hCn hH)^[N] a) (fun N => itL h1 h2 hCn hH ha N) (fun N => it h1 h2 hCn hH a N) hav
theorem vl (P : HPlace Ω F) {a : F} (ha : a ∈ P.1) : ∃ v, Val P a v := GrdNineBUpVal.exists_val P (deg1 h1 h2 hCn hH P) ha
end F
section G
variable (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (hH : IsDiscParameter M k τ wj tj)
include h1 h2 hCn hH
theorem mem_V_of_cf_mem {a : F} (ha : IsRegularOverDisc M wj a) (hc : ∀ n, cf h1 h2 hCn hH a n ∈ b.O) : a ∈ M.V wj.1 := by
  by_contra haV
  have h0 : a ≠ 0 := fun h => haV (h ▸ (M.V wj.1).zero_mem)
  obtain ⟨e, he⟩ := (h1 l Ω κ F b M M.t⁻¹ (Or.inr rfl)).2.1 wj.1 a h0
  have hyV : algebraMap Ω F e * a ∈ M.V wj.1 := (ValuationSubring.valuation_le_one_iff _ _).1 he.le
  have he0 : e ≠ 0 := fun h => by rw [h, map_zero, zero_mul, map_zero] at he; exact zero_ne_one he
  have hsm : ‖b.j e‖ < 1 := by
    by_contra hge
    push_neg at hge
    have hinv : e⁻¹ ∈ b.O := (PowerSeriesOnDisc.bO _).2 (by rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ hge)
    apply haV
    have e1 : a = algebraMap Ω F e⁻¹ * (algebraMap Ω F e * a) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ he0, map_one, one_mul]
    rw [e1]
    exact mul_mem (LtL_D1_PtA.const_mem.2 hinv) hyV
  have hyL : IsRegularOverDisc M wj (algebraMap Ω F e * a) := isRegularOverDisc_mul₂ h1 h2 hCn hH (isRegularOverDisc_algebraMap h1 h2 hCn hH e) ha
  have hob := iterate_stp_mem_and_cf_mem h1 h2 hCn hH hyL hyV
  have hr : ∀ n, b.r ⟨_, (hob n).2⟩ = 0 := by
    intro n
    rw [PowerSeriesOnDisc.r_zero_iff]
    show ‖b.j (cf h1 h2 hCn hH (algebraMap Ω F e * a) n)‖ < 1
    rw [taylorCoeff_smul h1 h2 hCn hH n e ha, map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hsm ((PowerSeriesOnDisc.bO _).1 (hc n))
  have hred0 : M.red wj.1 (algebraMap Ω F e * a) ≠ 0 := LtL_D1_PtA.red_ne_zero_of_val he
  have hfun : IsFunField κ (M.Fb wj.1) := (M.rd _).1
  obtain ⟨E, hE⟩ := PadicSections.H.exists_divisor_of_ne_zero κ _ hfun _ hred0
  have hvy := hE wj.2 _ hH.un
  have hexp := reduction_eq_taylor_sum_add_remainder h1 h2 hCn hH hyL hyV ((E wj.2).toNat + 1)
  simp only [hr, map_zero, zero_mul, Finset.sum_const_zero, zero_add] at hexp
  have hN := itL h1 h2 hCn hH hyL ((E wj.2).toNat + 1)
  have hNV := (hob ((E wj.2).toNat + 1)).1
  have hAW : M.red wj.1 ((stp h1 h2 hCn hH)^[(E wj.2).toNat + 1] (algebraMap Ω F e * a)) ∈ wj.2.1 :=
    APEv.mem_of_val (rs h1 h2 hCn hH hN hNV ⟨_, (iterate_stp_mem_and_cf_mem h1 h2 hCn hH hN hNV 0).2⟩ rfl)
  have hle : wj.2.1.valuation (M.red wj.1 (algebraMap Ω F e * a)) ≤
      wj.2.1.valuation (M.red wj.1 tj) ^ (((E wj.2).toNat + 1 : ℕ) : ℤ) := by
    rw [hexp, map_mul, map_pow, zpow_natCast]
    exact mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 hAW)
  rw [hvy] at hle
  have h3 := (PadicSections.G.PrincipalDivisorDegreeZero₃.valuation_unif_zpow_le_zpow_iff hH.un _ _).1 hle
  omega
end G
end LocalExpansionCoefficients
end PadicSections.G.LocalCurveModels
