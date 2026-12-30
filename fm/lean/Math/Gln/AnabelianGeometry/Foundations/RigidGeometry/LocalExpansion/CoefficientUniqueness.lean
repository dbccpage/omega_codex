import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.TaylorRemainder
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.PointsOverDiscs
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace LocalExpansionCoefficients
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F}
section C
variable (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (hH : IsDiscParameter M k τ wj tj)
include h1 h2 hCn hH
theorem isRegularOverDisc_add₂ {x y : F} (hx : IsRegularOverDisc M wj x) (hy : IsRegularOverDisc M wj y) : IsRegularOverDisc M wj (x + y) := fun P hP => P.1.add_mem _ _ (hx P hP) (hy P hP)
theorem isRegularOverDisc_mul₂ {x y : F} (hx : IsRegularOverDisc M wj x) (hy : IsRegularOverDisc M wj y) : IsRegularOverDisc M wj (x * y) := fun P hP => P.1.mul_mem _ _ (hx P hP) (hy P hP)
theorem isRegularOverDisc_algebraMap (z : Ω) : IsRegularOverDisc M wj (algebraMap Ω F z) := fun P _ => P.2.1 z
theorem isRegularOverDisc_parameter : IsRegularOverDisc M wj tj := fun P hP => t_mem hH hP
theorem v0_of {x : F} {v : Ω} (h : Val (P0 h1 h2 hCn hH) x v) : valueAtDiscCentre h1 h2 hCn hH x = v :=
  APEv.val_unique (valueAtDiscCentre_spec h1 h2 hCn hH (APEv.mem_of_val h)) h
theorem v0_add {x y : F} (hx : x ∈ (P0 h1 h2 hCn hH).1) (hy : y ∈ (P0 h1 h2 hCn hH).1) :
    valueAtDiscCentre h1 h2 hCn hH (x + y) = valueAtDiscCentre h1 h2 hCn hH x + valueAtDiscCentre h1 h2 hCn hH y :=
  v0_of h1 h2 hCn hH (APEv.val_add (valueAtDiscCentre_spec h1 h2 hCn hH hx) (valueAtDiscCentre_spec h1 h2 hCn hH hy))
theorem v0_mul {x y : F} (hx : x ∈ (P0 h1 h2 hCn hH).1) (hy : y ∈ (P0 h1 h2 hCn hH).1) :
    valueAtDiscCentre h1 h2 hCn hH (x * y) = valueAtDiscCentre h1 h2 hCn hH x * valueAtDiscCentre h1 h2 hCn hH y :=
  v0_of h1 h2 hCn hH (APEv.val_mul (valueAtDiscCentre_spec h1 h2 hCn hH hx) (valueAtDiscCentre_spec h1 h2 hCn hH hy))
theorem v0_alg (z : Ω) : valueAtDiscCentre h1 h2 hCn hH (algebraMap Ω F z) = z := v0_of h1 h2 hCn hH (APEv.val_const _ z)
theorem v0_t : valueAtDiscCentre h1 h2 hCn hH tj = 0 := v0_of h1 h2 hCn hH (P0_t h1 h2 hCn hH)
theorem taylorCoeff_succ₂ (x : F) (n : ℕ) : cf h1 h2 hCn hH x (n + 1) = cf h1 h2 hCn hH (stp h1 h2 hCn hH x) n := by
  unfold cf; rw [Function.iterate_succ_apply]
theorem taylorCoeff_zero₃ (x : F) : cf h1 h2 hCn hH x 0 = valueAtDiscCentre h1 h2 hCn hH x := rfl
theorem taylorQuotient_add {x y : F} (hx : x ∈ (P0 h1 h2 hCn hH).1) (hy : y ∈ (P0 h1 h2 hCn hH).1) :
    stp h1 h2 hCn hH (x + y) = stp h1 h2 hCn hH x + stp h1 h2 hCn hH y := by
  unfold stp; rw [v0_add h1 h2 hCn hH hx hy, map_add]; ring
theorem taylorQuotient_mul {x y : F} (hx : x ∈ (P0 h1 h2 hCn hH).1) (hy : y ∈ (P0 h1 h2 hCn hH).1) :
    stp h1 h2 hCn hH (x * y) = stp h1 h2 hCn hH x * y + algebraMap Ω F (valueAtDiscCentre h1 h2 hCn hH x) * stp h1 h2 hCn hH y := by
  unfold stp; rw [v0_mul h1 h2 hCn hH hx hy, map_mul]; ring
theorem stp_algebraMap (z : Ω) : stp h1 h2 hCn hH (algebraMap Ω F z) = 0 := by unfold stp; rw [v0_alg]; simp
theorem stp_parameter : stp h1 h2 hCn hH tj = 1 := by
  unfold stp; rw [v0_t, map_zero, sub_zero, div_self (t_ne h1 h2 hCn hH)]
theorem cf_zero₃ (n : ℕ) : cf h1 h2 hCn hH 0 n = 0 := by
  induction n with
  | zero => rw [taylorCoeff_zero₃, ← map_zero (algebraMap Ω F), v0_alg]
  | succ n ih => rw [taylorCoeff_succ₂, ← map_zero (algebraMap Ω F), stp_algebraMap, ih]
theorem taylorCoeff_add₂ : ∀ (n : ℕ) {x y : F}, IsRegularOverDisc M wj x → IsRegularOverDisc M wj y →
    cf h1 h2 hCn hH (x + y) n = cf h1 h2 hCn hH x n + cf h1 h2 hCn hH y n
  | 0, x, y, hx, hy => v0_add h1 h2 hCn hH (hx _ (discCentre_lies_over h1 h2 hCn hH)) (hy _ (discCentre_lies_over h1 h2 hCn hH))
  | n + 1, x, y, hx, hy => by
    rw [taylorCoeff_succ₂, taylorCoeff_succ₂, taylorCoeff_succ₂, taylorQuotient_add h1 h2 hCn hH (hx _ (discCentre_lies_over h1 h2 hCn hH)) (hy _ (discCentre_lies_over h1 h2 hCn hH))]
    exact taylorCoeff_add₂ n (isRegularOverDisc_stp h1 h2 hCn hH hx) (isRegularOverDisc_stp h1 h2 hCn hH hy)
theorem taylorCoeff_smul : ∀ (n : ℕ) (z : Ω) {x : F}, IsRegularOverDisc M wj x →
    cf h1 h2 hCn hH (algebraMap Ω F z * x) n = z * cf h1 h2 hCn hH x n
  | 0, z, x, hx => by
    rw [taylorCoeff_zero₃, taylorCoeff_zero₃, v0_mul h1 h2 hCn hH ((P0 h1 h2 hCn hH).2.1 z) (hx _ (discCentre_lies_over h1 h2 hCn hH)), v0_alg]
  | n + 1, z, x, hx => by
    rw [taylorCoeff_succ₂, taylorCoeff_succ₂, taylorQuotient_mul h1 h2 hCn hH ((P0 h1 h2 hCn hH).2.1 z) (hx _ (discCentre_lies_over h1 h2 hCn hH)), stp_algebraMap, zero_mul,
      zero_add, v0_alg]
    exact taylorCoeff_smul n z (isRegularOverDisc_stp h1 h2 hCn hH hx)
end C
section D
variable (h1 : M1) (h2 : M2) (hCn : ModelConstantsStatement) (hH : IsDiscParameter M k τ wj tj)
include h1 h2 hCn hH
theorem taylorCoeff_mul₂ : ∀ (n : ℕ) {x y : F}, IsRegularOverDisc M wj x → IsRegularOverDisc M wj y →
    cf h1 h2 hCn hH (x * y) n = ∑ i ∈ Finset.range (n + 1), cf h1 h2 hCn hH x i * cf h1 h2 hCn hH y (n - i)
  | 0, x, y, hx, hy => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, taylorCoeff_zero₃]
    exact v0_mul h1 h2 hCn hH (hx _ (discCentre_lies_over h1 h2 hCn hH)) (hy _ (discCentre_lies_over h1 h2 hCn hH))
  | n + 1, x, y, hx, hy => by
    have hx0 := hx _ (discCentre_lies_over h1 h2 hCn hH)
    have hy0 := hy _ (discCentre_lies_over h1 h2 hCn hH)
    have hsx := isRegularOverDisc_stp h1 h2 hCn hH hx
    have hsy := isRegularOverDisc_stp h1 h2 hCn hH hy
    rw [taylorCoeff_succ₂, taylorQuotient_mul h1 h2 hCn hH hx0 hy0,
      taylorCoeff_add₂ h1 h2 hCn hH n (isRegularOverDisc_mul₂ h1 h2 hCn hH hsx hy) (isRegularOverDisc_mul₂ h1 h2 hCn hH (isRegularOverDisc_algebraMap h1 h2 hCn hH _) hsy),
      taylorCoeff_mul₂ n hsx hy, taylorCoeff_smul h1 h2 hCn hH n _ hsy, Finset.sum_range_succ' _ (n + 1)]
    simp only [taylorCoeff_succ₂, taylorCoeff_zero₃, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    congr 2
    simp at hi
    omega
theorem taylorCoeff_algebraMap (z : Ω) (n : ℕ) : cf h1 h2 hCn hH (algebraMap Ω F z) n = if n = 0 then z else 0 := by
  rcases n with _ | n
  · simp [taylorCoeff_zero₃, v0_alg]
  · rw [taylorCoeff_succ₂, stp_algebraMap, cf_zero₃]
    simp
theorem taylorCoeff_parameter (n : ℕ) : cf h1 h2 hCn hH tj n = if n = 1 then 1 else 0 := by
  rcases n with _ | n
  · simp [taylorCoeff_zero₃, v0_t]
  · rw [taylorCoeff_succ₂, stp_parameter, ← map_one (algebraMap Ω F), taylorCoeff_algebraMap]
    simp
theorem eq_taylorCoeff_of_remainder {x : F} (c' : ℕ → Ω) (hx : IsRegularOverDisc M wj x)
    (h : ∀ N : ℕ, ∃ a', IsRegularOverDisc M wj a' ∧ x - ∑ n ∈ Finset.range N, algebraMap Ω F (c' n) * tj ^ n = tj ^ N * a') :
    c' = cf h1 h2 hCn hH x := by
  choose A hA hAe using h
  have hT := t_ne h1 h2 hCn hH
  have hrel : ∀ N, A N = algebraMap Ω F (c' N) + tj * A (N + 1) := by
    intro N
    have e1 := hAe N
    have e2 := hAe (N + 1)
    rw [Finset.sum_range_succ] at e2
    apply mul_left_cancel₀ (pow_ne_zero N hT)
    rw [← e1]
    rw [pow_succ] at e2
    linear_combination e2
  have hv : ∀ N, valueAtDiscCentre h1 h2 hCn hH (A N) = c' N := by
    intro N
    apply v0_of
    rw [hrel N]
    have h3 : Val (P0 h1 h2 hCn hH) (tj * A (N + 1)) 0 := LtL_D1_PtB.val_zero_mul (P0_t h1 h2 hCn hH) (hA (N + 1) _ (discCentre_lies_over h1 h2 hCn hH))
    simpa using APEv.val_add (APEv.val_const _ (c' N)) h3
  have hs : ∀ N, stp h1 h2 hCn hH (A N) = A (N + 1) := by
    intro N
    unfold stp
    rw [hv N]
    conv_lhs => rw [hrel N]
    field_simp
    ring
  have hA0 : A 0 = x := by simpa using (hAe 0).symm
  have hit : ∀ N, A N = (stp h1 h2 hCn hH)^[N] x := by
    intro N
    induction N with
    | zero => simpa using hA0
    | succ N ih => rw [Function.iterate_succ_apply', ← ih, hs]
  funext N
  rw [← hv N, hit N]
  rfl
end D
end LocalExpansionCoefficients
end PadicSections.G.LocalCurveModels
