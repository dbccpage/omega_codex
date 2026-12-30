import Gln.ForMathlib.Polynomial.ProjectiveLine.StandardNodes
import Gln.GaussianModel.AbcAndZeta.Zeta.ApproximateHeightBound
later_mathlib

open Finset NumberField ParabolicBundle PowerSeries
open scoped NNReal House
open MvPolynomial (isHomogeneous_X isHomogeneous_X_pow)

noncomputable section

variable {K : Type} [Field K] [NumberField K]

namespace PoleDiscs

theorem sizeLE_C_one {r} {ε : 𝓞 K} (root : ε ^ 4 = 1) : SizeLE r (C ε) 1 :=
  have power : house (ε : K) ^ 4 = 1 := by
    have house_pow (α : K) (i : ℕ) : house (α ^ i) = house α ^ i := by
      simp only [house_eq_sup', map_pow, nnnorm_pow, ← NNReal.coe_pow, NNReal.coe_inj]
      exact (Finset.apply_sup'_eq_sup'_comp _ (· ^ i) (pow_left_mono i).map_sup).symm
    rw [← house_pow, show (ε : K) ^ 4 = 1 from mod_cast root]
    simp [house]
  (sizeLE_C ε).mono ((pow_le_one_iff_of_nonneg (house_nonneg _) four_ne_zero).1 power.le)

theorem exists_sizeLE_quotient {r a b : ℝ≥0} (ab : (a * b : ℝ) = 2) {t : (𝓞 K)⟦X⟧}
    (le : SizeLE r t (1 + a)⁻¹) (zero : constantCoeff t = 0) {ε : 𝓞 K} (root : ε ^ 4 = 1) :
    ∃ χ, SizeLE r χ (1 + b) ∧ (1 - C ε * t) * χ = 1 + C ε * t := by
  have pos : (0 : ℝ) < a := pos_of_mul_pos_left (by linarith) b.coe_nonneg
  have turned : SizeLE r (C ε * t) (1 + a)⁻¹ := by simpa using (sizeLE_C_one root).mul le
  obtain ⟨u, u_le, inverse⟩ :=
    turned.exists_inverse (by simp [zero]) (inv_lt_one_of_one_lt₀ (by linarith))
  have bound : (1 + (1 + a : ℝ)⁻¹) * (1 - (1 + a : ℝ)⁻¹)⁻¹ = 1 + b := by grind
  exact ⟨_, bound ▸ ((sizeLE_C_one (one_pow 4)).add turned).mul u_le,
    by rw [mul_left_comm, inverse]; simp⟩

theorem exists_eq_X_mul_one_add_sq {a : ℝ≥0} (le_one : a ≤ 1) :
    ∃ t : (𝓞 K)⟦X⟧, t = X * (1 + t * t) ∧ SizeLE (a / 2) t a := by
  let f : ℕ⟦X⟧ →+* (𝓞 K)⟦X⟧ := (expand 2 two_ne_zero).toRingHom.comp (map (Nat.castRingHom _))
  have catalan : f catalanSeries ^ 2 * X ^ 2 + 1 = f catalanSeries := by
    simpa [f] using congrArg f catalanSeries_sq_mul_X_add_one
  obtain ⟨t, eq⟩ : ∃ t : (𝓞 K)⟦X⟧, t = X * (C 1 + t * t) :=
    ⟨X * f catalanSeries, by linear_combination (norm := (simp; ring)) -X * catalan⟩
  refine ⟨t, eq, fun n => ?_⟩
  induction n with
  | zero => exact a.coe_nonneg
  | succ n ih =>
    calc majorant (a / 2) (n + 1) t = (a / 2 : ℝ≥0) * majorant (a / 2) n (C 1 + t * t) := by
          rw [← majorant_succ_X_mul, ← eq]
      _ ≤ (a / 2 : ℝ≥0) * (1 + 1 * 1) := by
        have t_le : majorant (a / 2) n t ≤ 1 := ih.trans le_one
        grw [map_add_le_add, map_mul_le_mul, t_le, t_le, sizeLE_C_one (by simp) n]
      _ = a := by norm_num

theorem exists_sizeLE_of_pow_four_eq {ζ η t : (𝓞 K)⟦X⟧} (roots : ζ ^ 4 = η ^ 4)
    (t_eq : t = X * (1 + t * t)) {s : ℝ≥0} (two_le : 2 ≤ s) : ∃ χ, SizeLE s⁻¹ χ (s / s) ∧
      2 * ((η + η * t) ^ 2 + ζ ^ 2 * (1 - t) ^ 2) * X =
        ((η + η * t) ^ 2 - ζ ^ 2 * (1 - t) ^ 2) * χ := by
  obtain same | other : ζ ^ 2 = η ^ 2 ∨ ζ ^ 2 = -η ^ 2 :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination roots)
  · refine ⟨1, sizeLE_one (one_le_two.trans two_le), ?_⟩
    rw [same]
    linear_combination -4 * η ^ 2 * t_eq
  · have four_le : ‖(4 : 𝓞 K)‖ * (s : ℝ)⁻¹ ^ 2 ≤ s / s := by
      rify at two_le
      rw [show ‖(4 : 𝓞 K)‖ = 4 by simpa using! house_intCast (K := K) 4]
      field_simp
      nlinarith
    refine ⟨C 4 * X ^ 2, (sizeLE_monomial 2 4).mono four_le, ?_⟩
    rw [other, map_ofNat]
    linear_combination 8 * η ^ 2 * X * t_eq

variable {I : 𝓞 K} (sq_eq : I ^ 2 = -1) {a b : ℝ≥0} (ab : (a * b : ℝ) = 2)

local notation "ε" => fourthRoot I
local notation "π" => fun v => Option.elim v (OnePoint.some 0) (fourthRoots sq_eq)
local notation "σ" v:max => Option.elim v (1 + a) fun _ : Fin 4 => 2 * (1 + b)
local notation "x" => (MvPolynomial.X 0 : (𝓞 K)[X,Y])
local notation "y" => (MvPolynomial.X 1 : (𝓞 K)[X,Y])
local notation "q" e:max => x ^ 2 + MvPolynomial.C e * y ^ 2
local notation "α" v:max => Option.elim v y fun v => MvPolynomial.C 2 * (q (ε v ^ 2))
local notation "β" v:max => Option.elim v x fun v => q (-ε v ^ 2)

variable (I) in
def quadrantDisc (t : (𝓞 K)⟦X⟧) (w : Option (Fin 4)) : (𝓞 K)[X,Y] →ₐ[𝓞 K] (𝓞 K)⟦X⟧ :=
  (Polynomial.aeval (w.elim X fun _ => t)).comp (expansion (w.elim 1 fun w => !![ε w, ε w; -1, 1]))

include sq_eq ab

theorem exists_sizeLE_quadrantDisc {t : (𝓞 K)⟦X⟧} (t_eq : t = X * (1 + t * t))
    (t_le : SizeLE (2 * (1 + b))⁻¹ t (1 + b)⁻¹) : ∀ v w, ∃ χ, SizeLE (σ w)⁻¹ χ ((σ v :) / (σ w :)) ∧
      quadrantDisc I t w (α v) * X = quadrantDisc I t w (β v) * χ := by
  have root := fourthRoot_pow_four sq_eq
  have power (v) : C (ε v) ^ 4 = (1 : (𝓞 K)⟦X⟧) := by simpa using congrArg C (root v)
  rintro (_ | v) (_ | w)
  ·
    exact ⟨1, sizeLE_one le_self_add, by simp [quadrantDisc]⟩
  ·
    set r := (2 * (1 + b))⁻¹ with r_eq
    have zero : constantCoeff t = 0 := by simpa using congrArg constantCoeff t_eq
    obtain ⟨χ, χ_le, eq⟩ : ∃ χ, SizeLE r χ (1 + a) ∧ (1 + t) * χ = 1 - t := by
      simpa [sub_eq_add_neg] using exists_sizeLE_quotient ((mul_comm ..).trans ab) t_le zero
        (show (-1) ^ 4 = 1 by norm_num)
    have bound : SizeLE r (C (ε w ^ 3) * χ * X) (1 * (1 + a) * r) :=
      ((sizeLE_C_one (by grind)).mul χ_le).mul (sizeLE_X r)
    have identity := calc (1 - t) * X
      _ = C (ε w) ^ 4 * ((1 + t) * χ) * X := by rw [power, eq, one_mul]
      _ = (C (ε w) + C (ε w) * t) * (C (ε w) ^ 3 * χ * X) := by ring
    refine ⟨_, bound.mono (by simp [r_eq, field]), ?_⟩
    simpa [quadrantDisc, expansion, smul_eq_C_mul, sub_eq_add_neg] using identity
  ·
    set r := (1 + a)⁻¹ with r_eq
    have sq_le : SizeLE r (X ^ 2 : (𝓞 K)⟦X⟧) r :=
      ((sizeLE_X r).pow 2).mono (mod_cast pow_le_of_le_one zero_le (by simp [r]) two_ne_zero)
    obtain ⟨χ, χ_le, eq⟩ :
        ∃ χ, SizeLE r χ (1 + b) ∧ (1 - C (ε v) ^ 2 * X ^ 2) * χ = 1 + C (ε v) ^ 2 * X ^ 2 := by
      simpa using exists_sizeLE_quotient ab sq_le (by simp) (show (ε v ^ 2) ^ 4 = 1 by grind)
    have two : ‖(-2 : 𝓞 K)‖ = 2 := by simpa using! house_intCast (K := K) 2
    have bound : SizeLE r (C (-2) * χ * X) (2 * (1 + b) * r) :=
      (((sizeLE_C _).mono two.le).mul χ_le).mul (sizeLE_X r)
    have identity := calc 2 * (X ^ 2 + C (ε v) ^ 2) * X
      _ = 2 * C (ε v) ^ 2 * (1 + C (ε v) ^ 2 * X ^ 2) * X := by grind only [power v]
      _ = 2 * C (ε v) ^ 2 * ((1 - C (ε v) ^ 2 * X ^ 2) * χ) * X := by rw [eq]
      _ = (X ^ 2 + -C (ε v) ^ 2) * (-2 * χ * X) := by grind only [power v]
    refine ⟨_, bound.mono (by simp [r_eq, field]), ?_⟩
    simpa [quadrantDisc, map_ofNat] using identity
  ·
    have roots : C (ε v) ^ 4 = C (ε w) ^ 4 := by rw [power, power]
    have two_le : 2 ≤ 2 * (1 + b) := le_mul_of_one_le_right' le_self_add
    simpa [quadrantDisc, map_ofNat, expansion, smul_eq_C_mul, sub_eq_add_neg] using
      exists_sizeLE_of_pow_four_eq roots t_eq two_le

theorem nonempty_fourthRoots : Nonempty (PoleDiscs π (σ ·)) := by
  obtain ⟨t, t_eq, t_le⟩ :
      ∃ t : (𝓞 K)⟦X⟧, t = X * (1 + t * t) ∧ SizeLE (2 * (1 + b))⁻¹ t (1 + b)⁻¹ := by
    simpa [div_eq_mul_inv] using exists_eq_X_mul_one_add_sq (K := K) (a := (1 + b)⁻¹) (by simp)
  have zero : constantCoeff t = 0 := by simpa using congrArg constantCoeff t_eq
  let γ (v : Option (Fin 4)) := v.elim ((q 1) * (q (-1))) fun v => x * (q (ε v ^ 2))
  have denominator (v) : ∏ w, localParameter (π w) = (β v) * γ v := by
    have sq : .C I ^ 2 = (-1 : (𝓞 K)[X,Y]) := by simpa using congrArg MvPolynomial.C sq_eq
    fin_cases v <;> simp [γ, Fin.prod_univ_four, fourthRoots, localParameter, evalLocalParameter,
      MvPolynomial.smul_eq_C_mul] <;> grind
  have degree (e) : (q e).IsHomogeneous 2 :=
    (isHomogeneous_X_pow ..).add ((isHomogeneous_X_pow ..).C_mul e)
  have homogeneous : ∀ v, ((α v) * γ v).IsHomogeneous 5
    | none => (isHomogeneous_X _ 1).mul ((degree 1).mul (degree (-1)))
    | some v => ((degree (ε v ^ 2)).C_mul 2).mul ((isHomogeneous_X _ 0).mul (degree (ε v ^ 2)))
  have value : ∀ v, valueAt (π v) ((α v) * γ v) = v.elim (-1) fun v => 8 * ε v ^ 5
    | none => by simp [γ]
    | some v => by
      simp [γ, fourthRoots]
      ring
  have root_ne (v) : ε v ≠ 0 := ne_zero_pow four_ne_zero (by simp [fourthRoot_pow_four sq_eq v])
  let disc := quadrantDisc I t
  have bounds (v w) : ∃ χ, SizeLE (σ w)⁻¹ χ ((σ v :) / (σ w :)) ∧
      disc w ((α v) * γ v) * X = disc w (∏ u, localParameter (π u)) * χ := by
    obtain ⟨χ, χ_le, eq : disc w (α v) * X = disc w (β v) * χ⟩ :=
      exists_sizeLE_quadrantDisc sq_eq ab t_eq t_le v w
    refine ⟨χ, χ_le, ?_⟩
    rw [denominator v, map_mul, map_mul]
    linear_combination disc w (γ v) * eq
  exact ⟨{
    numerator v := (α v) * γ v
    disc
    injective :=
      Option.injective_iff.2 ⟨(fourthRoots sq_eq).injective, zero_notMem_range_fourthRoots sq_eq⟩
    one_le_size
      | none => le_self_add
      | some _ => one_le_mul one_le_two le_self_add
    isHomogeneous_numerator := homogeneous
    valueAt_numerator_ne_zero
      | none => (value none).trans_ne (by simp)
      | some v => (value (some v)).trans_ne (by simp [root_ne])
    constantCoeff_disc_X := by
      simp [disc, quadrantDisc, Option.forall, zero, fourthRoots, expansion]
    exists_sizeLE_disc
      | none, _ => (sizeLE_X _).exists_aeval _
      | some _, _ => t_le.exists_aeval _
    exists_sizeLE := bounds }⟩

end PoleDiscs

theorem FiltrationCone.height_harderNarasimhanFibre_fourMarkedPoints_le {A : FiltrationCone K} {I : 𝓞 K}
    (sq_eq : I ^ 2 = -1) {z : Fin 4 → A} {D : Fin 4 → ℝ} (hz : ∀ v, HeightLE (z v) (D v)) {N : ℕ}
    (three_le : 3 ≤ N) :
    letI h := harderNarasimhanFibre (fourMarkedPoints K) z (I : K)
    HeightLE h (∑ v, D v + ((Real.log 2 / 2 + 1 / N) * ∑ v, ‖z v‖ ^ 2 + Real.log N * ‖h‖ ^ 2)) := by
  classical
  have sq_eq' : (I : K) ^ 2 = -1 := mod_cast sq_eq
  obtain ⟨γ, nodes, centre⟩ := exists_smul_fourthRoots sq_eq'
  rw [← centre, ← harderNarasimhanFibre_mobius _ _ _ γ nodes]
  rify at three_le
  obtain ⟨Λ⟩ := PoleDiscs.nonempty_fourthRoots sq_eq (a := N) (b := 2 / N) (by simp [field])
  have node := calc Real.log (2 * (1 + 2 / N)) / 2
    _ ≤ (Real.log 2 + (1 + 2 / N - 1)) / 2 := by
        grw [Real.log_mul two_ne_zero (by positivity),
          Real.log_le_sub_one_of_pos (x := 1 + 2 / N) (by positivity)]
    _ = Real.log 2 / 2 + 1 / N := by ring
  have point := calc Real.log (1 + N) / 2
    _ ≤ Real.log (N ^ 2) / 2 := by grw [show (1 + N : ℝ) ≤ N ^ 2 by nlinarith]
    _ = Real.log N := by simp
  have integral (v) : fourthRoots sq_eq' v = (fourthRoots sq_eq v).map (algebraMap _ K) := by
    fin_cases v <;> rfl
  have off := zero_notMem_range_fourthRoots sq_eq'
  intro M
  grw [← node, ← point, mul_sum, mul_zero, add_zero, ← add_assoc, ← sum_add_distrib]
  simpa only [Pi.zero_apply, sub_zero] using! lipschitzHeight_harderNarasimhanFibre_le_of_poleDiscs
    (Λ := M) (T := 0) (s := 0) integral off Λ (hz · |>.mem_closure)
