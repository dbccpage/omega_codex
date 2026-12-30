import Gln.ForMathlib.Modular.Forms.Family
import Gln.ForMathlib.Modular.Forms.Hecke
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularForm Matrix Finset LaurentSeries SetLike
open ZMod (stdAddChar)
open scoped MatrixGroups

namespace Modular

noncomputable def deltaQuotient (X : MatInt) (τ : ℍ) : ℂ :=
  slash 12 X discriminant τ / discriminant τ

theorem deltaQuotient_ne_zero {X : MatInt} (hX : 0 < X.det) (τ : ℍ) : deltaQuotient X τ ≠ 0 := by
  simp [deltaQuotient, slash, hX.ne', discriminant_ne_zero, denom_ne_zero_of_det_pos hX τ]

theorem startsWith_deltaQuotient {a d m : ℕ} [NeZero m] (hm : a * d = m) {b : ℤ}
    {u : QSeriesFunction m} (hu : u = deltaQuotient !![(a : ℤ), b; 0, d]) :
    StartsWith u.series (a ^ 2 - m) (a ^ 12 * stdAddChar (a * b : ZMod m)) := by
  obtain ⟨ha, hd⟩ : 0 < a ∧ 0 < d := by simpa [← hm] using NeZero.pos m
  have := NeZero.of_pos ha
  set ζ := stdAddChar (a * b : ZMod m)
  let δ : QSeriesFunction m := (hasQExpansion_discriminant.comp_moebiusAct_upperTriangular (d := d)
    (NeZero.ne (a * a)) (by rw [one_mul, hm]) b).toQSeriesFunction
  have start : StartsWith δ.series (a * a) ζ := by
    simpa [δ, substXPow_coe] using (startsWith_discriminant.rescale (n := 1) ζ).substXPow (a * a)
  obtain rfl : u = (a ^ 12 : ℂ) • (δ * levelOneMonomial m 0 0 (-1)) := by
    ext τ
    simp [hu, δ, deltaQuotient, slash, hd.ne', field]
  simpa [sq,
    ← sub_eq_add_neg] using (start.mul (startsWith_levelOneMonomial m 0 0 (-1))).smul (a ^ 12)

noncomputable def deltaQuotientSum {m : ℕ} (i : ℕ) (Y : MatMod m) (τ : ℍ) : ℂ :=
  ∑ Z ∈ heckeReps m with reduce m Z * Y = 0, deltaQuotient Z τ * jInvariant (moebiusAct Z τ) ^ i

theorem exists_coe_eq_deltaQuotientSum (m : ℕ) [NeZero m] {i : ℕ} (hi : i ≤ 1) :
    ∃ u ∈ arithmeticForms m 0, (∀ Y, u Y = deltaQuotientSum i Y) ∧
      ∀ Y, PoleOrderLE (1 * m) (u Y).series := by
  let μ := levelOneMonomial m 0 0 1 * jFunction m ^ i
  have holomorphic : PoleOrderLE 0 μ.series := by
    simpa [μ] using ((startsWith_levelOneMonomial m 0 0 1).mul
      ((startsWith_jFunction m).pow i)).poleOrderLE (A := 0) (by nlinarith)
  let F (Y : MatMod m) := if Y = 0 then μ else 0
  have form : F ∈ arithmeticForms m (6 : ℕ) := by
    simpa [Pi.mul_def, Pi.pow_def] using! mul_mem_graded
      (indicator_mem_arithmeticForms (· = 0) fun _ _ => IsUnit.mul_right_eq_zero) <|
      mul_mem_graded (levelOneMonomial_mem_arithmeticForms 0 0 1)
        (pow_mem_graded i (levelOneMonomial_mem_arithmeticForms 3 0 (-1)))
  have F_holomorphic (Y) : PoleOrderLE 0 (F Y).series := by
    by_cases h : Y = 0 <;> simp [F, h, holomorphic, PoleOrderLE.zero]
  obtain ⟨χ, hχ, χ_eq : ∀ Y, χ Y = heckeOperator 6 F m Y, pole_le, -⟩ :=
    exists_heckeOperator form (NeZero.pos m)
  have χ_holomorphic (Y) : PoleOrderLE 0 (χ Y).series := by simpa using pole_le 0 F_holomorphic Y
  let δ := levelOneMonomial m 0 0 (-1)
  have δ_pole : PoleOrderLE m δ.series := (startsWith_levelOneMonomial m 0 0 (-1)).poleOrderLE
  have term (Z W τ) : slash 12 Z (F W) τ * (discriminant τ)⁻¹ =
      if W = 0 then deltaQuotient Z τ * jInvariant (moebiusAct Z τ) ^ i else 0 := by
    by_cases h : W = 0 <;> simp [F, h, μ, deltaQuotient, slash, field]
  have value (Y τ) : χ Y τ * δ τ = deltaQuotientSum i Y τ :=
    calc χ Y τ * δ τ
        = (∑ Z ∈ heckeReps m, slash 12 Z (F (reduce m Z * Y)) τ) * (discriminant τ)⁻¹ := by
          simp [δ, χ_eq, heckeOperator]
      _ = deltaQuotientSum i Y τ := by simp only [sum_mul, term, deltaQuotientSum, sum_filter]
  exact ⟨χ * fun _ => δ, mul_mem_graded hχ (levelOneMonomial_mem_arithmeticForms 0 0 (-1)),
    fun Y => funext (value Y), fun Y => by simpa using (χ_holomorphic Y).mul δ_pole⟩

variable {p : ℕ} [Fact p.Prime] {v : Fin 2 → ZMod p} {Y : MatMod p}

variable (v) in
noncomputable def lineUnit (Y : MatMod p) : ℍ → ℂ := deltaQuotientSum 0 (Y * replicateCol _ v)

variable (v) in
theorem exists_coe_eq_lineUnit : ∃ u ∈ arithmeticForms p 0, ∀ Y, u Y = lineUnit v Y :=
  have ⟨_, hu, u_eq, _⟩ := exists_coe_eq_deltaQuotientSum p zero_le_one
  ⟨_, hu.comp_mul_right _, fun _ => u_eq _⟩

theorem lineUnit_mem : lineUnit v ∈ arithmeticModularFunctions p :=
  (exists_coe_eq_lineUnit v).imp fun _ hu => ⟨hu.1, funext hu.2⟩

def lineUnitOrder (w : Fin 2 → ZMod p) : ℤ := if w 1 = 0 then p ^ 2 - p else 1 - p

variable (hv : v ≠ 0) (hY : Y.det ≠ 0)
include hv hY

theorem exists_lineUnit_eq : ∃ a b d :
    ℕ, a * d = p ∧ lineUnit v Y = deltaQuotient !![(a : ℤ), b; 0, d] ∧
    a = if (Y *ᵥ v) 1 = 0 then p else 1 := by
  obtain ⟨Z, hZ, entry, kills⟩ :=
    exists_mem_heckeReps_mulVec_eq_zero_iff (mt (eq_zero_of_mulVec_eq_zero hY) hv)
  obtain ⟨a, b, d, det_eq, -, rfl⟩ := (mem_heckeReps (NeZero.pos p)).1 hZ
  refine ⟨a, b, d, det_eq, funext fun τ => ?_, Nat.cast_injective entry⟩
  simp only [lineUnit, deltaQuotientSum, ← replicateCol_mulVec, replicateCol_eq_zero, kills,
    filter_heckeReps_eq hZ, sum_singleton, pow_zero, mul_one]

theorem lineUnit_ne_zero (τ : ℍ) : lineUnit v Y τ ≠ 0 := by
  obtain ⟨a, b, d, det_eq, unit_eq, -⟩ := exists_lineUnit_eq hv hY
  exact unit_eq ▸ deltaQuotient_ne_zero (by simp [← Nat.cast_mul, det_eq, NeZero.pos]) τ

theorem startsWith_lineUnit {u : QSeriesFunction p} (hu : u = lineUnit v Y) : ∃ b : ZMod p,
    StartsWith u.series (lineUnitOrder (Y *ᵥ v))
    (if (Y *ᵥ v) 1 = 0 then p ^ 12 else stdAddChar b) := by
  obtain ⟨a, b, d, det_eq, unit_eq, a_eq⟩ := exists_lineUnit_eq hv hY
  have start := startsWith_deltaQuotient det_eq (hu.trans unit_eq)
  refine ⟨b, ?_⟩
  unfold lineUnitOrder
  split_ifs at a_eq ⊢ <;> simpa [a_eq] using start

theorem poleOrderLE_lineUnit_mul_pow {u : QSeriesFunction p} (hu : u = lineUnit v Y) :
    PoleOrderLE ((p * p ^ 2 : ℕ) * p)
      (u * jFunction p ^ (p - 1) * (u ^ p * jFunction p - jFunction p ^ p) ^ p ^ 2).series := by
  obtain ⟨b, start⟩ := startsWith_lineUnit hv hY hu
  have hJ := startsWith_jFunction p
  simp only [map_mul, map_pow, map_sub]
  set J := (jFunction p).series
  have power (k : ℕ) : StartsWith (J ^ k) (-(k * p)) 1 := by simpa using hJ.pow k
  have one_le : 1 ≤ p := NeZero.one_le
  by_cases on_line : (Y *ᵥ v) 1 = 0 <;> simp only [lineUnitOrder, on_line, reduceIte] at start
  ·
    have regular : PoleOrderLE 0 (u.series * J ^ (p - 1)) :=
      (start.mul (power _)).poleOrderLE (by push_cast [one_le]; linarith)
    have pole_le : PoleOrderLE (p * p) (u.series ^ p * J) :=
      ((start.pow p).mul hJ).poleOrderLE (by nlinarith [mul_le_mul_left one_le p])
    have ε_pole : PoleOrderLE (p * p) (u.series ^ p * J - J ^ p) := pole_le.sub (power p).eq_zero
    exact (regular.mul (ε_pole.pow _)).mono (by grind)
  ·
    have pole_le : PoleOrderLE (p ^ 2) (u.series * J ^ (p - 1)) :=
      (start.mul (power _)).poleOrderLE (by push_cast [one_le]; linarith)
    have monic : StartsWith (u.series ^ p * J) (-(p * p)) 1 := by
      simpa [← AddChar.map_nsmul_eq_pow, mul_sub, ← sub_eq_add_neg] using (start.pow p).mul hJ
    have ε_pole : PoleOrderLE (p * p - 1) (u.series ^ p * J - J ^ p) :=
      monic.poleOrderLE_sub (power p)
    exact (pole_le.mul (ε_pole.pow _)).mono (by push_cast; linarith)

omit hY in
theorem lineUnit_dichotomy_of_jInvariant_notMem {O : ValuationSubring ℂ} {τ : ℍ}
    (pole : jInvariant τ ∉ O) :
    lineUnit v 1 τ * jInvariant τ ^ (p - 1) ∈ O ∨
      O.valuation (lineUnit v 1 τ ^ p * jInvariant τ) = O.valuation (jInvariant τ ^ p) := by
  obtain ⟨u, hu, u_eq⟩ := exists_coe_eq_lineUnit v
  let M := p ^ 2
  let J (_ : MatMod p) := jFunction p
  have form : IsArithmeticForm 0 (u * J ^ (p - 1) * (u ^ p * J - J ^ p) ^ M) := by
    have u_mem : u ∈ GradeZero.subring (arithmeticForms p) := hu
    have j_mem : J ∈ GradeZero.subring (arithmeticForms p) := by
      simpa using! levelOneMonomial_mem_arithmeticForms (N := p) 3 0 (-1)
    have ε_mem := sub_mem (mul_mem (pow_mem u_mem p) j_mem) (pow_mem j_mem p)
    exact mul_mem (mul_mem u_mem (pow_mem j_mem _)) (pow_mem ε_mem M)
  set y := lineUnit v 1 τ
  set j := jInvariant τ
  have one_lt : 1 < O.valuation j := by rwa [← O.valuation_le_one_iff, not_le] at pole
  have bound : O.valuation (y * j ^ (p - 1)) * O.valuation (y ^ p * j - j ^ p) ^ M ≤
      O.valuation (j ^ p) ^ M := by
    have value_le := valuation_apply_le_max_jInvariant_pow form.coe_mem_weightZeroForms
      (form.mem_coeffSubring_valuationSubring O ·)
      (fun g => poleOrderLE_lineUnit_mul_pow hv (by simp) (u_eq g)) 1 τ
    simpa [u_eq, J, j, y, max_eq_right one_lt.le, pow_mul] using value_le
  refine or_iff_not_imp_right.2 fun ne => O.mem_of_valuation_le_one _ ?_
  have large : O.valuation (j ^ p) ≤ O.valuation (y ^ p * j - j ^ p) :=
    not_lt.1 (mt O.valuation.map_eq_of_sub_lt ne)
  grw [← large] at bound
  exact (mul_le_iff_le_one_left (by simp [pow_pos, zero_lt_one.trans one_lt])).1 bound

end Modular
