import Gln.ForMathlib.Modular.Forms.Arithmetic
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane Matrix Finset Function.Periodic
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

namespace Modular

open QSeriesFunction (series)

variable {N a k w : ℕ} [NeZero N] {f : MatMod N → QSeriesFunction N}

noncomputable def heckeCoeff (a : ℕ) (k : ZMod N) (φ : MatMod N → ℂ⸨X⸩) (n : ℤ)
    (Y : MatMod N) : ℂ :=
  a / N * ∑ b, (φ (!![k, b; 0, a] * Y)).coeff (a * n) * stdAddChar (b * n : ZMod N)

section Coefficients

variable {w : ℤ} (hf : f ∈ forms N (MatMod N) w) (Y : MatMod N)
include hf

theorem coeff_shift (k b a : ZMod N) (m : ℤ) : (f (!![k, b; 0, a] * Y)).series.coeff m =
    stdAddChar (m : ZMod N) * (f (!![k, a + b; 0, a] * Y)).series.coeff m := by
  have shift : !![k, a + b; 0, a] * Y = !![1, 1; 0, 1] * (!![k, b; 0, a] * Y) := by
    simp [← mul_assoc, mul_fin_two, add_comm, -cons_mul]
  simpa only [shift, one_mul] using! coeff_series_eq_stdAddChar_mul hf
    (g := ⟨!![1, 1; 0, 1], by simp⟩) rfl _ m

theorem heckeCoeff_eq (k : ZMod N) (n : ℤ) : heckeCoeff a k (series ∘ f) n Y =
    ∑ b ∈ range a, (f (!![k, b; 0, a] * Y)).series.coeff (a * n) * stdAddChar (b * n : ZMod N) := by
  let term (b : ZMod N) :=
    (f (!![k, b; 0, a] * Y)).series.coeff (a * n) * stdAddChar (b * n : ZMod N)
  have periodic (b) : term (b + a) = term b := by
    simp [term, coeff_shift hf Y k b, add_mul, AddChar.map_add_eq_mul, add_comm b, -cons_mul]
    ring
  have mean : N * ∑ b ∈ range a, term b = a * ∑ b, term b := by
    simpa using nsmul_sum_range_zmod periodic
  rw [heckeCoeff, div_mul_eq_mul_div, div_eq_iff (NeZero.ne _), mul_comm _ (N : ℂ), mean]
  rfl

theorem hasSum_heckeCoeff (hk : 0 < k) (ha : 0 < a) (τ : ℍ) :
    HasSum (fun n : ℤ => heckeCoeff a k (series ∘ f) n Y * qParam N τ ^ (k * n))
      (∑ b ∈ range a,
      f (reduce N !![(k : ℤ), b; 0, a] * Y) (moebiusAct !![(k : ℤ), b; 0, a] τ)) := by
  have := NeZero.of_pos ha
  let y := qParam (N * a : ℕ) τ ^ k
  let c (m : ℤ) (b : ℕ) :=
    (f (!![(k : ZMod N), b; 0, a] * Y)).series.coeff m * stdAddChar (b * m : ZMod (N * a))
  let value (b : ℕ) := f (reduce N !![(k : ℤ), b; 0, a] * Y) (moebiusAct !![(k : ℤ), b; 0, a] τ)
  have term (b) : HasSum (fun m : ℤ => c m b * y ^ m) (value b) := by
    refine ((f _).hasQExpansion _).congr_fun fun m => ?_
    rw [qParam_moebiusAct_upperTriangular (e := 1) (M := N * a) (by positivity) (by simp),
      eta_fin_two (reduce N _)]
    simp [c, y, mul_zpow, ← AddChar.map_zsmul_eq_zpow, mul_comm (m : ZMod (N * a)), mul_assoc,
      -cons_mul]
  have periodic (m) : (c m).Periodic a := fun b => by
    simp [c, coeff_shift hf Y k b, add_mul, AddChar.map_add_eq_mul, stdAddChar_natCast_mul,
      add_comm b, -cons_mul]
    ring
  have rotate (m b) : c m (N + b) = stdAddChar ((N * m : ℤ) : ZMod (N * a)) * c m b := by
    simp [c, add_mul, AddChar.map_add_eq_mul, -cons_mul]
    ring
  have vanishes (m) (hm : ¬(a : ℤ) ∣ m) : ∑ b ∈ range a, c m b = 0 := by
    have fixed : ∑ b ∈ range a, c m b = ∑ b ∈ range a, c m (N + b) :=
      ((periodic m).sum_range_add_left N).symm
    exact eq_zero_of_eq_stdAddChar_mul (N := N * a) (m := N * m)
      (by simpa [mul_dvd_mul_iff_left, NeZero.ne]) (by simpa only [rotate, ← mul_sum] using fixed)
  have total : HasSum (fun m : ℤ => if (a : ℤ) ∣ m then (∑ b ∈ range a, c m b) * y ^ m else 0)
      (∑ b ∈ range a, value b) :=
    (hasSum_sum fun b _ => term b).congr_fun (by simp +contextual [← sum_mul, vanishes])
  have y_pow : y ^ a = qParam N τ ^ k := by
    simp only [y, qParam, ← Complex.exp_nat_mul]
    exact congrArg _ (by push_cast; field [NeZero.ne (a : ℂ)])
  have phase (b : ℕ) (n : ℤ) :
      stdAddChar (b * (a * n) : ZMod (N * a)) = stdAddChar (b * n : ZMod N) := by
    simpa [mul_left_comm] using stdAddChar_natCast_mul (N := N) a (b * n)
  simpa [heckeCoeff_eq hf, c, _root_.zpow_mul, y_pow, phase, -cons_mul] using
    (hasSum_ite_dvd_iff (NeZero.ne (a : ℤ))).1 total

end Coefficients

noncomputable def slash (w : ℕ) (X : MatInt) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (X.det / (X 1 0 * (τ : ℂ) + X 1 1)) ^ w * f (moebiusAct X τ)

theorem slash_mul (X : MatInt) {Y : MatInt} (hY : 0 < Y.det) (f : ℍ → ℂ) :
    slash w (X * Y) f = slash w Y (slash w X f) := by
  ext τ
  simp only [slash, row_mul_of_det_pos _ hY, moebiusAct_mul _ hY, det_mul, Int.cast_mul,
    mul_div_mul_comm]
  ring

theorem denom_pow_mul_slash (g : SL(2, ℤ)) (f : ℍ → ℂ) (τ : ℍ) :
    denom g τ ^ w * slash w g f τ = f (g • τ) := by
  simp [slash, moebiusAct_coe, ← ModularGroup.denom_apply, denom_ne_zero]

variable (w f) in
noncomputable def heckeOperator (M : ℕ) (Y : MatMod N) (τ : ℍ) : ℂ :=
  ∑ Z ∈ heckeReps M, slash (2 * w) Z (f (reduce N Z * Y)) τ

omit [NeZero N] in
theorem heckeOperator_smul (hf : f ∈ forms N (MatMod N) w) {M : ℕ} (hM : 0 < M) (g : SL(2, ℤ))
    (Y : MatMod N)
    (τ : ℍ) : heckeOperator w f M (reduce N g * Y) (g • τ) =
      (denom g τ ^ 2) ^ w * heckeOperator w f M Y τ := by
  let Φ (Z : MatInt) := slash (2 * w) Z (f (reduce N Z * Y)) τ
  have fixed (γ : SL(2, ℤ)) (X) : slash (2 * w) γ (f (reduce N γ * X)) = f X := funext fun τ =>
    mul_left_cancel₀ (pow_ne_zero (2 * w) (denom_ne_zero γ τ)) <| by
      rw [denom_pow_mul_slash, apply_smul_of_mem_forms hf, pow_mul, zpow_natCast]
  have coset (γ : SL(2, ℤ)) (Z : MatInt) (hZ : Z.det = M) : Φ (γ * Z) = Φ Z := by
    simp only [Φ, slash_mul γ (Y := Z) (by omega), reduce_mul, mul_assoc, fixed]
  calc _ = ∑ Z ∈ heckeReps M, denom g τ ^ (2 * w) * Φ (Z * g) := sum_congr rfl fun Z _ => by
        simp only [Φ, slash_mul Z (Y := g) (by simp), denom_pow_mul_slash, reduce_mul, mul_assoc]
    _ = _ := by rw [← mul_sum, sum_heckeReps_mul hM coset, heckeOperator, pow_mul]

theorem map_heckeCoeff {w : ℤ} (hf : f ∈ arithmeticForms N w) (σ : ℂ ≃+* ℂ) (k : ZMod N) (n : ℤ)
    (Y : MatMod N) : σ (heckeCoeff a k (series ∘ f) n Y) =
      heckeCoeff a k (series ∘ f) n (!![cyclotomicExponent N σ, 0; 0, 1] * Y) := by
  set s := cyclotomicExponent N σ
  have map_coeff (X) (l : ℤ) : σ ((f X).series.coeff l) = (f (!![s, 0; 0, 1] * X)).series.coeff l :=
    congr(($(hf.isConjugate σ X)).coeff l)
  simp only [heckeCoeff, map_mul, map_div₀, map_sum, map_natCast, Function.comp, map_coeff,
    map_stdAddChar, ← mul_assoc]
  refine congrArg (_ * ·) <|
    Fintype.sum_bijective (s • ·) (isUnit_cyclotomicExponent N σ).smul_bijective _ _ fun b => ?_
  simp [s, mul_comm]

theorem exists_heckeOperator (hf : f ∈ arithmeticForms N w) {M : ℕ} (hM : 0 < M) :
    ∃ η ∈ arithmeticForms N w, (∀ Y, η Y = heckeOperator w f M Y) ∧
      (∀ A : ℕ, (∀ Y, (f Y).series.PoleOrderLE A) → ∀ Y, (η Y).series.PoleOrderLE (A * M)) ∧
      ∀ Y l, (η Y).series.coeff l = ∑ x ∈ M.divisorsAntidiagonal with (x.1 : ℤ) ∣ l,
        x.1 ^ (2 * w) * heckeCoeff x.2 x.1 (series ∘ f) (l / x.1) Y := by
  have pos {k a : ℕ} (mem : (k, a) ∈ M.divisorsAntidiagonal) : 0 < k ∧ 0 < a := by
    simpa [pos_iff_ne_zero] using Nat.ne_zero_of_mem_divisorsAntidiagonal mem
  let c (Y : MatMod N) (l : ℤ) := ∑ x ∈ M.divisorsAntidiagonal with (x.1 : ℤ) ∣ l,
    x.1 ^ (2 * w) * heckeCoeff x.2 x.1 (series ∘ f) (l / x.1) Y
  have vanishes (A : ℕ) (pole_le : ∀ Y, (f Y).series.PoleOrderLE A) (Y) (l : ℤ)
      (hl : l < -(A * M)) : c Y l = 0 := sum_eq_zero fun (k, a) hx => by
    have mem := (mem_filter.1 hx).1
    have k_le : k ≤ M := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal mem)
    have lt : l / k < -A := Int.ediv_lt_of_lt_mul (mod_cast (pos mem).1) (by nlinarith)
    have zero (X : MatMod N) : (f X).series.coeff (a * (l / k)) = 0 :=
      pole_le X _ (by nlinarith [(pos mem).2])
    simp [heckeCoeff, zero]
  have expansion (Y) (τ : ℍ) :
      HasSum (fun l => c Y l * qParam N τ ^ l) (heckeOperator w f M Y τ) := by
    have diagonal {k a : ℕ} (hk : 0 < k) (ha : 0 < a) :
        HasSum (fun l : ℤ => if (k : ℤ) ∣ l then
            k ^ (2 * w) * heckeCoeff a k (series ∘ f) (l / k) Y * qParam N τ ^ l else 0)
          (∑ b ∈ range a, slash (2 * w) !![k, b; 0, a] (f (reduce N !![k, b; 0, a] * Y)) τ) := by
      have slash_eq (b : ℕ) (g : ℍ → ℂ) :
          slash (2 * w) !![k, b; 0, a] g τ = k ^ (2 * w) * g (moebiusAct !![k, b; 0, a] τ) := by
        simp [slash, ha.ne']
      have k_ne : (k : ℤ) ≠ 0 := mod_cast hk.ne'
      rw [hasSum_ite_dvd_iff k_ne]
      simpa only [slash_eq, Int.mul_ediv_cancel_left _ k_ne, ← mul_sum, mul_assoc] using
        (hasSum_heckeCoeff hf.mem_forms Y hk ha τ).mul_left ((k : ℂ) ^ (2 * w))
    rw [heckeOperator, sum_heckeReps]
    simpa only [c, sum_filter, sum_mul, ite_mul, zero_mul] using
      hasSum_sum fun x mem => (pos mem).elim diagonal
  have integral (Y l) : c Y l ∈ cyclotomicIntegers N := by
    simp only [c, heckeCoeff_eq hf.mem_forms]
    exact sum_mem fun x _ => mul_mem (pow_mem (natCast_mem _ _) _) <|
      sum_mem fun b _ => mul_mem (hf.mem_coeffSubring _ _) (stdAddChar_mem_cyclotomicIntegers _)
  have conjugate (σ : ℂ ≃+* ℂ) (Y l) :
      σ (c Y l) = c (!![cyclotomicExponent N σ, 0; 0, 1] * Y) l := by
    simp only [c, map_sum, map_mul, map_pow, map_natCast, map_heckeCoeff hf]
  obtain ⟨A, pole_le⟩ := LaurentSeries.exists_poleOrderLE_of_finite 1 (series ∘ f)
  let η (Y) := HasQExpansion.toQSeriesFunction (φ := .ofSuppBddBelow (c Y)
    ⟨_, fun l hl => not_lt.1 (mt (vanishes (A * 1) pole_le Y l) hl)⟩) (expansion Y)
  have arithmetic : IsArithmeticForm w η :=
    { mem_forms := heckeOperator_smul hf.mem_forms hM
      mem_coeffSubring := integral
      isConjugate := fun σ Y => HahnSeries.ext (funext (conjugate σ Y)) }
  exact ⟨η, arithmetic, fun _ => rfl, vanishes, fun _ _ => rfl⟩

theorem arithmeticModularFunctions.sum_moebiusAct_mem {f} (hf : f ∈ arithmeticModularFunctions N)
    {M : ℕ} (hM : 0 < M) :
    (fun Y τ => ∑ Z ∈ heckeReps M, f (reduce N Z * Y)
      (moebiusAct Z τ)) ∈ arithmeticModularFunctions N := by
  obtain ⟨f, hf, rfl⟩ := hf
  obtain ⟨η, hη, η_eq, -⟩ := exists_heckeOperator (w := 0) hf hM
  exact ⟨η, hη, by simp [funext_iff, η_eq, heckeOperator, slash]⟩

variable {m : ℕ}

theorem arithmeticModularFunctions.exists_apply_eq_moebiusAct {f}
    (hf : f ∈ arithmeticModularFunctions N) {Y : MatInt} (det_eq : Y.det = m) (dvd : m ∣ N) :
    ∃ F ∈ arithmeticModularFunctions N, ∀ τ, F 1 τ = f (reduce N Y) (moebiusAct Y τ) := by
  have pos := Nat.pos_of_dvd_of_pos dvd (NeZero.pos N)
  obtain ⟨Z, hZ, γ, rfl⟩ := exists_eq_mul_heckeReps pos det_eq
  let π := (ZMod.castHom dvd (ZMod m)).mapMatrix (m := Fin 2)
  let φ (W) (τ : ℍ) := (if π W * reduce m Z.adjugate = 0 then 1 else 0) * f W τ
  have φ_mem : φ ∈ arithmeticModularFunctions N := mul_mem (indicator_mem _ fun g W hg => by
    rw [map_mul, mul_assoc, (hg.map π).mul_right_eq_zero]) hf
  refine ⟨_, sum_moebiusAct_mem φ_mem pos, fun τ => ?_⟩
  calc ∑ X ∈ heckeReps m, φ (reduce N X * 1) (moebiusAct X τ)
      = ∑ X ∈ heckeReps m with reduce m X * reduce m Z.adjugate = 0,
          f (reduce N X) (moebiusAct X τ) := by
        simp only [φ, π, mul_one, mapMatrix_reduce, sum_filter, boole_mul]
    _ = f (reduce N Z) (moebiusAct Z τ) := by rw [filter_heckeReps_eq hZ, sum_singleton]
    _ = _ := by rw [reduce_mul, moebiusAct_coe_mul γ (det_pos_of_mem_heckeReps hZ), apply_smul hf]

open arithmeticModularFunctions in
theorem jInvariant_moebiusAct_mem {Z : MatInt} (hZ : Z ∈ heckeReps m) {O : ValuationSubring ℂ}
    {τ : ℍ} (hj : jInvariant τ ∈ O) : jInvariant (moebiusAct Z τ) ∈ O := by
  have := NeZero.of_pos (pos_of_mem_heckeReps hZ)
  obtain ⟨F, hF, F_eq⟩ :=
    exists_apply_eq_moebiusAct jInvariant_mem (det_of_mem_heckeReps hZ) dvd_rfl
  exact F_eq τ ▸ apply_mem_of_jInvariant_mem hF 1 hj

end Modular
