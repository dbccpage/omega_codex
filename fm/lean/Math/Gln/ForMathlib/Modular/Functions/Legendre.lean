import Gln.ForMathlib.Modular.Galois.Matrix
import Gln.ForMathlib.Valuation.Place.Conjugate
import Gln.ForMathlib.Valuation.Inertia.Basic
import Gln.ForMathlib.Valuation.Place.Residue
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open UpperHalfPlane ModularForm Matrix Real PeriodPair SetLike
open scoped MatrixGroups

namespace Modular

open arithmeticModularFunctions

noncomputable def legendreScale (τ : ℍ) : ℂ := torsionValue 2 ![0, 1] τ - torsionValue 2 ![1, 0] τ

noncomputable def modularLambda (τ : ℍ) : ℂ :=
  (torsionValue 2 ![1, 1] τ - torsionValue 2 ![1, 0] τ) / legendreScale τ

def legendreJ {K : Type*} [Field K] (l : K) : K := 256 * (l ^ 2 - l + 1) ^ 3 / (l * (l - 1)) ^ 2

theorem map_legendreJ {K L F : Type*} [Field K] [Field L] [FunLike F K L] [RingHomClass F K L]
    (f : F) (l : K) : f (legendreJ l) = legendreJ (f l) := by
  simp [legendreJ, map_ofNat]

variable {N : ℕ} {τ τ' : ℍ} {σ : ℂ ≃+* ℂ} {O : ValuationSubring ℂ}

theorem legendreScale_ne_zero (τ : ℍ) : legendreScale τ ≠ 0 :=
  sub_ne_zero.2 ((torsionValue_eq_iff (by decide) (by decide)).not.2 (by decide))

theorem modularLambda_sub_one (τ : ℍ) : modularLambda τ - 1 =
    (torsionValue 2 ![1, 1] τ - torsionValue 2 ![0, 1] τ) / legendreScale τ := by
  rw [modularLambda, div_sub_one (legendreScale_ne_zero τ), legendreScale, sub_sub_sub_cancel_right]

theorem modularLambda_mul_ne_zero (τ : ℍ) : modularLambda τ * (modularLambda τ - 1) ≠ 0 := by
  rw [modularLambda_sub_one, modularLambda]
  simp (disch := decide) [legendreScale_ne_zero, sub_eq_zero, torsionValue_eq_iff]

theorem torsionValue_two_eq (τ : ℍ) :
    torsionValue 2 ![0, 1] τ = torsionValue 2 ![1, 0] τ + legendreScale τ ∧
      torsionValue 2 ![1, 1] τ = torsionValue 2 ![1, 0] τ + modularLambda τ * legendreScale τ :=
  ⟨by simp [legendreScale], by simp [modularLambda, legendreScale_ne_zero]⟩

open WeierstrassCurve in
theorem legendre_formulas (τ : ℍ) :
    torsionValue 2 ![1, 0] τ = -(1 + modularLambda τ) * legendreScale τ / 3 ∧
      E₄ τ = 16 * legendreScale τ ^ 2 * (modularLambda τ ^ 2 - modularLambda τ + 1) ∧
      E₆ τ = 32 * legendreScale τ ^ 3 *
        ((modularLambda τ + 1) * (modularLambda τ - 2) * (2 * modularLambda τ - 1)) := by
  have root (a) (ha : a ≠ 0 := by decide) :
      864 * torsionValue 2 a τ ^ 3 = 18 * E₄ τ * torsionValue 2 a τ + E₆ τ := by
    obtain ⟨e, -, abscissa⟩ :=
      (weierstrassCurve τ).exists_isTorsionBasis τ one_ne_zero (by simp) (by simp) 2
    obtain ⟨y, hy, point⟩ := abscissa a ha
    have fixed : e a = -e a := eq_neg_of_add_eq_zero_left (by rw [← map_add, CharTwo.add_self_eq_zero, map_zero])
    rw [point, Affine.Point.neg_some, Affine.Point.some.injEq] at fixed
    have equation := (Affine.equation_iff ..).1 hy.1
    simp only [weierstrassCurve, b₂, Affine.negY] at equation fixed
    linear_combination 432 * y * fixed.2 - 864 * equation
  let e₁ := torsionValue 2 ![1, 0] τ
  let e₂ := torsionValue 2 ![0, 1] τ
  let e₃ := torsionValue 2 ![1, 1] τ
  have distinct : e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
    simp (disch := decide) [e₁, e₂, e₃, torsionValue_eq_iff]
  obtain ⟨sum_eq, E₄_eq, E₆_eq⟩ : e₁ + e₂ + e₃ = 0 ∧ E₄ τ = -48 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) ∧
      E₆ τ = 864 * (e₁ * e₂ * e₃) := by
    grind only [root ![1, 0], root ![0, 1], root ![1, 1]]
  obtain ⟨e₂_eq, e₃_eq⟩ : e₂ = e₁ + _ ∧ e₃ = e₁ + _ := torsionValue_two_eq τ
  have e₁_eq : e₁ = -(1 + modularLambda τ) * legendreScale τ / 3 := by
    linear_combination (sum_eq - e₂_eq - e₃_eq) / 3
  refine ⟨e₁_eq, ?_⟩
  rw [E₄_eq, E₆_eq, e₂_eq, e₃_eq, e₁_eq]
  constructor <;> ring

theorem discriminant_eq_legendre (τ : ℍ) :
    discriminant τ = 16 * legendreScale τ ^ 6 * (modularLambda τ * (modularLambda τ - 1)) ^ 2 := by
  simp only [discriminant_eq_E₄_cube_sub_E₆_sq, legendre_formulas]
  ring

theorem legendreJ_modularLambda (τ : ℍ) : legendreJ (modularLambda τ) = jInvariant τ := by
  simp only [jInvariant, legendre_formulas, discriminant_eq_legendre, legendreJ]
  field [legendreScale_ne_zero τ]

theorem jInvariant_eq_of_modularLambda_eq (eq : modularLambda τ = modularLambda τ') :
    jInvariant τ = jInvariant τ' := by
  simp only [← legendreJ_modularLambda, eq]

theorem modularLambda_smul {g : SL(2, ℤ)} (hg : reduce 2 g = 1) (τ : ℍ) :
    modularLambda (g • τ) = modularLambda τ := by
  have law (a) : torsionValue 2 a (g • τ) = denom g τ ^ 2 * torsionValue 2 a τ := by
    rw [← torsionValue_smul, hg, one_mulVec]
  simp only [modularLambda, legendreScale, law, ← mul_sub]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (denom_ne_zero g τ))

theorem fricke_eq_of_modularLambda_eq (eq : modularLambda τ = modularLambda τ')
    (a : Fin 2 → ZMod 2) : fricke 2 a τ = fricke 2 a τ' := by
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = ![1, 0] ∨ a = ![0, 1] ∨ a = ![1, 1] := by
    decide +revert
  all_goals
    simp only [fricke, torsionValue_zero, torsionValue_two_eq, legendre_formulas,
      discriminant_eq_legendre, eq]
    field [legendreScale_ne_zero τ, legendreScale_ne_zero τ']

theorem HasNoComplexMultiplication.exists_smul_eq_of_modularLambda_eq (hτ' : HasNoComplexMultiplication τ')
    (eq : modularLambda τ = modularLambda τ') : ∃ g : SL(2, ℤ), reduce 2 g = 1 ∧ g • τ = τ' := by
  obtain ⟨g, rfl⟩ := jInvariant_eq_iff.1 (jInvariant_eq_of_modularLambda_eq eq)
  have same (a) : fricke 2 ((reduce 2 g * 1) *ᵥ a) (g • τ) = fricke 2 (1 *ᵥ a) (g • τ) := by
    simpa [fricke_eq_of_modularLambda_eq eq, -mulVec_fin_two] using apply_smul (fricke_mem a) 1 g τ
  have sign := hτ'.eq_or_eq_neg_of_fricke_eq (mul_mulVec_eq_zero_iff · _ 1 (isUnit_reduce 2 g)) same
  exact ⟨g, by simpa [CharTwo.neg_eq] using sign, rfl⟩

theorem exists_apply_eq_mul_modularLambda [NeZero N] (even : 2 ∣ N) :
    ∃ f ∈ arithmeticModularFunctions N, ∀ τ, f 1 τ = (6 * N) ^ 12 * modularLambda τ := by
  choose p value_eq using fun a => show ∃ c, torsionValue N c = torsionValue 2 a from
    (exists_torsionValue_eq even a).imp fun _ h => by simpa only [map_one, one_mulVec] using h 1
  let d (a b) := torsionForm (p a) - torsionForm (p b)
  have power (a b) (n : ℕ) : d a b ^ n ∈ arithmeticForms N (n • 1) :=
    pow_mem_graded n
      (sub_mem (torsionForm_mem_arithmeticForms _) (torsionForm_mem_arithmeticForms _))
  let F := 16 • (d ![0, 1] ![1, 0] ^ 1 * d ![1, 1] ![1, 0] ^ 3 * d ![1, 1] ![0, 1] ^ 2)
  have form : F ∈ arithmeticForms N (1 • 1 + 3 • 1 + 2 • 1) :=
    nsmul_mem (mul_mem_graded (mul_mem_graded (power ..) (power ..)) (power ..)) 16
  have formula (τ) : F 1 τ = (6 * N) ^ 12 * modularLambda τ * discriminant τ := by
    rw [discriminant_eq_legendre, modularLambda_sub_one, modularLambda]
    simp [F, d, value_eq, map_ofNat, ← mul_sub, ← legendreScale.eq_1, -mulVec_fin_two]
    field [legendreScale_ne_zero τ]
  exact ⟨_, div_discriminant_mem form, fun τ =>
    div_eq_of_eq_mul (discriminant_ne_zero τ) (formula τ)⟩

theorem modularLambda_mem_modularFunctions [NeZero N] (even : 2 ∣ N)
    (hN : O.valuation (6 * N) = 1) : modularLambda ∈ modularFunctions N O := by
  obtain ⟨f, hf, f_eq⟩ := exists_apply_eq_mul_modularLambda even
  have inv_mem : (6 * N : ℂ)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, hN, inv_one])
  convert mul_mem (const_mem_modularFunctions (pow_mem inv_mem 12))
    (arithmeticModularFunctions.mem_modularFunctions hf 1 O)
  ext τ
  rw [Pi.mul_apply, f_eq, inv_pow, inv_mul_cancel_left₀ (by simp [NeZero.ne N])]

open WeierstrassCurve Affine.Point Classical in
theorem _root_.WeierstrassCurve.isUnit_sub_of_xRep_add_of_xRep_sub {R K : Type*} [CommRing R]
    [Field K] {f : R →+* K}
    (hf : Function.Injective f) {W : WeierstrassCurve R} [W.IsElliptic]
    {P Q : (W.map f).toAffine.Point}
    {x x' u v : R} (hP : P.xRep = ![f x, 1]) (hQ : Q.xRep = ![f x', 1])
    (add : (P + Q).xRep = ![f u, 1])
    (sub : (P - Q).xRep = ![f v, 1]) : IsUnit (x - x') := by
  let s := ![x * x', x + x', 1]
  have formula (i) : (W.addSubMap i).eval s = (x - x') ^ 2 * ![u * v, u + v, 1] i := hf <| by
    obtain _ | ⟨a, b, first⟩ := P
    · simp [xRep] at hP
    obtain _ | ⟨a', b', second⟩ := Q
    · simp [xRep] at hQ
    have ne : a ≠ a' := fun eq ↦ by
      obtain same | same := (X_eq_iff (h₁ := first) (h₂ := second)).1 eq
      · rw [same, sub_self] at sub; simp at sub
      · rw [same, neg_add_cancel] at add; simp at add
    rw [add_of_X_ne ne] at add
    rw [sub_eq_add_neg, neg_some, add_of_X_ne ne] at sub
    simp [Affine.slope_of_X_ne ne] at hP hQ add sub
    have one := (Affine.equation_iff ..).1 first.1
    have two := (Affine.equation_iff ..).1 second.1
    simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at one two
    rw [← sub_ne_zero] at ne
    fin_cases i <;> simp [s, addSubMap, map_ofNat, ← hP, ← hQ, ← add, ← sub, b₂, b₄, b₆, b₈] <;> clear * - ne one two <;>
      (try field_simp) <;> grobner
  obtain ⟨c, bezout⟩ : ∃ c : Fin 3 → R, ∑ i, c i * (W.addSubMap i).eval s = 1 ^ 4 :=
    ⟨_, W.addSubMapCoeff_condition s 2⟩
  simp only [formula, mul_left_comm (c _), ← Finset.mul_sum, one_pow] at bezout
  exact (isUnit_pow_iff two_ne_zero).1 (.of_mul_eq_one _ bezout)

def IsCongruent (O : ValuationSubring ℂ) (N : ℕ) [NeZero N] (x y : MatMod N × ℍ) : Prop :=
  ∀ f ∈ arithmeticModularFunctions N, O.valuation (f x.1 x.2 - f y.1 y.2) < 1

section Reduction

variable (hN : O.valuation (6 * N) = 1) (hj : jInvariant τ ∈ O)
include hN

theorem valuation_six_mul_of_dvd {L : ℕ} (dvd : L ∣ 6 * N) : O.valuation (6 * L) = 1 := by
  have unit {m : ℕ} (dvd : m ∣ 6 * N) := O.valuation.map_natCast_eq_one_of_dvd dvd (mod_cast hN)
  rw [map_mul, unit dvd, mul_one, ← Nat.cast_ofNat, unit (dvd_mul_right ..)]

theorem valuation_six : O.valuation 6 = 1 := by
  simpa using valuation_six_mul_of_dvd hN (one_dvd _)

include hj

noncomputable def abscissa [NeZero N] (a : Fin 2 → ZMod N) : O :=
  ⟨torsionValue N a τ / (discriminant τ ^ (12⁻¹ : ℂ) / 6) ^ 2, by
    rw [← O.pow_mem_iff (n := 6) (by simp)]
    simpa [← O.valuation_le_one_iff, ↓hN, valuation_six hN, div_pow, ← pow_mul] using
      apply_mem_of_jInvariant_mem
        (div_discriminant_mem (pow_mem_graded 6 (torsionForm_mem_arithmeticForms a))) 1 hj⟩

open WeierstrassCurve Classical in
theorem isUnit_abscissa_sub [NeZero N] {a b : Fin 2 → ZMod N} (ha : a ≠ 0) (hb : b ≠ 0)
    (ne : ¬(a = b ∨ a = -b)) : IsUnit (abscissa hN hj a - abscissa hN hj b) := by
  have Δ_ne := discriminant_ne_zero τ
  obtain ⟨d, d_eq⟩ : ∃ d, discriminant τ ^ (12⁻¹ : ℂ) / 6 = d := exists_eq'
  have hd : d ^ 12 = discriminant τ / 6 ^ 12 := by simp [← d_eq, div_pow]
  have d_ne : d ≠ 0 := by grind
  have integral {x : ℂ} (n : ℕ) [NeZero n] (mem : x ^ n ∈ O) : ∃ y : O, x = y :=
    ⟨⟨_, (O.pow_mem_iff (NeZero.ne n)).1 mem⟩, rfl⟩
  have cube : (E₄ τ / (6 * d) ^ 4) ^ 3 = jInvariant τ := by grind [jInvariant]
  have square : (E₆ τ / (6 * d) ^ 6) ^ 2 = jInvariant τ - 1728 := by grind [jInvariant_sub]
  obtain ⟨A, hA⟩ := integral 3 (cube ▸ hj)
  obtain ⟨B, hB⟩ := integral 2 (square ▸ sub_mem hj (ofNat_mem O 1728))
  let W : WeierstrassCurve O := ⟨0, 0, 0, -27 * A, -54 * B⟩
  have W_eq : W.map O.subtype = ⟨0, 0, 0, -27 * A, -54 * B⟩ := rfl
  obtain ⟨h₄, h₆⟩ : d ^ 4 * (W.map O.subtype).c₄ = E₄ τ ∧ d ^ 6 * (W.map O.subtype).c₆ = E₆ τ := by
    simp only [W_eq, c₄, c₆, b₂, b₄, b₆, ← hA, ← hB]
    constructor <;> field
  have discr : (W.map O.subtype).Δ = 6 ^ 12 := by
    simp only [W_eq, Δ, b₂, b₄, b₆, b₈, ← hA, ← hB]
    linear_combination 108 ^ 3 * (cube - square)
  have : W.IsElliptic :=
    ⟨(O.valuation_eq_one_iff _).2 (by simpa [valuation_six hN] using congr(O.valuation $discr))⟩
  obtain ⟨e, -, coordinates⟩ := exists_isTorsionBasis _ τ d_ne h₄ h₆ N
  have xRep_eq {c} (hc : c ≠ 0) : (e c).xRep = ![O.subtype (abscissa hN hj c), 1] := by
    obtain ⟨y, h, eq⟩ := coordinates c hc
    simp [eq, abscissa, d_eq, W, b₂]
  obtain ⟨add_ne, sub_ne⟩ : a + b ≠ 0 ∧ a - b ≠ 0 := by
    simpa [add_eq_zero_iff_eq_neg, sub_eq_zero, and_comm] using ne
  exact isUnit_sub_of_xRep_add_of_xRep_sub O.subtype_injective
    (xRep_eq ha) (xRep_eq hb) (map_add e a b ▸ xRep_eq add_ne) (map_sub e a b ▸ xRep_eq sub_ne)

theorem valuation_modularLambda :
    O.valuation (modularLambda τ) = 1 ∧ O.valuation (modularLambda τ - 1) = 1 := by
  have size {a b} (ha hb ne) : O.valuation (torsionValue 2 a τ - torsionValue 2 b τ) =
      O.valuation ((discriminant τ ^ (12⁻¹ : ℂ) / 6) ^ 2) := eq_of_div_eq_one <| by
    simpa only [← map_div₀, sub_div] using! (O.valuation_eq_one_iff _).1
      (isUnit_abscissa_sub (valuation_six_mul_of_dvd hN (by omega)) hj ha hb ne)
  rw [modularLambda_sub_one, modularLambda, legendreScale]
  simp (disch := decide) [size, discriminant_ne_zero]

theorem modularLambda_mem : modularLambda τ ∈ O :=
  O.mem_of_valuation_le_one _ (valuation_modularLambda hN hj).1.le

open IsLocalRing

variable [NeZero N]

theorem eq_or_eq_neg_of_residue_eq (a) (ha : a ≠ 0) (b) (hb : b ≠ 0)
    (eq : residue O (abscissa hN hj a) = residue O (abscissa hN hj b)) : a = b ∨ a = -b :=
  by_contra fun ne => ((isUnit_abscissa_sub hN hj ha hb ne).map (residue O)).ne_zero (by simp [eq])

variable {g : SL(2, ℤ)} {Y : MatInt} {L : ℕ} [NeZero L]
  (near : IsCongruent O N (reduce N g * reduce N Y, τ) (reduce N Y, τ)) (dvd : L ∣ N)
  (unit : IsUnit (reduce L Y))
include near dvd unit

theorem IsCongruent.exists_residue_abscissa_eq_mul (hL : O.valuation (6 * L) = 1) : ∃ w, w ^ 6 = 1 ∧
    (∀ a, residue O (abscissa hL hj (reduce L g *ᵥ a)) = w * residue O (abscissa hL hj a)) ∧
    (w = 1 → reduce N g * reduce N Y = reduce N Y ∨ reduce N g * reduce N Y = -reduce N Y) := by
  set Z := reduce N Y
  set Z' := reduce N g * Z
  let x (X : MatMod N) (b) := residue O (abscissa hN hj (X *ᵥ b))
  have same (a b) : x Z' a ^ 5 * x Z' b = x Z a ^ 5 * x Z b := by
    let φ (X) := torsionValue N (X *ᵥ a) τ ^ 5 * torsionValue N (X *ᵥ b) τ / discriminant τ
    have lt : O.valuation ((6 * N) ^ 12 * (φ Z' - φ Z)) < 1 := by
      convert near _ (div_discriminant_mem (mul_mem_graded (pow_mem_graded 5
        (torsionForm_mem_arithmeticForms a)) (torsionForm_mem_arithmeticForms b))) using 2
      simp only [φ, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, torsionForm_apply]
      ring
    have product (X : MatMod N) :
        (abscissa hN hj (X *ᵥ a) ^ 5 * abscissa hN hj (X *ᵥ b) : ℂ) = 6 ^ 12 * φ X := by
      have root : (discriminant τ ^ (12⁻¹ : ℂ)) ^ 12 = discriminant τ := by simp
      simp only [abscissa, φ]
      generalize discriminant τ ^ (12⁻¹ : ℂ) = d at root
      rw [← root]
      field_simp
    have close : O.valuation (6 ^ 12 * φ Z' - 6 ^ 12 * φ Z) < 1 := by
      simpa [↓hN, valuation_six hN, ← mul_sub] using lt
    simp only [x, ← map_pow, ← map_mul, O.residue_eq_iff_valuation_sub_lt_one]
    rwa [← product, ← product] at close
  obtain ⟨w, root, scales⟩ : ∃ w, w ^ 6 = 1 ∧ ∀ b, x Z' b = w * x Z b := by
    by_cases! zero : ∀ a, x Z a = 0
    · exact ⟨1, one_pow 6, fun b => by simpa [zero] using same b b⟩
    obtain ⟨a, ne⟩ := zero
    exact ⟨x Z' a / x Z a, by grind [same a a], fun b => by grind [same a a, same a b]⟩
  refine ⟨w, root, fun a => ?_, fun one => ?_⟩
  ·
    obtain ⟨b, rfl⟩ := mulVec_surjective_iff_isUnit.2 unit a
    obtain ⟨c, hc⟩ := exists_torsionValue_eq dvd b
    simpa only [x, Z, Z', abscissa, hc, map_mul, mapMatrix_reduce, mulVec_mulVec] using scales c
  ·
    have kernel (b) : Z' *ᵥ b = 0 ↔ Z *ᵥ b = 0 := mul_mulVec_eq_zero_iff b _ _ (isUnit_reduce N g)
    have residue_eq (b) : x Z' b = x Z b := by rw [scales, one, one_mul]
    exact eq_or_eq_neg_of_separates kernel (eq_or_eq_neg_of_residue_eq hN hj) residue_eq

theorem IsCongruent.reduce_pow_twelve_eq_one : reduce L g ^ 12 = 1 := by
  have hL := valuation_six_mul_of_dvd hN (dvd.mul_left 6)
  obtain ⟨w, root, step, -⟩ := near.exists_residue_abscissa_eq_mul hN hj dvd unit hL
  have steps (k : ℕ) (a) :
      residue O (abscissa hL hj (reduce L g ^ k *ᵥ a)) = w ^ k * residue O (abscissa hL hj a) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, step, ih, pow_succ', mul_assoc]
  have sign : reduce L g ^ 6 * 1 = 1 ∨ reduce L g ^ 6 * 1 = -1 :=
    eq_or_eq_neg_of_separates (mul_mulVec_eq_zero_iff · _ 1 ((isUnit_reduce L g).pow 6))
      (eq_or_eq_neg_of_residue_eq hL hj)
      fun a => by rw [mul_one, steps, root, one_mul, one_mulVec]
  rw [mul_one] at sign
  obtain eq | eq := sign <;> simp [pow_mul _ 6 2, eq]

theorem levelStructure_rigidity {a a' : Fin 2 → ZMod L} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (ne : ¬(a = a' ∨ a = -a')) (fixed : reduce L g *ᵥ a = a) (fixed' : reduce L g *ᵥ a' = a') :
    reduce N g * reduce N Y = reduce N Y ∨ reduce N g * reduce N Y = -reduce N Y := by
  have hL := valuation_six_mul_of_dvd hN (dvd.mul_left 6)
  obtain ⟨w, -, scales, rigid⟩ := near.exists_residue_abscissa_eq_mul hN hj dvd unit hL
  let d := abscissa hL hj a - abscissa hL hj a'
  have keeps : w * residue O d = residue O d := by
    rw [map_sub, mul_sub, ← scales, ← scales, fixed, fixed']
  exact rigid (((isUnit_abscissa_sub hL hj ha ha' ne).map _).mul_eq_right.1 keeps)

end Reduction

end Modular
