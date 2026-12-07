import Std

/-!
Exact rational perturbation bridge and quadratic-surd arithmetic for the `T_1`
center-triple positive dyadic Gram certificate (Feature F06 — Target B1).

Lean 4.33.0 with Std. The theorems below use rational scalars and quadratic surds.
The concrete numerical inputs (conditioning bounds, map perturbation, target
residual, and exact Bareiss positivity of the six dyadic blocks) are supplied by
`omega_mub_math::t1_center_gram`.
-/
namespace MUB.CenterGramBridge

-- ============================================================================
-- Part 1: Block dimensions & exact perturbation bridge over Rat
-- ============================================================================

theorem reduced_gram_parameter_count :
    (30 * 30 + 30 * 30 + 30 * 30 + 8 * 8 + 6 * 6 + 6 * 6 : Nat) = 2836 := by decide

theorem block_ambient_dimension_count :
    (42 + 42 + 42 + 20 + 18 + 18 : Nat) = 182 := by decide

theorem block_reduced_dimension_count :
    ((42 - 12) + (42 - 12) + (42 - 12) + (20 - 12) + (18 - 12) + (18 - 12) : Nat) = 110 := by
  decide

theorem clock_invariant_monomial_count :
    (20 * 20 + 18 * 18 + 18 * 18 : Nat) = 1048 := by decide

/-- From `||W||_2 <= 2`, `||R||_2 <= 4`, `||W A_0 R - I||_2 < 1/2`, and the
submultiplicative lower bound `1 - ||W A_0 R - I||_2 <= ||W||_2 ||R||_2 sigma_916(A_0)`,
deduce `sigma_916(A_0) > 1/16`. -/
theorem sigma916_lower_of_precondition
    (normW normR condErr sigma0 : Rat)
    (_hW0 : 0 ≤ normW) (hW2 : normW ≤ 2)
    (hR0 : 0 ≤ normR) (hR4 : normR ≤ 4)
    (hS0 : 0 ≤ sigma0)
    (hSub : 1 - condErr ≤ normW * normR * sigma0)
    (hErr : condErr < 1 / 2) :
    (1 / 16 : Rat) < sigma0 := by
  have hWR1 := Rat.mul_nonneg (a := 2 - normW) (b := normR) (by grind) (by grind)
  have hWR : normW * normR ≤ 8 := by grind
  have hProd := Rat.mul_nonneg (a := 8 - normW * normR) (b := sigma0) (by grind) (by grind)
  grind

/-- Weyl singular-value perturbation: `sigma_916(A_0) > 1/16` and `||A - A_0|| < 1/32`
force `sigma_916(A) > 1/32`. -/
theorem sigma916_exact_of_map_perturbation
    (sigma0 mapErr sigmaExact : Rat)
    (hS0 : (1 / 16 : Rat) < sigma0)
    (hMap : mapErr < 1 / 32)
    (hWeyl : sigma0 - mapErr ≤ sigmaExact) :
    (1 / 32 : Rat) < sigmaExact := by
  grind

/-- For a least-norm preimage of a residual in the image, from `sigma_916(A) > 1/32` and `sigma_916(A) * ||Delta|| <= total`, deduce
`||Delta|| < 1/1000` whenever `32 * total < 1/1000`. -/
theorem preimage_norm_lt_one_thousandth
    (sigmaExact deltaNorm total : Rat)
    (hSig : (1 / 32 : Rat) < sigmaExact)
    (hDel0 : 0 ≤ deltaNorm)
    (hInv : sigmaExact * deltaNorm ≤ total)
    (hTot : 32 * total < 1 / 1000) :
    deltaNorm < 1 / 1000 := by
  have hMul := Rat.mul_nonneg (a := sigmaExact - 1 / 32) (b := deltaNorm) (by grind) (by grind)
  grind

theorem positivity_margin_exact :
    (1 / 512 : Rat) - 1 / 1000 = 61 / 64000 ∧ (0 : Rat) < 61 / 64000 := by grind

/-- Combined perturbation bridge: conditioning, map perturbation, target residual,
Hermitianization non-expansion, and the Bareiss `1/512` block floor preserve strict
block positivity with margin strictly above `61/64000 > 0`. -/
theorem center_gram_bridge_positivity
    (normW normR condErr sigma0 mapErr sigmaExact total deltaNorm hermNorm lambdaMin lambdaPert : Rat)
    (hW0 : 0 ≤ normW) (hW2 : normW ≤ 2)
    (hR0 : 0 ≤ normR) (hR4 : normR ≤ 4)
    (hS0 : 0 ≤ sigma0)
    (hSub : 1 - condErr ≤ normW * normR * sigma0)
    (hErr : condErr < 1 / 2)
    (hMap : mapErr < 1 / 32)
    (hWeyl : sigma0 - mapErr ≤ sigmaExact)
    (hDel0 : 0 ≤ deltaNorm)
    (hInv : sigmaExact * deltaNorm ≤ total)
    (hTot : 32 * total < 1 / 1000)
    (hHerm : hermNorm ≤ deltaNorm)
    (hLam : (1 / 512 : Rat) < lambdaMin)
    (hPert : lambdaMin - hermNorm ≤ lambdaPert) :
    (61 / 64000 : Rat) < lambdaPert ∧ (0 : Rat) < lambdaPert := by
  have hs0 := sigma916_lower_of_precondition normW normR condErr sigma0 hW0 hW2 hR0 hR4 hS0 hSub hErr
  have hsE := sigma916_exact_of_map_perturbation sigma0 mapErr sigmaExact hs0 hMap hWeyl
  have hDel := preimage_norm_lt_one_thousandth sigmaExact deltaNorm total hsE hDel0 hInv hTot
  grind

-- ============================================================================
-- Part 2: Concrete `center-integer.json` conditioning inequalities
-- ============================================================================

theorem archived_conditioning_bounds :
    (17217196238 / 17179869184 : Rat) ≤ 4 ∧
    (76195101747 / 17179869184 : Rat) ≤ 16 ∧
    (54098709 / 8589934592 : Rat) + 4 * (42984715 / 8589934592) = 226037569 / 8589934592 ∧
    (226037569 / 8589934592 : Rat) < 1 / 2 ∧
    (1 - (226037569 / 8589934592 : Rat)) / 8 = 8363897023 / 68719476736 ∧
    (1 / 16 : Rat) < 8363897023 / 68719476736 := by grind

-- ============================================================================
-- Part 3: Exact Q(sqrt(3)) algebra & non-vacuous order theorems for F_*
-- ============================================================================

/-- Exact element `re + s3 * sqrt(3)` of `Q(sqrt(3))`. -/
structure QSqrt3 where
  re : Rat
  s3 : Rat
  deriving DecidableEq, Repr

namespace QSqrt3

def ofRat (q : Rat) : QSqrt3 := ⟨q, 0⟩
def add (x y : QSqrt3) : QSqrt3 := ⟨x.re + y.re, x.s3 + y.s3⟩
def sub (x y : QSqrt3) : QSqrt3 := ⟨x.re - y.re, x.s3 - y.s3⟩
def mul (x y : QSqrt3) : QSqrt3 := ⟨x.re * y.re + 3 * x.s3 * y.s3, x.re * y.s3 + x.s3 * y.re⟩
def scale (q : Rat) (x : QSqrt3) : QSqrt3 := ⟨q * x.re, q * x.s3⟩
def conj (x : QSqrt3) : QSqrt3 := ⟨x.re, -x.s3⟩

/-- Exact real-embedding positivity predicate for `a + b * sqrt(3) > 0` (`sqrt(3) > 0`). -/
def isPos (x : QSqrt3) : Prop :=
  (0 < x.re ∧ 0 ≤ x.s3) ∨
  (0 ≤ x.re ∧ 0 < x.s3) ∨
  (0 < x.re ∧ x.s3 < 0 ∧ 3 * x.s3 * x.s3 < x.re * x.re) ∨
  (x.re < 0 ∧ 0 < x.s3 ∧ x.re * x.re < 3 * x.s3 * x.s3)

def gt (x y : QSqrt3) : Prop := isPos (sub x y)

end QSqrt3

/-- Sharp `T_1` center agreement floor `F_* = (861 - 38 sqrt(3)) / 4554`. -/
def fStar : QSqrt3 := ⟨861 / 4554, -38 / 4554⟩

/-- Companion wall value `W_* = (8 - 18 F_*) / 5 = (1163 + 38 sqrt(3)) / 1265`. -/
def wStar : QSqrt3 := ⟨1163 / 1265, 38 / 1265⟩

/-- Minimal polynomial identity: `27324 F_*^2 - 10332 F_* + 971 = 0`. -/
theorem fStar_minimal_poly :
    QSqrt3.add
      (QSqrt3.sub (QSqrt3.scale 27324 (QSqrt3.mul fStar fStar)) (QSqrt3.scale 10332 fStar))
      (QSqrt3.ofRat 971) = QSqrt3.ofRat 0 := by
  simp only [QSqrt3.add, QSqrt3.sub, QSqrt3.scale, QSqrt3.mul, QSqrt3.ofRat, fStar, QSqrt3.mk.injEq]
  grind

/-- Exact wall transformation `(8 - 18 F_*) / 5 = W_*`. -/
theorem fStar_wall_transform :
    QSqrt3.scale (1 / 5) (QSqrt3.sub (QSqrt3.ofRat 8) (QSqrt3.scale 18 fStar)) = wStar := by
  simp only [QSqrt3.scale, QSqrt3.sub, QSqrt3.ofRat, fStar, wStar, QSqrt3.mk.injEq]
  grind

theorem fStar_pos : QSqrt3.isPos fStar := by
  right; right; left; simp [fStar]; grind

theorem fStar_gt_one_sixth : QSqrt3.gt fStar (QSqrt3.ofRat (1 / 6)) := by
  right; right; left; simp [QSqrt3.sub, QSqrt3.ofRat, fStar]; grind

theorem fStar_lt_seven_fortieths : QSqrt3.gt (QSqrt3.ofRat (7 / 40)) fStar := by
  right; right; right; simp [QSqrt3.sub, QSqrt3.ofRat, fStar]; grind

/-- Exact 70-bit dyadic enclosure of `F_*` matching `face-data-70.json`
(`2^70 = 1180591620717411303424`, midpoint `206145210359009824065`, radius `1`). -/
theorem fStar_dyadic_70_enclosure :
    QSqrt3.gt fStar (QSqrt3.ofRat (206145210359009824064 / 1180591620717411303424)) ∧
    QSqrt3.gt (QSqrt3.ofRat (206145210359009824066 / 1180591620717411303424)) fStar := by
  constructor
  · right; right; left
    simp only [QSqrt3.sub, QSqrt3.ofRat, fStar]
    grind
  · right; right; right
    simp only [QSqrt3.sub, QSqrt3.ofRat, fStar]
    grind

/-- Inhabited rational-bracket comparison `1/6 < F_* < 7/40 < T_0_floor`:
any rational `s3` in `[17320508/10^7, 17320509/10^7]` (enclosing `sqrt(3)`) and any `s6`
in `[24494897/10^7, 24494898/10^7]` (enclosing `sqrt(6)`) satisfy the strict chain. -/
theorem sqrt3_and_sqrt6_brackets :
    (17320508 / 10000000 : Rat) ^ 2 < 3 ∧ (3 : Rat) < (17320509 / 10000000 : Rat) ^ 2 ∧
    (24494897 / 10000000 : Rat) ^ 2 < 6 ∧ (6 : Rat) < (24494898 / 10000000 : Rat) ^ 2 := by
  grind

theorem fStar_strictly_between_sixth_and_t0_floor
    (s3 s6 : Rat)
    (hs3_lo : (17320508 / 10000000 : Rat) ≤ s3)
    (hs3_hi : s3 ≤ 17320509 / 10000000)
    (_hs6_lo : (24494897 / 10000000 : Rat) ≤ s6)
    (hs6_hi : s6 ≤ 24494898 / 10000000) :
    (1 / 6 : Rat) < (861 - 38 * s3) / 4554 ∧
    (861 - 38 * s3) / 4554 < 7 / 40 ∧
    (7 / 40 : Rat) < (24 - s6) / 120 := by
  grind

-- ============================================================================
-- Part 4: Boundary negative controls
-- ============================================================================

/-- At the boundary `condErr = 1/2`, `sigma0 = 1/16` satisfies `1 - condErr <= 8 * sigma0`,
so strict `sigma0 > 1/16` is not forced. -/
theorem boundary_condErr_half_not_strict :
    (1 : Rat) - 1 / 2 ≤ (2 : Rat) * 4 * (1 / 16) ∧ ¬ ((1 / 16 : Rat) < 1 / 16) := by grind

/-- At `lambdaMin = 1/1000` and `hermNorm = 1/1000`, `lambdaPert = 0` is permitted,
so strict positivity is not forced without a margin above `1/1000`. -/
theorem boundary_equal_floor_and_perturbation_allows_zero :
    (1 / 1000 : Rat) - 1 / 1000 ≤ 0 ∧ ¬ ((0 : Rat) < 0) := by grind

end MUB.CenterGramBridge
