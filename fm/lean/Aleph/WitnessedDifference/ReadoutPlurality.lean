import WitnessedDifference.CountingCost
import WitnessedDifference.CountingFailure

/-!
# Readout Non-Uniqueness Over `ℤ[√2]` and Quartic Rivals (Slice S5)

Lean 4.33.0 core formalization (zero `placeholders`, zero `Classical.choice`) covering:
- **Part (a):** Quadratic total is conserved (`50 = 50`) while the quartic rival is not (`1348 ≠ 2402`)
  under the two-sector comparison on `[3, 4, 0]`.
- **Part (b):** Over `QS2` (`a + b√2`), both the standard quadratic readout `x²` and its Galois conjugate
  `(σ(x))²` are nonnegative, conserve two-sector comparison totals, and normalise (`289 / 289 = 1`)
  on `17 c = (-(3 + 8√2), 12 - 2√2)`, yet assign opposite sector weight orderings (`⟨137, 48⟩ ≠ ⟨137, -48⟩`),
  and the equal-weight average `g_{1/2}(a + b√2) = a² + 2b²` fails multiplicativity (`17 ≠ 3²`).
-/

namespace WitnessedDifference.ReadoutPlurality

open WitnessedDifference.CountingCost
open WitnessedDifference.CountingFailure

/-! ## Part (a) — Quartic rival breaks two-sector conservation -/

def quadTotal : Pres → Int
  | []      => 0
  | x :: xs => x * x + quadTotal xs

def quartTotal : Pres → Int
  | []      => 0
  | x :: xs => x * x * x * x + quartTotal xs

/-- The quadratic total is conserved: `25/25` before, `50/50` after. -/
theorem quadratic_conserved_two_sector :
    2 * quadTotal [3,4,0] = 50 ∧ quartTotal [7,-1,0] ≠ 0 ∧ quadTotal [7,-1,0] = 50 := by decide

/-- The quartic total is not conserved: `1348/2500` before, `2402/2500` after. -/
theorem quartic_not_conserved_two_sector :
    4 * quartTotal [3,4,0] = 1348 ∧ quartTotal [7,-1,0] = 2402 := by decide

/-! ## Part (b) — Galois-conjugate readout plurality over `ℤ[√2]` -/

structure QS2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def QS2.mul (x y : QS2) : QS2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def QS2.conj (x : QS2) : QS2 := ⟨x.a, -x.b⟩
def QS2.add (x y : QS2) : QS2 := ⟨x.a + y.a, x.b + y.b⟩
def QS2.neg (x : QS2) : QS2 := ⟨-x.a, -x.b⟩
def QS2.sub (x y : QS2) : QS2 := ⟨x.a - y.a, x.b - y.b⟩

def QS2.nonneg (x : QS2) : Bool :=
  (0 ≤ x.a && 0 ≤ x.b)
  || (0 ≤ x.a && x.b < 0 && 2 * x.b * x.b ≤ x.a * x.a)
  || (x.a < 0 && 0 ≤ x.b && x.a * x.a ≤ 2 * x.b * x.b)

/-- Weights of the two sectors, numerators over the declared scale `289 = 17²`. -/
theorem qs2_weights :
    QS2.mul ⟨3, 8⟩ ⟨3, 8⟩ = ⟨137, 48⟩ ∧ QS2.mul ⟨12, -2⟩ ⟨12, -2⟩ = ⟨152, -48⟩ := by decide

/-- Both sector weights and their Galois conjugates are nonnegative in `QS2`. -/
theorem qs2_weights_nonneg :
    QS2.nonneg ⟨137, 48⟩ = true
  ∧ QS2.nonneg ⟨152, -48⟩ = true
  ∧ QS2.nonneg (QS2.conj ⟨137, 48⟩) = true
  ∧ QS2.nonneg (QS2.conj ⟨152, -48⟩) = true := by decide

/-- Both the readout and its conjugate normalise: the weights sum to `289/289 = 1`. -/
theorem qs2_both_readouts_normalise :
    QS2.add ⟨137, 48⟩ ⟨152, -48⟩ = ⟨289, 0⟩
  ∧ QS2.add (QS2.conj ⟨137, 48⟩) (QS2.conj ⟨152, -48⟩) = ⟨289, 0⟩ := by decide

/-- Yet the two readouts disagree sector by sector: the readout is not unique without a fixed embedding. -/
theorem qs2_readouts_diverge : (⟨137, 48⟩ : QS2) ≠ QS2.conj ⟨137, 48⟩ := by decide

/-- Moreover, the two embeddings reverse which sector carries the larger weight:
    `137 + 48√2 > 152 - 48√2` whereas `137 - 48√2 < 152 + 48√2`. -/
theorem qs2_order_reversal :
    QS2.nonneg (QS2.sub ⟨137, 48⟩ ⟨152, -48⟩) = true
  ∧ QS2.nonneg (QS2.sub (QS2.conj ⟨137, 48⟩) (QS2.conj ⟨152, -48⟩)) = false := by decide

/-- Equal-weight average readout `g_{1/2}(a + b√2) = a² + 2b²` (rational-valued on `ℤ[√2]`). -/
def g_half (x : QS2) : Int := x.a * x.a + 2 * (x.b * x.b)

/-- `g_{1/2}` is nonnegative for every `x : QS2`. -/
theorem g_half_nonneg (x : QS2) : 0 ≤ g_half x := by
  unfold g_half
  have ha := int_sq_nonneg x.a
  have hb := int_sq_nonneg x.b
  omega

/-- `g_{1/2}` satisfies two-sector conservation `g_{1/2}(u+v) + g_{1/2}(u-v) = 2(g_{1/2}(u) + g_{1/2}(v))`. -/
theorem g_half_two_sector_conserved (u v : QS2) :
    g_half (QS2.add u v) + g_half (QS2.sub u v) = 2 * (g_half u + g_half v) := by
  unfold g_half QS2.add QS2.sub
  simp only
  have ha := two_point_sq_identity u.a v.a
  have hb := two_point_sq_identity u.b v.b
  omega

/-- `g_{1/2}` is not multiplicative: `g_{1/2}(1 + √2) = 3` and `g_{1/2}((1 + √2)²) = g_{1/2}(3 + 2√2) = 17 ≠ 3²`. -/
theorem g_half_sq_ne :
    g_half ⟨1, 1⟩ = 3
  ∧ g_half (QS2.mul ⟨1, 1⟩ ⟨1, 1⟩) = 17
  ∧ g_half (QS2.mul ⟨1, 1⟩ ⟨1, 1⟩) ≠ g_half ⟨1, 1⟩ * g_half ⟨1, 1⟩ := by decide

end WitnessedDifference.ReadoutPlurality
