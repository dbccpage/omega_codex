import AlephExternal.Sciences.Physics.Quantum.RationalQubitCarrier
import Aleph.«1.2.0.0.6.BinaryChannel»

/-!
# AlephExternal.Sciences.Physics.Quantum.WeightedFlipChannel

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/WeightedFlipChannel.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-transitive-taint-only.
AuthorityEffect: None. Original sha256: f8ec1a4d8a4e3981f38e1d627e7ff55e8552e9b79f67a04713c45fda1af72da8
-/
/-! Weighted identity/flip on the complete rational Hermitian carrier.
Weights belong to the convex mixture, outside the conjugating operators. -/
namespace OmegaCodex.Cosmos.WeightedFlipChannel

open OmegaCodex.Cosmos.RationalQubitCarrier
open WitnessedDifference.FiniteHermitianization WitnessedDifference.FiniteStateEffectReadout

def xgate : GMatrix2 := ⟨⟨0,0⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩⟩
def flipH (h : Hermitian) : Hermitian := ⟨h.b,h.a,h.x,-h.y⟩

theorem encode_neg (x : _root_.Rat) : encode (-x) = -encode x := by
  apply scalar_injective
  rw [scalar_encode, scalar_neg, scalar_encode]

theorem flip_matrix (h : Hermitian) :
    mmul (mmul xgate (matrix h)) xgate = matrix (flipH h) := by
  simp [xgate, matrix, flipH, mmul, gadd, gmul,
    Q.add_zero, Q.zero_add, Q.one_mul, Q.mul_one, Q.zero_mul, Q.mul_zero, Q.sub_eq_add_neg, Q.neg_zero, encode_neg, Q.neg_neg]

def weighted (l : _root_.Rat) (h : Hermitian) : Hermitian :=
  ⟨(1-l)*h.a+l*h.b, (1-l)*h.b+l*h.a, h.x, (1-2*l)*h.y⟩

theorem flip_quadratic (h : Hermitian) (u v w z : _root_.Rat) :
    quadratic (flipH h) u v w z = quadratic h w z u v := by
  simp [quadratic, flipH]
  grind

theorem weighted_quadratic (l : _root_.Rat) (h : Hermitian) (u v w z : _root_.Rat) :
    quadratic (weighted l h) u v w z =
      (1-l)*quadratic h u v w z + l*quadratic (flipH h) u v w z := by
  simp [quadratic, weighted, flipH]
  grind

theorem weighted_positive (l : _root_.Rat) (h : Hermitian)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hh : Positive h) : Positive (weighted l h) := by
  intro u v w z
  rw [weighted_quadratic, flip_quadratic]
  have hc : 0 ≤ 1-l := by grind
  exact Rat.add_nonneg (Rat.mul_nonneg hc (hh u v w z))
    (Rat.mul_nonneg hl0 (hh w z u v))

theorem weighted_trace (l : _root_.Rat) (h : Hermitian) (ht : h.a+h.b=1) :
    (weighted l h).a + (weighted l h).b = 1 := by
  simp [weighted]
  grind


def mixGaussian (l : _root_.Rat) (z w : GaussianRat) : GaussianRat :=
  ⟨encode ((1-l)*scalar z.re+l*scalar w.re),
   encode ((1-l)*scalar z.im+l*scalar w.im)⟩

def mixMatrix (l : _root_.Rat) (m n : GMatrix2) : GMatrix2 :=
  ⟨mixGaussian l m.a00 n.a00, mixGaussian l m.a01 n.a01,
   mixGaussian l m.a10 n.a10, mixGaussian l m.a11 n.a11⟩

theorem weighted_matrix (l : _root_.Rat) (h : Hermitian) :
    matrix (weighted l h) = mixMatrix l (matrix h) (mmul (mmul xgate (matrix h)) xgate) := by
  rw [flip_matrix]
  have hx : (1-l)*h.x+l*h.x = h.x := by grind
  have hy : (1-l)*h.y+l*(-h.y) = (1-2*l)*h.y := by grind
  have hz : (1-l)*(-h.y)+l*h.y = -((1-2*l)*h.y) := by grind
  have zero : encode (0 + 0) = 0 := by
    apply scalar_injective
    rw [scalar_encode, scalar_zero]
    grind
  simp [matrix, weighted, flipH, mixMatrix, mixGaussian, scalar_encode, scalar_neg,
    scalar_zero, encode_neg, hx, hy, hz]
  exact zero.symm


def channel (l : _root_.Rat) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (d : Density) : Density :=
  ⟨weighted l d.m, weighted_positive l d.m hl0 hl1 d.positive,
    weighted_trace l d.m d.trace_one⟩

theorem channel_matrix (l : _root_.Rat) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (d : Density) :
    matrix (channel l hl0 hl1 d).m =
      mixMatrix l (matrix d.m) (mmul (mmul xgate (matrix d.m)) xgate) :=
  weighted_matrix l d.m



/-- On diagonal states the quantum channel acts as a binary symmetric
stochastic channel with conditional true probabilities l and 1-l. -/
theorem channel_diagonal (l p : _root_.Rat) :
    weighted l (diag (1-p) p) =
      diag (1 - BinaryChannel.output l (1-l) p)
        (BinaryChannel.output l (1-l) p) := by
  simp [weighted, diag, BinaryChannel.output]
  congr 1 <;> grind

theorem channel_diagonal_bounds (l p : _root_.Rat)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ BinaryChannel.output l (1-l) p ∧
      BinaryChannel.output l (1-l) p ≤ 1 := by
  have h : 0 ≤ 1-l := by grind
  have h' : 1-l ≤ 1 := by grind
  have law := BinaryChannel.law l (1-l) p hl0 hl1 h h' hp0 hp1
  constructor
  · exact law.1
  · have hc := law.2.1
    have he := law.2.2
    grind

end OmegaCodex.Cosmos.WeightedFlipChannel
