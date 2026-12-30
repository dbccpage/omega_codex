import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.LieAlgebraStatements

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K

section
variable {K m : Type} [Field K] [Fintype m] [DecidableEq m] {Ω : Matrix m m K}

def alternatingFormOfMatrix (Ω : Matrix m m K) (x y : m → K) : K := (x ᵥ* Ω) ⬝ᵥ y
def rankOneOfForm (Ω : Matrix m m K) (x y : m → K) : Matrix m m K := vecMulVec x (y ᵥ* Ω)

theorem rankOneOfForm_mulVec (x y z : m → K) : rankOneOfForm Ω x y *ᵥ z = alternatingFormOfMatrix Ω y z • x := by
  simp [rankOneOfForm, alternatingFormOfMatrix, vecMulVec_mulVec]

theorem alternatingFormOfMatrix_antisymm (hΩ : Ωᵀ = -Ω) (x y : m → K) : alternatingFormOfMatrix Ω x y = -alternatingFormOfMatrix Ω y x := by
  unfold alternatingFormOfMatrix
  rw [← mulVec_transpose, hΩ, neg_mulVec, neg_dotProduct, dotProduct_comm (Ω *ᵥ x) y, dotProduct_mulVec]

theorem alternatingFormOfMatrix_self [CharZero K] (hΩ : Ωᵀ = -Ω) (x : m → K) : alternatingFormOfMatrix Ω x x = 0 :=
  CharZero.eq_neg_self_iff.1 (alternatingFormOfMatrix_antisymm hΩ x x)

theorem alternatingFormOfMatrix_add_left (x x' y : m → K) : alternatingFormOfMatrix Ω (x + x') y = alternatingFormOfMatrix Ω x y + alternatingFormOfMatrix Ω x' y := by
  simp [alternatingFormOfMatrix, add_vecMul, add_dotProduct]
theorem alternatingFormOfMatrix_add_right (x y y' : m → K) : alternatingFormOfMatrix Ω x (y + y') = alternatingFormOfMatrix Ω x y + alternatingFormOfMatrix Ω x y' := by
  simp [alternatingFormOfMatrix, dotProduct_add]
theorem alternatingFormOfMatrix_smul_left (c : K) (x y : m → K) : alternatingFormOfMatrix Ω (c • x) y = c * alternatingFormOfMatrix Ω x y := by
  simp [alternatingFormOfMatrix, smul_vecMul, smul_dotProduct]
theorem alternatingFormOfMatrix_smul_right (c : K) (x y : m → K) : alternatingFormOfMatrix Ω x (c • y) = c * alternatingFormOfMatrix Ω x y := by
  simp [alternatingFormOfMatrix, dotProduct_smul]
theorem rankOneOfForm_add_left (x x' y : m → K) : rankOneOfForm Ω (x + x') y = rankOneOfForm Ω x y + rankOneOfForm Ω x' y := by
  simp [rankOneOfForm, add_vecMulVec]
theorem rankOneOfForm_add_right (x y y' : m → K) : rankOneOfForm Ω x (y + y') = rankOneOfForm Ω x y + rankOneOfForm Ω x y' := by
  simp [rankOneOfForm, add_vecMul, vecMulVec_add]
theorem rankOneOfForm_smul_left (c : K) (x y : m → K) : rankOneOfForm Ω (c • x) y = c • rankOneOfForm Ω x y := by
  simp [rankOneOfForm, smul_vecMulVec]
theorem rankOneOfForm_smul_right (c : K) (x y : m → K) : rankOneOfForm Ω x (c • y) = c • rankOneOfForm Ω x y := by
  simp [rankOneOfForm, smul_vecMul, vecMulVec_smul]

theorem rankOneOfForm_self_mul_self [CharZero K] (hΩ : Ωᵀ = -Ω) (v : m → K) : rankOneOfForm Ω v v * rankOneOfForm Ω v v = 0 := by
  have e := alternatingFormOfMatrix_self hΩ v
  unfold alternatingFormOfMatrix at e
  ext i j
  simp [rankOneOfForm, vecMulVec_mul_vecMulVec, e, vecMulVec_apply]

theorem rankOneOfForm_self_mul_mul_self (v : m → K) (b : Matrix m m K) : rankOneOfForm Ω v v * b * rankOneOfForm Ω v v = alternatingFormOfMatrix Ω v (b *ᵥ v) • rankOneOfForm Ω v v := by
  simp only [rankOneOfForm, alternatingFormOfMatrix, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMul_vecMulVec, vecMulVec_smul, dotProduct_mulVec]

theorem rankOneOfForm_self_commutator (v x y : m → K) : rankOneOfForm Ω v v * rankOneOfForm Ω x y - rankOneOfForm Ω x y * rankOneOfForm Ω v v = alternatingFormOfMatrix Ω v x • rankOneOfForm Ω v y - alternatingFormOfMatrix Ω y v • rankOneOfForm Ω x v := by
  simp only [rankOneOfForm, alternatingFormOfMatrix, vecMulVec_mul_vecMulVec, vecMulVec_smul]

theorem trace_rankOneOfForm (x y : m → K) : (rankOneOfForm Ω x y).trace = alternatingFormOfMatrix Ω y x := by
  show (vecMulVec x (y ᵥ* Ω)).trace = (y ᵥ* Ω) ⬝ᵥ x
  rw [trace_vecMulVec, dotProduct_comm]
end
end ProPGrothendieck.BigImage₂
