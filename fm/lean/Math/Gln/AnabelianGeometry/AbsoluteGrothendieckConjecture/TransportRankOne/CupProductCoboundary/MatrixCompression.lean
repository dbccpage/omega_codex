import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.KernelOverSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.JetsInKernel

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 PowerSeries
noncomputable section

section Cmp
variable {CC : Type} [Field CC] {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable (Zp : (ι → CC) → Prop) (B : Matrix ι (Fin d) CC) (P : Matrix (Fin d) ι CC)
  (hB : ∀ v, Zp (B.mulVec v)) (hBP : ∀ u, Zp u → B.mulVec (P.mulVec u) = u)
include hB hBP

theorem matrix_compression_mul {M M' : Matrix ι ι CC} (hM' : ∀ u, Zp u → Zp (M'.mulVec u)) :
    (P * M * B) * (P * M' * B) = P * (M * M') * B := matrix_ext_of_mulVec₂ fun v => by
  simp only [← Matrix.mulVec_mulVec]
  rw [hBP _ (hM' _ (hB v))]

theorem matrix_compression_pow (hPB : P * B = 1) {M : Matrix ι ι CC} (hM : ∀ u, Zp u → Zp (M.mulVec u)) (n : ℕ) :
    (P * M * B) ^ n = P * M ^ n * B := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hPB]
  | succ n ih => rw [pow_succ, ih, matrix_compression_mul Zp B P hB hBP hM, ← pow_succ]

theorem matrix_compression_eq_one (hPB : P * B = 1) {M : Matrix ι ι CC} (h : ∀ u, Zp u → M.mulVec u = u) :
    P * M * B = 1 := matrix_ext_of_mulVec₂ fun v => by
  simp only [← Matrix.mulVec_mulVec]
  rw [h _ (hB v), Matrix.mulVec_mulVec, hPB]

theorem matrix_compression_eq_smul {M M' : Matrix ι ι CC} (c : CC) (h : ∀ u, Zp u → M.mulVec u = c • M'.mulVec u) :
    P * M * B = c • (P * M' * B) := matrix_ext_of_mulVec₂ fun v => by
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  rw [h _ (hB v), Matrix.mulVec_smul]

end Cmp

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}

theorem oneJetBlockMatrix_one : oneJetBlockMatrix (1 : Matrix (Fin R) (Fin R) (PowerSeries CC)) 0 = 1 := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [oneJetBlockMatrix, Matrix.one_apply, hij]

theorem oneJetBlockMatrix_pow (X : Matrix (Fin R) (Fin R) (PowerSeries CC)) (b : CC) (n : ℕ) :
    oneJetBlockMatrix (X ^ n) (n * b) = oneJetBlockMatrix X b ^ n := by
  induction n with
  | zero => simp [oneJetBlockMatrix_one]
  | succ n ih => rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul, oneJetBlockMatrix_mul, ih]

theorem oneJetBlockMatrix_pow_mulVec_eq_self {X : Matrix (Fin R) (Fin R) (PowerSeries CC)} {b : CC} {q : ℕ} {δ : Fin R → PowerSeries CC}
    (hq : ∃ m, X ^ q = es (- (q : CC) * b) • (1 : Matrix (Fin R) (Fin R) (PowerSeries CC)) - Matrix.vecMulVec m δ)
    (u : Fin R ⊕ Fin R → CC) (hu : isKernelOneJet δ u) : (oneJetBlockMatrix X b ^ q).mulVec u = u := by
  obtain ⟨m, hm⟩ := hq
  have e : (q : CC) * b = -(-(q : CC) * b) := by ring
  rw [← oneJetBlockMatrix_pow, hm, oneJetBlockMatrix_sub, e, jetBlock_expSeries_smul_one, Matrix.sub_mulVec, jetBlock_vecMulVec_mulVec_eq_zero m δ _ hu, Matrix.one_mulVec,
    sub_zero]

theorem oneJetBlockMatrix_mul_mulVec_eq_smul_comm {X Y : Matrix (Fin R) (Fin R) (PowerSeries CC)} {b b' c : CC} {δ : Fin R → PowerSeries CC}
    (hc : ∃ m, X * Y = (C c : PowerSeries CC) • (Y * X) - Matrix.vecMulVec m δ)
    (u : Fin R ⊕ Fin R → CC) (hu : isKernelOneJet δ u) :
    (oneJetBlockMatrix X b * oneJetBlockMatrix Y b').mulVec u = c • (oneJetBlockMatrix Y b' * oneJetBlockMatrix X b).mulVec u := by
  obtain ⟨m, hm⟩ := hc
  rw [← oneJetBlockMatrix_mul, ← oneJetBlockMatrix_mul, hm, oneJetBlockMatrix_sub, oneJetBlockMatrix_smul, Matrix.sub_mulVec, jetBlock_vecMulVec_mulVec_eq_zero m δ _ hu, sub_zero,
    add_comm b b', Matrix.smul_mulVec]

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
