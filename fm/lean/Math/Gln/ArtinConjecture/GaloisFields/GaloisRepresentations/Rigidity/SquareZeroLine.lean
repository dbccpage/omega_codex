import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix
open ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SquareZeroLineRigidity

structure Line (E B : Type) [Field E] [CommRing B] [Algebra E B] where
  k : E →+ B
  sq : ∀ x y, k x * k y = 0
  lin : ∀ x y, k x * algebraMap E B y = k (x * y)
  inj : Function.Injective k

section line
variable {E B : Type} [Field E] [CommRing B] [Algebra E B] {n : Type} [Fintype n] [DecidableEq n]
variable (L : Line E B)

def K (M : Matrix n n E) : Matrix n n B := M.map L.k

def CongruentOnLine (R : Matrix n n B) (r : Matrix n n E) : Prop := ∀ x i j, L.k x * R i j = L.k (x * r i j)

theorem K_apply (M : Matrix n n E) (i j : n) : K L M i j = L.k (M i j) := rfl

theorem K_add (M N : Matrix n n E) : K L (M + N) = K L M + K L N := by
  ext i j; simp [K_apply]

theorem K_sub (M N : Matrix n n E) : K L (M - N) = K L M - K L N := by
  ext i j; simp [K_apply]

theorem K_neg (M : Matrix n n E) : K L (-M) = -K L M := by
  ext i j; simp [K_apply]

theorem K_zero : K L (0 : Matrix n n E) = 0 := by
  ext i j; simp [K_apply]

theorem K_transpose (M : Matrix n n E) : K L Mᵀ = (K L M)ᵀ := by
  ext i j; simp [K_apply]

theorem K_inj {M N : Matrix n n E} (h : K L M = K L N) : M = N := by
  ext i j; exact L.inj (by simpa [K_apply] using congrFun (congrFun h i) j)

theorem lineMatrix_mul_lineMatrix_eq_zero (M N : Matrix n n E) : K L M * K L N = 0 := by
  ext i j; simp [Matrix.mul_apply, K_apply, L.sq]

theorem K_mul {R : Matrix n n B} {r : Matrix n n E} (h : CongruentOnLine L R r) (M : Matrix n n E) :
    K L M * R = K L (M * r) := by
  ext i j; simp only [Matrix.mul_apply, K_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => h _ _ _

theorem mul_K {R : Matrix n n B} {r : Matrix n n E} (h : CongruentOnLine L R r) (M : Matrix n n E) :
    R * K L M = K L (r * M) := by
  ext i j; simp only [Matrix.mul_apply, K_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, h, mul_comm]

theorem Md_map_algebraMap (r : Matrix n n E) : CongruentOnLine L (r.map (algebraMap E B)) r := fun x i j => L.lin x (r i j)

theorem Md_one_one : CongruentOnLine L (1 : Matrix n n B) 1 := by
  intro x i j
  by_cases h : i = j
  · simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply, h]

theorem Md_mul_mul {R S : Matrix n n B} {r s : Matrix n n E} (hR : CongruentOnLine L R r) (hS : CongruentOnLine L S s) :
    CongruentOnLine L (R * S) (r * s) := by
  intro x i j
  simp only [Matrix.mul_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, hR, hS, mul_assoc]

theorem Md_transpose_transpose {R : Matrix n n B} {r : Matrix n n E} (h : CongruentOnLine L R r) : CongruentOnLine L Rᵀ rᵀ := fun x i j => h x j i

theorem Md_of_mul_eq_one {R R' : Matrix n n B} {r r' : Matrix n n E} (h : CongruentOnLine L R r) (hR : R * R' = 1) (hr : r' * r = 1) :
    CongruentOnLine L R' r' := by
  intro x i j
  have e1 : K L (x • r') * R = K L (x • 1) := by rw [K_mul L h, Matrix.smul_mul, hr]
  have e2 : K L (x • 1) * R' = K L (x • r') := by rw [← e1, Matrix.mul_assoc, hR, Matrix.mul_one]
  have e3 := congrFun (congrFun e2 i) j
  rw [Matrix.smul_one_eq_diagonal, K, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul] at e3
  simpa [K_apply] using e3

end line

section gl
variable {E B : Type} [Field E] [CommRing B] [Algebra E B] {m : ℕ}
variable (L : Line E B)

theorem th_val (u : ℤˣ) (X : GL (Fin m) B) : (th u X).val = if u = 1 then X.val else (X⁻¹).valᵀ := by
  unfold th inverseTranspose₆; split_ifs <;> rfl

def auxiliaryDerivationDatum (u : ℤˣ) (ri U : Matrix (Fin m) (Fin m) E) : Matrix (Fin m) (Fin m) E :=
  if u = 1 then U else -(ri * U * ri)ᵀ

def thE (u : ℤˣ) (r ri : Matrix (Fin m) (Fin m) E) : Matrix (Fin m) (Fin m) E := if u = 1 then r else riᵀ

def twistedConjDeriv (u : ℤˣ) (M : Matrix (Fin m) (Fin m) E) : Matrix (Fin m) (Fin m) E := if u = 1 then M else -Mᵀ

theorem inv_pert {R P : GL (Fin m) B} {r ri U : Matrix (Fin m) (Fin m) E}
    (hR : CongruentOnLine L R.val r) (hRi : CongruentOnLine L (R⁻¹).val ri) (hr : r * ri = 1) (hP : P.val = R.val + K L U) :
    (P⁻¹).val = (R⁻¹).val - K L (ri * U * ri) := by
  have e : r * (ri * U * ri) = U * ri := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hr, Matrix.one_mul]
  have h1 : P.val * ((R⁻¹).val - K L (ri * U * ri)) = 1 := by
    rw [hP, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      mul_K L hR, K_mul L hRi, lineMatrix_mul_lineMatrix_eq_zero, e]
    simp
  calc (P⁻¹).val = (P⁻¹).val * (P.val * ((R⁻¹).val - K L (ri * U * ri))) := by rw [h1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem th_pert (u : ℤˣ) {R P : GL (Fin m) B} {r ri U : Matrix (Fin m) (Fin m) E}
    (hR : CongruentOnLine L R.val r) (hRi : CongruentOnLine L (R⁻¹).val ri) (hr : r * ri = 1) (hP : P.val = R.val + K L U) :
    (th u P).val = (th u R).val + K L (auxiliaryDerivationDatum u ri U) := by
  rw [th_val, th_val]; unfold auxiliaryDerivationDatum; split_ifs
  · exact hP
  · rw [inv_pert L hR hRi hr hP, Matrix.transpose_sub, ← K_transpose, sub_eq_add_neg, K_neg]

theorem Md_th_thE (u : ℤˣ) {R : GL (Fin m) B} {r ri : Matrix (Fin m) (Fin m) E}
    (hR : CongruentOnLine L R.val r) (hRi : CongruentOnLine L (R⁻¹).val ri) : CongruentOnLine L (th u R).val (thE u r ri) := by
  rw [th_val]; unfold thE; split_ifs
  · exact hR
  · exact Md_transpose_transpose L hRi

def Coc (u : ℤˣ) (ra rb rbi Ua Ub Uab : Matrix (Fin m) (Fin m) E) : Matrix (Fin m) (Fin m) E :=
  Uab - Ua * thE u rb rbi - ra * auxiliaryDerivationDatum u rbi Ub

theorem cocyc {Ra Rb Rab Pa Pb Pab : GL (Fin m) B} {u : ℤˣ} {ra rb rbi Ua Ub Uab : Matrix (Fin m) (Fin m) E}
    (hom : Rab = Ra * th u Rb) (hRa : CongruentOnLine L Ra.val ra) (hRb : CongruentOnLine L Rb.val rb) (hRbi : CongruentOnLine L (Rb⁻¹).val rbi)
    (hrb : rb * rbi = 1) (hPa : Pa.val = Ra.val + K L Ua) (hPb : Pb.val = Rb.val + K L Ub)
    (hPab : Pab.val = Rab.val + K L Uab) :
    Pab.val - (Pa * th u Pb).val = K L (Coc u ra rb rbi Ua Ub Uab) := by
  rw [Units.val_mul, th_pert L u hRb hRbi hrb hPb, hPa, hPab, hom, Units.val_mul]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, mul_K L hRa, K_mul L (Md_th_thE L u hRb hRbi), lineMatrix_mul_lineMatrix_eq_zero]
  unfold Coc
  rw [K_sub, K_sub]
  abel

theorem conj_pert (u : ℤˣ) {Xe R : GL (Fin m) B} {r M : Matrix (Fin m) (Fin m) E}
    (hR : CongruentOnLine L R.val r) (hX : Xe.val = 1 + K L M) :
    (Xe * R * th u Xe⁻¹).val = R.val + K L (M * r - r * twistedConjDeriv u M) := by
  have hi : (Xe⁻¹).val = 1 - K L M := by
    have := inv_pert L (R := 1) (P := Xe) (r := 1) (ri := 1) (U := M) (by simpa using Md_one_one L)
      (by simpa using Md_one_one L) (Matrix.one_mul 1) (by simpa using hX)
    simpa using this
  have ht : (th u Xe⁻¹).val = 1 - K L (twistedConjDeriv u M) := by
    rw [th_val]; unfold twistedConjDeriv; split_ifs
    · exact hi
    · rw [inv_inv, hX, Matrix.transpose_add, Matrix.transpose_one, ← K_transpose, K_neg, sub_neg_eq_add]
  rw [Units.val_mul, Units.val_mul, ht, hX, Matrix.add_mul, Matrix.one_mul, K_mul L hR, Matrix.mul_sub,
    Matrix.mul_one, Matrix.add_mul, mul_K L hR, lineMatrix_mul_lineMatrix_eq_zero, K_sub]
  abel

def oneAddLineUnit (M : Matrix (Fin m) (Fin m) E) : GL (Fin m) B :=
  ⟨1 + K L M, 1 - K L M, by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, lineMatrix_mul_lineMatrix_eq_zero]; abel,
    by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, lineMatrix_mul_lineMatrix_eq_zero]; abel⟩

theorem oneAddLineUnit_val (M : Matrix (Fin m) (Fin m) E) : (oneAddLineUnit L M).val = 1 + K L M := rfl

end gl
end ArtinGaloisProofs.SquareZeroLineRigidity
