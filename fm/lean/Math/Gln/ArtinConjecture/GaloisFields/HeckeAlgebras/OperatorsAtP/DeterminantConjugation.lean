import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DoubleCosetFormula
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UOperatorCommutation
open ArtinGalois.Fam
section spec
variable {B : Base} {D : Datum B}

lemma locAt_unique {w : RamanujanSelberg.Pl D.K} {a : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)} {x y : FiniteAdelicGL₁₁ D}
    (hx : IsLocAt D w a x) (hy : IsLocAt D w a y) : x = y := by
  have key : ∀ v i j, (atW D v x).val i j = (atW D v y).val i j → x.val i j v = y.val i j v :=
    fun v i j h => h
  apply Units.ext; funext i j
  apply IsDedekindDomain.FiniteAdeleRing.ext; intro v
  apply key
  by_cases hv : v = w
  · subst hv; rw [hx.1, hy.1]
  · rw [hx.2 v hv, hy.2 v hv]

lemma blockDet_conj_diagonal {K : Type} [Field K] (k : ℕ) (Z g : GL (Fin D.N) K) (d : Fin D.N → K) (hd : ∀ i, d i ≠ 0)
    (hZ : Z.val = Matrix.diagonal d) : lowerBlockDet D k (Z * g * Z⁻¹) = lowerBlockDet D k g := by
  have hY : (Z * g * Z⁻¹).val * Z.val = Z.val * g.val := by
    simp only [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  have ent : ∀ i j, (Z * g * Z⁻¹).val i j * d j = d i * g.val i j := by
    intro i j
    have := congrFun (congrFun hY i) j
    rw [hZ, Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    exact this
  unfold lowerBlockDet
  set dI : {i : Fin D.N // k ≤ i.val} → K := fun i => d i
  have hm : (Matrix.of fun i j : {i : Fin D.N // k ≤ i.val} => (Z * g * Z⁻¹).val i j) * Matrix.diagonal dI =
      Matrix.diagonal dI * Matrix.of fun i j : {i : Fin D.N // k ≤ i.val} => g.val i j := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, dI]
    exact ent i j
  have h2 := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (Finset.univ.prod dI)] at h2
  have hne : Finset.univ.prod dI ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hd i
  exact mul_right_cancel₀ hne h2

end spec
end ArtinGaloisProofs.UOperatorCommutation
