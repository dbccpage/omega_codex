import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSectionChange.MatrixIdentities
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

theorem alg {K : Type} [Field K] {n : ℕ} (N1 N2 C1 C2 U1 U2 U1' U2' s M1 M2 : Matrix (Fin n) (Fin n) K)
    (f2 : U1' * N1 = M1 * (U1 * C1)) (f1 : U2' * N2 = M2 * (U2 * C2)) (f3 : s * M2 = M1 * s)
    (f4 : M1⁻¹ * M1 = 1) : N1⁻¹ * (U1'⁻¹ * s * U2') * N2 = C1⁻¹ * (U1⁻¹ * s * U2) * C2 := by
  have e1 : N1⁻¹ * (U1'⁻¹ * s * U2') * N2 = (U1' * N1)⁻¹ * s * (U2' * N2) := by
    rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
  have e2 : C1⁻¹ * (U1⁻¹ * s * U2) * C2 = (U1 * C1)⁻¹ * s * (U2 * C2) := by
    rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
  rw [e1, e2, f2, f1, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s M2, f3, Matrix.mul_assoc M1, ← Matrix.mul_assoc M1⁻¹ M1, f4, Matrix.one_mul]

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r j : ℕ} (hr : r < j) (hj : j + r ≤ n)
variable (q : W6 Q.x.K n r j) (ζ : (Fin r → Q.x.K) × (Fin r → Q.x.K)) (x : PP r Q.x.K)

include hr hj in
theorem arg_eq (hn : 2 * r < n) :
    (lowerUnipotentRow n r j x.1)⁻¹ * ((Q.factoredUnipotentSection n r (j - 1) (Tm Q hr hj (x, (q, ζ))).2.1 (Tm Q hr hj (x, (q, ζ))).2.2.1
      (Tm Q hr hj (x, (q, ζ))).2.2.2.1.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.1.2)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) *
      Q.factoredUnipotentSection n r (j - 1) 0 0 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.1 (Tm Q hr hj (x, (q, ζ))).2.2.2.2.2) * lowerUnipotentRow n r j x.2 =
    (upperUnipotentColumn n r j ζ.1)⁻¹ * ((Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
      Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2) * upperUnipotentColumn n r j ζ.2 := by
  have hs : Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) = Q.sX n r (Q.shiftedIndicatorMatrix n r j) :=
    Matrix.ext fun i c => by rw [sX_eJS_apply Q n r (j - 1) (by omega) hn, sX_eJS_apply Q n r j hj hn]
  have hv : mt1 (2 * Q.dv) x (a0 Q (q, ζ)) (j - 1) = 0 := by
    unfold mt1; rw [if_neg (by omega), if_neg (by omega)]
  have f4 : (1 + singleRowMatrix₂ n (j - 1) (mt1 (2 * Q.dv) x (a0 Q (q, ζ))))⁻¹ * (1 + singleRowMatrix₂ n (j - 1) (mt1 (2 * Q.dv) x (a0 Q (q, ζ)))) = 1 := by
    rw [Matrix.inv_eq_left_inv (F4 Q (j - 1) _ hv)]; exact F4 Q (j - 1) _ hv
  rw [← hs]
  exact alg _ _ _ _ _ _ _ _ _ _ _ (F2 Q hr hj q ζ x) (F1 Q hr hj q ζ x) (F3 Q hr hj x hn _) f4

end ArtinGaloisProofs.TriangularShearMeasure
