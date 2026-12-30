import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMove.InverseMap
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMove
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF QS

theorem colMove {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] :
    ColMoveSt (F := F) (k := k) := by
  intro G Q n r j h1 h2 h3 h4 h5 Φ a₁ a₂ h U c f
  have hmp := mpS Q (n := n) (r := r) (j := j) c
  have hemb : MeasurableEmbedding (ColumnMoveMap Q n r j _ c) := (ColumnMoveEquiv Q n r j _ c).measurableEmbedding
  rw [← hmp.integral_comp hemb (fun q => MixedIntegrand Q n r j Φ a₁ a₂ (extendByZeroColumn Q h U) q *
      (Q.D.ψ (-(∑ i, lastRow Q q.1 i * cHat Q r c i)) : ℂ) *
        f (cMat Q r c *ᵥ (firstColumn Q q.2.2.1.2 - cHat Q r c)) (firstColumn Q q.2.2.2.2 - cHat Q r c))]
  congr 1
  funext q
  beta_reduce
  exact (pointwise Q h1 h2 h3 h4 h5 Φ a₁ a₂ h U c f q).symm

section TForm
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G) {n r j : ℕ} (h1 : 2 * r < n) (h2 : 0 < r) (h3 : r < j) (h4 : j < n) (h5 : n < j + r)
include h1 h2 h3 h4 h5

theorem pointT (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K)
    (c : Fin (j - 1 + r - n + 1) → Q.x.K) (f : (Fin r → Q.x.K) → (Fin r → Q.x.K) → ℂ) (q : MixedParameterSpace Q n r j) :
    MixedIntegrand Q n r j Φ a₁ a₂ (extendByColumn Q h U c) (InverseColumnMoveMap Q n r j _ c q) *
        f (firstColumn Q (InverseColumnMoveMap Q n r j _ c q).2.2.1.2) (firstColumn Q (InverseColumnMoveMap Q n r j _ c q).2.2.2.2) =
      MixedIntegrand Q n r j Φ a₁ a₂ (extendByZeroColumn Q h U) q * (Q.D.ψ (-(∑ i, lastRow Q q.1 i * cHat Q r c i)) : ℂ) *
        f (cMat Q r c *ᵥ (firstColumn Q q.2.2.1.2 - cHat Q r c)) (firstColumn Q q.2.2.2.2 - cHat Q r c) := by
  have := pointwise Q h1 h2 h3 h4 h5 Φ a₁ a₂ h U c f (InverseColumnMoveMap Q n r j _ c q)
  rw [S_T] at this
  exact this.symm

theorem mixedIntegrand_inverseColumnMoveMap (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K)
    (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    MixedIntegrand Q n r j Φ a₁ a₂ (extendByColumn Q h U c) (InverseColumnMoveMap Q n r j _ c q) =
      MixedIntegrand Q n r j Φ a₁ a₂ (extendByZeroColumn Q h U) q * (Q.D.ψ (-(∑ i, lastRow Q q.1 i * cHat Q r c i)) : ℂ) := by
  simpa using pointT Q h1 h2 h3 h4 h5 Φ a₁ a₂ h U c (fun _ _ => 1) q

theorem firstColumn_inverseColumnMoveMap_left (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    firstColumn Q (InverseColumnMoveMap Q n r j _ c q).2.2.1.2 = cMat Q r c *ᵥ (firstColumn Q q.2.2.1.2 - cHat Q r c) := by
  have ha : (j - 1 + r - n + 1) + n = j + r := by omega
  have e : (ColumnMoveMap Q n r j _ c (InverseColumnMoveMap Q n r j _ c q)).2.2.1.2 = q.2.2.1.2 := by rw [S_T]
  have this : cMat Q r c *ᵥ (firstColumn Q (ColumnMoveMap Q n r j _ c (InverseColumnMoveMap Q n r j _ c q)).2.2.1.2 - cHat Q r c) =
      firstColumn Q (InverseColumnMoveMap Q n r j _ c q).2.2.1.2 :=
    col1 Q h1 h2 h3 h4 h5 ha c (InverseColumnMoveMap Q n r j _ c q).2.2.1.1 (InverseColumnMoveMap Q n r j _ c q).2.2.1.2
  rw [e] at this
  exact this.symm

theorem firstColumn_inverseColumnMoveMap_right (c : Fin (j - 1 + r - n + 1) → Q.x.K) (q : MixedParameterSpace Q n r j) :
    firstColumn Q (InverseColumnMoveMap Q n r j _ c q).2.2.2.2 = firstColumn Q q.2.2.2.2 - cHat Q r c := by
  have ha : (j - 1 + r - n + 1) + n = j + r := by omega
  have e : (ColumnMoveMap Q n r j _ c (InverseColumnMoveMap Q n r j _ c q)).2.2.2.2 = q.2.2.2.2 := by rw [S_T]
  have this : firstColumn Q (ColumnMoveMap Q n r j _ c (InverseColumnMoveMap Q n r j _ c q)).2.2.2.2 - cHat Q r c = firstColumn Q (InverseColumnMoveMap Q n r j _ c q).2.2.2.2 :=
    col2 Q h1 h2 h3 h4 h5 ha c (InverseColumnMoveMap Q n r j _ c q).2.2.2.1 (InverseColumnMoveMap Q n r j _ c q).2.2.2.2
  rw [e] at this
  exact this.symm
end TForm
end ArtinGaloisProofs.ColumnMove

theorem ArtinGalois.EllipticWhittakerLocal.xColMove_holds : ArtinGalois.EllipticWhittakerLocal.XColMove := by
  unfold ArtinGalois.EllipticWhittakerLocal.XColMove
  intro F k _ _ _ _ _
  exact ArtinGaloisProofs.ColumnMove.colMove
