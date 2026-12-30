import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.ImagePoint
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem det_upperLeftEmbedSplit_uT' (l r : ℕ) (U : QL.Tri l → Q.x.K) : (Q.upperLeftEmbedSplit l r (Q.uT U)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
    split_ifs <;> simp_all
  · intro i c hci
    simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
    have hci' : c.val < i.val := hci
    split_ifs <;> first
      | rfl
      | (exfalso; simp only [Fin.ext_iff, Fin.lt_def] at *; omega)

def a1G {l r : ℕ} (U : QL.Tri l → Q.x.K) (g : Q.x.G r) : Q.x.G r :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Q.upperLeftEmbedSplit l r (Q.uT U) * g.val)
    (by rw [det_mul, det_upperLeftEmbedSplit_uT', one_mul]; exact Matrix.GeneralLinearGroup.det_ne_zero g)

theorem det_unitriangular_translate_eq_det {l r : ℕ} (U : QL.Tri l → Q.x.K) (g : Q.x.G r) : (a1G Q U g).val.det = g.val.det := by
  show (Q.upperLeftEmbedSplit l r (Q.uT U) * g.val).det = _
  rw [det_mul, det_upperLeftEmbedSplit_uT', one_mul]

theorem neg_det_norm {r : ℕ} (g : Q.x.G r) : ‖(-g).val.det‖ = ‖g.val.det‖ := by
  rw [Units.val_neg, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem char_eq (p₁ p₂ : ℂ) (a b u : Q.x.K) :
    conj (p₁ * (Q.D.ψ (a + u) : ℂ)) * (p₂ * (Q.D.ψ (b + u) : ℂ)) = conj p₁ * p₂ * (Q.D.ψ (-a + b) : ℂ) := by
  rw [map_mul, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  have e : (Q.D.ψ (-a + b) : ℂ) = (Q.D.ψ (-(a + u)) : ℂ) * (Q.D.ψ (b + u) : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]; congr 2; ring
  rw [e]
  ring

end ArtinGaloisProofs.StepLeftSideReduction
