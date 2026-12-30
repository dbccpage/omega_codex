import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitBaseStep.Fubini
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.FibreMeasures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepZero
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF QS

section aux
variable {x : LocalCorrespondence.LF} {r : ℕ}

def tU (g : x.G r) : x.G r :=
  ⟨g.valᵀ, (g⁻¹).valᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩

theorem mulVec_eq_vecMul_transposeUnit (g : x.G r) (z : Fin r → x.K) : g.val *ᵥ z = z ᵥ* (tU g).val :=
  (Matrix.vecMul_transpose g.val z).symm

theorem norm_det_transposeUnit (g : x.G r) : ‖(tU g).val.det‖ = ‖g.val.det‖ := by
  show ‖(g.valᵀ).det‖ = _; rw [Matrix.det_transpose]

theorem det_inv_norm (g : x.G r) : ‖(g⁻¹).val.det‖⁻¹ = ‖g.val.det‖ := by
  have h : (g⁻¹).val.det * g.val.det = 1 := by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  have h2 : ‖(g⁻¹).val.det‖ * ‖g.val.det‖ = 1 := by rw [← norm_mul, h, norm_one]
  rw [inv_eq_of_mul_eq_one_right h2]

theorem det_norm_ne (g : x.G r) : ‖g.val.det‖ ≠ 0 :=
  norm_ne_zero_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero g)

theorem sum_vecMul (a : Matrix (Fin r) (Fin r) x.K) (y z : Fin r → x.K) :
    ∑ i, (y ᵥ* a) i * z i = ∑ i, y i * (a *ᵥ z) i :=
  (Matrix.dotProduct_mulVec y a z).symm

theorem eta_tr (D : LocalCorrespondence.Ms x) (η : (Fin r → x.K) × (Fin r → x.K) → ℂ) (g₁ g₂ : x.G r)
    (z : (Fin r → x.K) × (Fin r → x.K)) :
    ∫ x, η x * (D.ψ (-(∑ i, x.1 i * z.1 i) + ∑ i, x.2 i * z.2 i) : ℂ) ∂mu2 D r =
      ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) * ∫ y, η (y.1 ᵥ* g₁.val, y.2 ᵥ* g₂.val) *
        (D.ψ (-(∑ i, y.1 i * (g₁.val *ᵥ z.1) i) + ∑ i, y.2 i * (g₂.val *ᵥ z.2) i) : ℂ) ∂mu2 D r := by
  have e := pair_subst D g₁ g₂ fun x => η x * (D.ψ (-(∑ i, x.1 i * z.1 i) + ∑ i, x.2 i * z.2 i) : ℂ)
  simp only [sum_vecMul] at e
  rw [e, ← mul_assoc, ← Complex.ofReal_mul]
  have h1 := det_norm_ne g₁
  have h2 := det_norm_ne g₂
  rw [show ‖g₁.val.det‖ * ‖g₂.val.det‖ * (‖g₁.val.det‖⁻¹ * ‖g₂.val.det‖⁻¹) = 1 by field_simp,
    Complex.ofReal_one, one_mul]

theorem nRow_zero {n j : ℕ} : lowerUnipotentRow (x := x) n r j 0 = 1 := by
  ext i c
  simp only [lowerUnipotentRow, Matrix.of_apply, Matrix.one_apply, Pi.zero_apply]
  split_ifs <;> rfl
end aux

section main
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

def LowerLevelEtaIntegrand (Q : QS G) (n r j : ℕ) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (y : ((Fin r → Q.x.K) × (Fin r → Q.x.K))) (p : ((Fin ((j - 1) - r) × Fin r → Q.x.K) × ((QL.TYd n r (j - 1) → Q.x.K) × (((QL.TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) × ((QL.TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)))))) : ℂ :=
  Ψ ((lowerUnipotentRow n r j y.1)⁻¹ * ((Q.factoredUnipotentSection n r (j - 1) p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) * Q.factoredUnipotentSection n r (j - 1) 0 0 p.2.2.2.1 p.2.2.2.2) *
    lowerUnipotentRow n r j y.2) * conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 p.2.2.2.1 p.2.2.2.2)

def LevelRightIntegrand (Q : QS G) (n r j : ℕ) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (w : ((Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) × ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))))) × ((Fin r → Q.x.K) × (Fin r → Q.x.K))) : ℂ :=
  Ψ ((upperUnipotentColumn n r j w.2.1)⁻¹ * ((Q.factoredUnipotentSection n r j w.1.1 w.1.2.1 w.1.2.2.1.1 w.1.2.2.1.2)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) * Q.factoredUnipotentSection n r j 0 0 w.1.2.2.2.1 w.1.2.2.2.2) * upperUnipotentColumn n r j w.2.2) *
    conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j w.1.1 w.1.2.1 w.1.2.2.1.1 w.1.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j 0 0 w.1.2.2.2.1 w.1.2.2.2.2)

def ee (Q : QS G) {W : Type} (r : ℕ) (y : ((Fin r → Q.x.K) × (Fin r → Q.x.K))) (w : W × ((Fin r → Q.x.K) × (Fin r → Q.x.K))) : ℂ :=
  (Q.D.ψ (-(∑ i, y.1 i * w.2.1 i) + ∑ i, y.2 i * w.2.2 i) : ℂ)

def Phg (Q : QS G) {n r : ℕ} (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (g₁ g₂ : Q.x.G r) :
    Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun t => Φ ((upperLeftBlockEmbed n g₁.val)⁻¹ * t * upperLeftBlockEmbed n g₂.val)

theorem integrand_eq_norm_det_mul_integral (Q : QS G) {n r j : ℕ} (hr : r ≤ n) (hj : r < j) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (η : ((Fin r → Q.x.K) × (Fin r → Q.x.K)) → ℂ) (g₁ g₂ : Q.x.G r) (p : ((Fin ((j - 1) - r) × Fin r → Q.x.K) × ((QL.TYd n r (j - 1) → Q.x.K) × (((QL.TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) × ((QL.TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)))))) :
    (∫ x, η x * Φ ((lowerUnipotentRow n r j x.1)⁻¹ * ((Q.factoredUnipotentSection n r (j - 1) p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 * upperLeftBlockEmbed n g₁.val)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) *
        (Q.factoredUnipotentSection n r (j - 1) 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) * lowerUnipotentRow n r j x.2) ∂mu2 Q.D r) *
      conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 p.2.2.2.1 p.2.2.2.2) =
    ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) *
      ∫ y, η (y.1 ᵥ* g₁.val, y.2 ᵥ* g₂.val) * LowerLevelEtaIntegrand Q n r j (Phg Q Φ g₁ g₂) y p ∂mu2 Q.D r := by
  rw [← integral_mul_const, ← integral_mul_const]
  have hF : ∀ x : ((Fin r → Q.x.K) × (Fin r → Q.x.K)), η x * Φ ((lowerUnipotentRow n r j x.1)⁻¹ * ((Q.factoredUnipotentSection n r (j - 1) p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 * upperLeftBlockEmbed n g₁.val)⁻¹ *
      Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) * (Q.factoredUnipotentSection n r (j - 1) 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) * lowerUnipotentRow n r j x.2) *
      conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 p.2.2.2.1 p.2.2.2.2) =
      (fun y : ((Fin r → Q.x.K) × (Fin r → Q.x.K)) => η (y.1 ᵥ* g₁.val, y.2 ᵥ* g₂.val) * LowerLevelEtaIntegrand Q n r j (Phg Q Φ g₁ g₂) y p)
        (x.1 ᵥ* (g₁⁻¹).val, x.2 ᵥ* (g₂⁻¹).val) := fun x => by
    simp only [LowerLevelEtaIntegrand, Phg]
    rw [pull_g, row_pull hr hj, vecMul_vecMul, vecMul_vecMul, Units.inv_mul, Units.inv_mul, vecMul_one,
      vecMul_one]
    simp only [mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall hF), pair_subst Q.D g₁⁻¹ g₂⁻¹
    (fun y : (Fin r → Q.x.K) × (Fin r → Q.x.K) => η (y.1 ᵥ* g₁.val, y.2 ᵥ* g₂.val) * LowerLevelEtaIntegrand Q n r j (Phg Q Φ g₁ g₂) y p),
    det_inv_norm, det_inv_norm]
end main

section main2
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
theorem eq_integral_integral_mul_levelRightIntegrand (Q : QS G) {n r j : ℕ} (hr : r ≤ n) (hj : r ≤ j) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (η : ((Fin r → Q.x.K) × (Fin r → Q.x.K)) → ℂ) (g₁ g₂ : Q.x.G r) (q : ((Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) × ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))))) :
    (∫ z, (∫ x, η x * (Q.D.ψ (-(∑ i, x.1 i * z.1 i) + ∑ i, x.2 i * z.2 i) : ℂ) ∂mu2 Q.D r) *
        Φ ((upperUnipotentColumn n r j z.1)⁻¹ * ((Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 * upperLeftBlockEmbed n g₁.val)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
          (Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) * upperUnipotentColumn n r j z.2) ∂mu2 Q.D r) *
      conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2) =
    ∫ ζ, (∫ y, η (y.1 ᵥ* g₁.val, y.2 ᵥ* g₂.val) * ee Q r y (q, ζ) ∂mu2 Q.D r) *
      LevelRightIntegrand Q n r j (Phg Q Φ g₁ g₂) (q, ζ) ∂mu2 Q.D r := by
  rw [← integral_mul_const, ← integral_mul_const]
  let Gf : ((Fin r → Q.x.K) × (Fin r → Q.x.K)) → ℂ := fun ζ => ((‖g₁.val.det‖ * ‖g₂.val.det‖ : ℝ) : ℂ) *
    ((∫ y, η (y.1 ᵥ* g₁.val, y.2 ᵥ* g₂.val) * ee Q r y (q, ζ) ∂mu2 Q.D r) * LevelRightIntegrand Q n r j (Phg Q Φ g₁ g₂) (q, ζ))
  have hF : ∀ z : ((Fin r → Q.x.K) × (Fin r → Q.x.K)), (∫ x, η x * (Q.D.ψ (-(∑ i, x.1 i * z.1 i) + ∑ i, x.2 i * z.2 i) : ℂ) ∂mu2 Q.D r) *
        Φ ((upperUnipotentColumn n r j z.1)⁻¹ * ((Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 * upperLeftBlockEmbed n g₁.val)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
          (Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) * upperUnipotentColumn n r j z.2) *
      conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j q.1 q.2.1 q.2.2.1.1 q.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j 0 0 q.2.2.2.1 q.2.2.2.2) = Gf (z.1 ᵥ* (tU g₁).val, z.2 ᵥ* (tU g₂).val) := fun z => by
    simp only [Gf, LevelRightIntegrand, Phg, ee]
    rw [eta_tr Q.D η g₁ g₂ z, pull_g, col_pull hr hj, mulVec_eq_vecMul_transposeUnit, mulVec_eq_vecMul_transposeUnit]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hF), pair_subst Q.D (tU g₁) (tU g₂) Gf, norm_det_transposeUnit, norm_det_transposeUnit]
  simp only [Gf]
  rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have h1 := det_norm_ne g₁
  have h2 := det_norm_ne g₂
  rw [show ‖g₁.val.det‖⁻¹ * ‖g₂.val.det‖⁻¹ * (‖g₁.val.det‖ * ‖g₂.val.det‖) = 1 by field_simp,
    Complex.ofReal_one, one_mul]
end main2

end ArtinGaloisProofs.SplitOrbitStepZero
