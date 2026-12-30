import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Functoriality
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.MatrixLines.Lines
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem samePLine (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {E' : PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') (lam : SgK B.𝒦 E → Fin n → ℕ) (δ δ' : Dat (liftLam lam) (inc h))
    (H H' : Subgroup (Γ p)) (hR : Rational B.𝒦 B.M ϖ δ H) (hR' : Rational B.𝒦 B.M ϖ δ' H') (hP : δ'.P = δ.P) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (S : PadicHodge.Dom E A) (δs : Dat (liftLam lam) S.o),
      Rational B.𝒦 B.M ϖ δs (H ⊓ H') ∧
      (∃ (δ₀ : Dat (liftLam lam) (inc (S.le S.x0))) (h₀ : E' ≤ S.fld S.x0),
        Over (S.pt S.x0) δs δ₀ ∧ Over (inc h₀) δ δ₀) ∧
      ∃ (δ₁ : Dat (liftLam lam) (inc (S.le S.x1))) (h₁ : E' ≤ S.fld S.x1),
        Over (S.pt S.x1) δs δ₁ ∧ Over (inc h₁) δ' δ₁ := by
  classical
  have B0 := PadicHodge.bas p
  have hA' : Coef p (OE E') := (B0.N.fin E' inferInstance).1
  let F : Polynomial (BdRPlusWithCoefficients p (OE E')) :=
    (ArtinAllFieldsProofs.PolynomialMatrixLine.matrixLinePolynomial δ.γ.val δ'.γ.val).det * (ArtinAllFieldsProofs.PolynomialMatrixLine.matrixLinePolynomial δ.M.val δ'.M.val).det
  have hdet : ∀ G : GL (Fin n) (BdRPlusWithCoefficients p (OE E')), IsUnit (G.val.det) := fun G =>
    (Matrix.isUnit_iff_isUnit_det _).1 G.isUnit
  have h0 : IsUnit (F.eval 0) := by
    simp only [F, Polynomial.eval_mul, ArtinAllFieldsProofs.PolynomialMatrixLine.eval_zero_det_matrixLinePolynomial]
    exact (hdet _).mul (hdet _)
  have h1 : IsUnit (F.eval 1) := by
    simp only [F, Polynomial.eval_mul, ArtinAllFieldsProofs.PolynomialMatrixLine.eval_one_det_matrixLinePolynomial]
    exact (hdet _).mul (hdet _)
  obtain ⟨A, _, _, S', hU⟩ := B0.U E' F inferInstance h0 h1
  let lγ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A) :=
    (1 - S'.sD) • δ.γ.val.map (xD S'.o) + S'.sD • δ'.γ.val.map (xD S'.o)
  let lM : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A) :=
    (1 - S'.sD) • δ.M.val.map (xD S'.o) + S'.sD • δ'.M.val.map (xD S'.o)
  have hU' : IsUnit lγ.det ∧ IsUnit lM.det := by
    have e : Polynomial.eval₂ (xD S'.o) S'.sD F = lγ.det * lM.det := by
      simp only [F, lγ, lM, Polynomial.eval₂_mul, ArtinAllFieldsProofs.PolynomialMatrixLine.eval2_det_matrixLinePolynomial]
    rw [← IsUnit.mul_iff, ← e]
    exact hU
  have uγ : IsUnit lγ := (Matrix.isUnit_iff_isUnit_det _).2 hU'.1
  have uM : IsUnit lM := (Matrix.isUnit_iff_isUnit_det _).2 hU'.2
  obtain ⟨δA, o1, -⟩ := (B0.L _ E n (liftLam lam) _ δ hA').map A S'.o (S'.res h).o S'.coef rfl
  obtain ⟨δA', o1', -⟩ := (B0.L _ E n (liftLam lam) _ δ' hA').map A S'.o (S'.res h).o S'.coef rfl
  have hA0 : δ'.A0 = δ.A0 := ArtinAllFieldsProofs.PolynomialMatrixLine.a0_eq hA' δ δ' hP
  have lat : δA.P.map (iota p A) * lγ = lM * Del (liftLam lam) (S'.res h).o := by
    rw [o1.1]
    exact ArtinAllFieldsProofs.PolynomialMatrixLine.lineLat B0 S' hA' δ δ' hP
  let δs : Dat (liftLam lam) (S'.res h).o :=
    ⟨δA.P, δA.Q, δA.c, δA.PQ, δA.A0, δA.phi, δA.sm, uγ.unit, uM.unit, by
      rw [IsUnit.unit_spec, IsUnit.unit_spec]; exact lat⟩
  have hRA := ((ratMap B ϖ δ).2.2 S'.o δA rfl o1).1 H hR
  have hRA' := ((ratMap B ϖ δ').2.2 S'.o δA' rfl o1').1 H' hR'
  refine ⟨A, inferInstance, inferInstance, S'.res h, δs, ?_, ?_, ?_⟩
  · refine ⟨le_inf hRA.geM hRA'.geM, inf_le_left.trans hRA.le, hRA.fixA0, ?_, fun g hg => hRA.res g hg.1⟩
    intro g hg
    have c1 := hRA.fixγ g hg.1
    have c2 := hRA'.fixγ g hg.2
    rw [o1.2.2] at c1
    rw [o1'.2.2] at c2
    show (uγ.unit.val).map (gD A g) = uγ.unit.val
    rw [IsUnit.unit_spec]
    exact ArtinAllFieldsProofs.PolynomialMatrixLine.lineFix S' g _ _ c1 c2
  · have hx := (B0.N.fin _ (S'.fin S'.x0)).1
    obtain ⟨δ₀, b0, -⟩ := (B0.L _ E n (liftLam lam) _ δ hA').map _ (inc (S'.le S'.x0))
      (inc ((S'.res h).le (S'.res h).x0)) hx rfl
    refine ⟨δ₀, S'.le S'.x0, ⟨?_, ?_, ?_⟩, b0⟩
    · show δ₀.P = δA.P.map (mx (S'.pt S'.x0)).B
      rw [b0.1, o1.1, ArtinAllFieldsProofs.PolynomialMatrixLine.map_map_point_eq_map_inclusion]
    · show (δ₀.A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p _)) =
        (δA.A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)).map (mx (S'.pt S'.x0)).B
      rw [b0.2.1, o1.2.1, ArtinAllFieldsProofs.PolynomialMatrixLine.map_map_point_eq_map_inclusion]
    · show (δ₀.γ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p _)) = (uγ.unit.val).map (xD (S'.pt S'.x0))
      rw [IsUnit.unit_spec, b0.2.2, ArtinAllFieldsProofs.PolynomialMatrixLine.matrixLine_map_point_zero S' S'.x0 S'.s0]
  · have hx := (B0.N.fin _ (S'.fin S'.x1)).1
    obtain ⟨δ₁, b1, -⟩ := (B0.L _ E n (liftLam lam) _ δ' hA').map _ (inc (S'.le S'.x1))
      (inc ((S'.res h).le (S'.res h).x1)) hx rfl
    refine ⟨δ₁, S'.le S'.x1, ⟨?_, ?_, ?_⟩, b1⟩
    · show δ₁.P = δA.P.map (mx (S'.pt S'.x1)).B
      rw [b1.1, hP, o1.1, ArtinAllFieldsProofs.PolynomialMatrixLine.map_map_point_eq_map_inclusion]
    · show (δ₁.A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p _)) =
        (δA.A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)).map (mx (S'.pt S'.x1)).B
      rw [b1.2.1, hA0, o1.2.1, ArtinAllFieldsProofs.PolynomialMatrixLine.map_map_point_eq_map_inclusion]
    · show (δ₁.γ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p _)) = (uγ.unit.val).map (xD (S'.pt S'.x1))
      rw [IsUnit.unit_spec, b1.2.2, ArtinAllFieldsProofs.PolynomialMatrixLine.matrixLine_map_point_one S' S'.x1 S'.s1]
end ArtinAllFieldsProofs.PotentialDiagonalisability
