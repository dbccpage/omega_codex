import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.AlgebraicModelStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.ModelAlgebraicity
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.StrongApproximation
set_option autoImplicit false
noncomputable section
open scoped Classical
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosQ AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof ArtinAllFieldsLemmas.ParabolicMatrixModel

theorem ArtinAllFieldsProofs.P3_11.modEx_holds : ArtinAllFieldsProofs.P3_11.ModEx := by
  unfold ArtinAllFieldsProofs.P3_11.ModEx
  intro E _ a b l κ _ _ U W' hL i
  obtain ⟨Pm, Pn, h, h', hU, hW⟩ := hL
  obtain ⟨e₀, P, hR⟩ := lR_alg l
  obtain ⟨⟨e₁, P₁, hP₁⟩, e₂, P₂, hP₂⟩ :=
    AutomorphicCohomology.FactorwiseAlgebraicity.algebraicInEachFactor_holds (E →+* ℂ) κ l.δ a b (lR l) e₀ P Pm Pn h h' hR
  obtain ⟨r, Z, S, R'', hR'', h1, h2, h3⟩ := model_mat U i (LeviExteriorRep (lR l) Pm Pn h h')
    (Rf_commute_koszulMatrix U (lR l) e₀ P hR Pm Pn h h' hU)
    (fun g v hv => deg_kron _ _ i v hv)
  let φ : ArithmeticGroupCohomology.GLq E a × ArithmeticGroupCohomology.GLq E b →* ((E →+* ℂ) → GL (Fin a) ℂ) × ((E →+* ℂ) → GL (Fin b) ℂ) :=
    MonoidHom.prodMap (MonoidHom.pi fun τ => Matrix.GeneralLinearGroup.map τ)
      (MonoidHom.pi fun τ => Matrix.GeneralLinearGroup.map τ)
  obtain ⟨Q₁, hQ₁⟩ := exists_mvPolynomial_mul_mul_entry (fun x => LeviExteriorRep (lR l) Pm Pn h h' (x, 1)) _ _ P₁ hP₁ Z S
  obtain ⟨Q₂, hQ₂⟩ := exists_mvPolynomial_mul_mul_entry (fun y => LeviExteriorRep (lR l) Pm Pn h h' (1, y)) _ _ P₂ hP₂ Z S
  refine ⟨Fin r, inferInstance, inferInstance, R''.comp φ, Z.mulVecLin, ⟨h1, h2, ?_⟩, ?_, ?_⟩
  · intro m v hv hn
    rw [hW m]
    exact h3 (φ m) v hv hn
  · refine ⟨R''.comp (MonoidHom.inl _ _), e₁, Q₁, fun x p q => ?_, fun γ => ?_⟩
    · rw [← hQ₁ x p q]
      exact congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M p q * _) (hR'' (x, 1))
    · change R'' (φ (γ, 1)) = R'' ((fun τ => Matrix.GeneralLinearGroup.map τ γ), 1)
      congr 1
      exact Prod.ext rfl (funext fun τ => map_one (Matrix.GeneralLinearGroup.map (n := Fin b) τ))
  · refine ⟨R''.comp (MonoidHom.inr _ _), e₂, Q₂, fun x p q => ?_, fun γ => ?_⟩
    · rw [← hQ₂ x p q]
      exact congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M p q * _) (hR'' (1, x))
    · change R'' (φ (1, γ)) = R'' (1, (fun τ => Matrix.GeneralLinearGroup.map τ γ))
      congr 1
      exact Prod.ext (funext fun τ => map_one (Matrix.GeneralLinearGroup.map (n := Fin a) τ)) rfl
