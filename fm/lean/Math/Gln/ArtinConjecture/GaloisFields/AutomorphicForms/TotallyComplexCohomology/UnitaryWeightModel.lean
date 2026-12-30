import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.HighestWeightData
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField Matrix
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.TotallyComplexHighestWeight
open AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.RationalRepDecomposition₂ AutomorphicCohomology.TensorUniformDenominator ArtinGalois.RCt
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}
theorem weightEntries_eq_tensor_kronecker (l : WeightWithModels E N) (x : AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) : Matrix.of (l.ent x) =
    tn fun i => l.ξ i (x i) ⊗ₖ l.ξ' i (GeneralLinearGroup.map (starRingEnd ℂ) (x i)) := rfl
def EmbeddingProductRepresentation (l : WeightWithModels E N) : ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix l.δ l.δ ℂ where
  toFun x := tn fun i => l.ξ i (x (AutomorphicRepresentationsGL.coE i)) ⊗ₖ l.ξ' i (x (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)))
  map_one' := by
    simp only [Pi.one_apply, map_one, one_kronecker_one]
    exact piKronecker_one₃
  map_mul' x y := by
    rw [piKronecker_mul₃]
    congr 1
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, mul_kronecker_mul]
theorem generalLinearGroup_map_conjugate (τ : E →+* ℂ) (γ : GLq E N) : GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map τ γ) =
    GeneralLinearGroup.map (ComplexEmbedding.conjugate τ) γ := Units.ext (by
  ext a b
  simp [ComplexEmbedding.conjugate_coe_eq])
theorem rat_embeddingProductRepresentation (l : WeightWithModels E N) (p q : l.δ) : Rat fun x => EmbeddingProductRepresentation l x p q :=
  Rat.prod _ fun i _ => (Rat.at (l.ξ i) (l.hw i).1 _ _ _).mul (Rat.at (l.ξ' i) (l.hw' i).1 _ _ _)
theorem first (l : WeightWithModels E N) : ∃ W : GLq E N →* Matrix l.δ l.δ ℂ, IsAlgebraicRepresentationGL W ∧
    ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := by
  obtain ⟨m, P, e⟩ := uni_den (F := fun p q x => EmbeddingProductRepresentation l x p q) (rat_embeddingProductRepresentation l)
  let φ : GLq E N →* ((E →+* ℂ) → GL (Fin N) ℂ) := MonoidHom.pi fun τ => GeneralLinearGroup.map τ
  refine ⟨(EmbeddingProductRepresentation l).comp φ, ⟨EmbeddingProductRepresentation l, m, P, fun x p q => e x p q, fun γ => rfl⟩, fun γ => ?_⟩
  rw [weightEntries_eq_tensor_kronecker]
  show tn _ = tn _
  congr 1
theorem second (l : WeightWithModels E N) : ∃ (l' : WeightWithModels E N) (P : Matrix l'.δ l.δ ℂ) (P' : Matrix l.δ l'.δ ℂ), l'.a = l.a ∧ P * P' = 1 ∧ P' * P = 1 ∧
      (∀ x, P * Matrix.of (l.ent x) = Matrix.of (l'.ent x) * P) ∧
      ∀ i, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), (l'.ξ i k)ᴴ * l'.ξ i k = 1 ∧ (l'.ξ' i k)ᴴ * l'.ξ' i k = 1 := by
  choose A A' a1 a2 a3 using fun i => UnitaryBaseChange.Wt.ex_P (ξ := l.ξ i) (l.hw i).1
  choose B B' b1 b2 b3 using fun i => UnitaryBaseChange.Wt.ex_P (ξ := l.ξ' i) (l.hw' i).1
  let l' : WeightWithModels E N := ⟨l.a, l.anti, l.d, l.d', fun i => UnitaryBaseChange.Wt.cjH (l.ξ i) (a2 i) (a1 i), fun i => UnitaryBaseChange.Wt.cjH (l.ξ' i) (b2 i) (b1 i),
    fun i => UnitaryBaseChange.Wt.isHW_cjH (a2 i) (a1 i) (l.hw i), fun i => UnitaryBaseChange.Wt.isHW_cjH (b2 i) (b1 i) (l.hw' i)⟩
  have c1 : ∀ i, (A i ⊗ₖ B i) * (A' i ⊗ₖ B' i) = 1 := fun i => by rw [← mul_kronecker_mul, a1, b1, one_kronecker_one]
  have c2 : ∀ i, (A' i ⊗ₖ B' i) * (A i ⊗ₖ B i) = 1 := fun i => by rw [← mul_kronecker_mul, a2, b2, one_kronecker_one]
  refine ⟨l', tn fun i => A i ⊗ₖ B i, tn fun i => A' i ⊗ₖ B' i, rfl, ?_, ?_, fun x => ?_, fun i k hk => ⟨a3 i k hk, b3 i k hk⟩⟩
  · refine (piKronecker_mul₃ _ _).trans ?_
    simp only [c1]
    exact piKronecker_one₃
  · refine (piKronecker_mul₃ _ _).trans ?_
    simp only [c2]
    exact piKronecker_one₃
  · rw [weightEntries_eq_tensor_kronecker, weightEntries_eq_tensor_kronecker]
    refine (piKronecker_mul₃ _ _).trans (Eq.trans ?_ (piKronecker_mul₃ _ _).symm)
    congr 1
    funext i
    show _ = (UnitaryBaseChange.Wt.cjH (l.ξ i) (a2 i) (a1 i) (x i) ⊗ₖ UnitaryBaseChange.Wt.cjH (l.ξ' i) (b2 i) (b1 i) _) * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, UnitaryBaseChange.Wt.cjH_apply₂, UnitaryBaseChange.Wt.cjH_apply₂, Matrix.mul_assoc, a2, Matrix.mul_one, Matrix.mul_assoc, b2, Matrix.mul_one]
end ArtinGaloisProofs.TotallyComplexHighestWeight
