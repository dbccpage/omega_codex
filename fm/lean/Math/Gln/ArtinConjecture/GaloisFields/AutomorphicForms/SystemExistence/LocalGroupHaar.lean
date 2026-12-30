import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.DeterminantBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

instance grpBorel (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

def grpSet (n : ℕ) (sp : Prop) : Set (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :=
  {A | A * star A = 1 ∧ (if sp then A.det = 1 else Aᵀ * DegenerateAlternatingMatrix n * A = DegenerateAlternatingMatrix n ∧ A *ᵥ Pi.single 0 1 = Pi.single 0 1)}

theorem grpSet_compact (n : ℕ) (sp : Prop) : IsCompact (grpSet n sp) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin (2 * n + 1) => Set.univ.pi fun _ : Fin (2 * n + 1) =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset ?_ ?_
  · have e1 : grpSet n sp = {A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ | A * star A = 1} ∩
        {A | if sp then A.det = 1 else Aᵀ * DegenerateAlternatingMatrix n * A = DegenerateAlternatingMatrix n ∧ A *ᵥ Pi.single 0 1 = Pi.single 0 1} := rfl
    rw [e1]
    refine IsClosed.inter (isClosed_eq (continuous_id.matrix_mul continuous_id.star) continuous_const) ?_
    by_cases hsp : sp
    · have e2 : {A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ | if sp then A.det = 1 else
          Aᵀ * DegenerateAlternatingMatrix n * A = DegenerateAlternatingMatrix n ∧ A *ᵥ Pi.single 0 1 = Pi.single 0 1} = {A | A.det = 1} := by
        ext A; simp [hsp]
      rw [e2]
      exact isClosed_eq continuous_id.matrix_det continuous_const
    · have e2 : {A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ | if sp then A.det = 1 else
          Aᵀ * DegenerateAlternatingMatrix n * A = DegenerateAlternatingMatrix n ∧ A *ᵥ Pi.single 0 1 = Pi.single 0 1} =
          {A | Aᵀ * DegenerateAlternatingMatrix n * A = DegenerateAlternatingMatrix n} ∩ {A | A *ᵥ Pi.single 0 1 = Pi.single 0 1} := by
        ext A; simp [hsp]
      rw [e2]
      exact IsClosed.inter
        (isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)
          continuous_const)
        (isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const)
  · intro A hA
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    exact ArtinGaloisProofs.ka3.entry_le_one A (Matrix.mem_unitaryGroup_iff.mpr hA.1) i j

theorem grp_range (n : ℕ) (sp : Prop) :
    Set.range (fun g : grp n sp => (g.val.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) = grpSet n sp := by
  ext A
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨Matrix.mem_unitaryGroup_iff.mp g.val.2, g.2⟩
  · intro hA
    exact ⟨⟨⟨A, Matrix.mem_unitaryGroup_iff.mpr hA.1⟩, hA.2⟩, rfl⟩

instance grpCompact (n : ℕ) (sp : Prop) : CompactSpace (grp n sp) := by
  have hemb : IsEmbedding (fun g : grp n sp => (g.val.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine ⟨?_⟩
  rw [hemb.isCompact_iff, Set.image_univ, grp_range]
  exact grpSet_compact n sp

theorem haarGrpP : HaarGrpP := by
  intro n sp
  refine ⟨Measure.haarMeasure ⊤, ⟨?_⟩, inferInstance⟩
  have := Measure.haarMeasure_self (G := grp n sp) (K₀ := ⊤)
  simpa using this

end ArtinGaloisProofs.TestSystemExistence
