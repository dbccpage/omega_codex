import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionIntegrability.CoordinateBounds
import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaIntegrand.Support
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.CoreIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

theorem Bd_unif {P E ι : Type} [SeminormedAddCommGroup E] [Fintype ι] {S : Set P} (φ : ι → P → E)
    (h : ∀ i, Bd S (φ i)) : ∃ B : ℝ, ∀ q ∈ S, ∀ i, ‖φ i q‖ ≤ B := by
  choose B hB using h
  refine ⟨∑ i, max (B i) 0, fun q hq i => (hB i q hq).trans ((le_max_left _ 0).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => max (B i) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ i)

theorem uP_eq (p : Q.SectionCoordinates n r j) (z : Fin r → Q.x.K) :
    Q.uP n r j p * Q.nCol n r j z = U0 Q n r j p.1 p.2.1 p.2.2.1 * NN Q n r j p.2.2.2 z := by
  simp only [QL.uP, QL.stabiliserQuotientSection, U0, NN, Matrix.mul_assoc]

theorem cont_uP : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => Q.uP n r j q.1 := by
  have h1 : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => Q.uJ n r j q.1.1 q.1.2.1 q.1.2.2.1 (fun _ => 0) := by
    refine continuous_matrix fun i c => ?_
    simp only [QL.uJ, Matrix.of_apply]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp (by fun_prop)
    · exact continuous_const.mul (Q.e.cont.comp ((continuous_apply _).comp (by fun_prop)))
    · exact continuous_const.mul (Q.e.cont.comp ((continuous_apply _).comp (by fun_prop)))
    · exact continuous_const
    · exact continuous_const
  have h2 : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => Q.nZ n r j q.1.2.2.2 := by
    refine continuous_matrix fun i c => ?_
    simp only [QL.nZ, Matrix.of_apply]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp (by fun_prop)
    · exact continuous_const
  simp only [QL.uP, QL.stabiliserQuotientSection]
  exact h1.mul h2

theorem cont_nCol : Continuous fun q : Q.SectionCoordinates n r j × (Fin r → Q.x.K) => Q.nCol n r j q.2 := by
  refine continuous_matrix fun i c => ?_
  simp only [QL.nCol, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_const
end ArtinGaloisProofs.CoreIntegrability
