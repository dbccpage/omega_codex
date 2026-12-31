import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.UnipotentBound
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

open ArtinGaloisProofs.InertUnramifiedVector (det_deltaUnitriangular)
open ArtinGaloisProofs.WhittakerOfAverage (continuous_unipotentSection₃)
variable {n r j : ℕ}

theorem cont_bar {a b : ℕ} : Continuous fun M : Matrix (Fin a) (Fin b) Q.x.K => Q.entrywiseConjugate M :=
  continuous_id.matrix_map Q.cont

theorem cont_upperLeftEmbed (l : ℕ) : Continuous fun M : Matrix (Fin l) (Fin l) Q.x.K => Q.upperLeftEmbed l r M := by
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [QL.upperLeftEmbed, Matrix.of_apply]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
  · exact continuous_const

theorem continuous_upperLeft : Continuous fun M : Matrix (Fin r) (Fin r) Q.x.K => Q.ul n M := by
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [QL.ul, Matrix.of_apply]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
  · exact continuous_const

theorem continuous_stabiliserQuotientSection₂ : Continuous fun q : (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) ×
    ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))) =>
      Q.stabiliserQuotientSection n r j q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hf := Q.e.cont
  have h1 : Continuous fun q : (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) ×
    ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))) =>
      Q.uJ n r j q.1 q.2.1 q.2.2.1 (fun _ => 0) := by
    refine continuous_pi fun i => continuous_pi fun c => ?_
    simp only [QL.uJ, Matrix.of_apply]
    split_ifs <;> fun_prop
  have h2 : Continuous fun q : (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) ×
    ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))) => Q.nZ n r j q.2.2.2 := by
    refine continuous_pi fun i => continuous_pi fun c => ?_
    simp only [QL.nZ, Matrix.of_apply]
    split_ifs <;> fun_prop
  exact h1.matrix_mul h2

theorem continuous_superdiagonalCharacter {a : ℕ} : Continuous fun u : Matrix (Fin a) (Fin a) Q.x.K => Q.inertSuperdiagonalCharacter u := by
  have hψ := Q.Dx.cont
  have hs : Continuous fun u : Matrix (Fin a) (Fin a) Q.x.K =>
      ∑ i : Fin a, ∑ c : Fin a, if i.val + 1 = c.val then u i c else 0 :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun c _ => by
      split_ifs
      · exact (continuous_apply _).comp (continuous_apply _)
      · exact continuous_const
  exact Continuous.comp (g := fun z : Circle => (z : ℂ)) (by fun_prop) (hψ.comp hs)

theorem continuous_unipotentCharacter₃ {a : ℕ} : Continuous fun b : Tri a → Q.y.K => Q.inertBaseUnipotentCharacter b := by
  have hψ := Q.Dy.cont
  have hs : Continuous fun b : Tri a → Q.y.K =>
      ∑ p : Tri a, if p.1.1.val + 1 = p.1.2.val then b p else 0 :=
    continuous_finset_sum _ fun p _ => by
      split_ifs
      · exact continuous_apply _
      · exact continuous_const
  exact Continuous.comp (g := fun z : Circle => (z : ℂ)) (by fun_prop) (hψ.comp hs)

end ArtinGaloisProofs.InertOrbitalJointIntegrability
