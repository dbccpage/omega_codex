import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormPrimitive.Differential
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
section
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] (hC : ChartP) (hP : PoincareSymmetricSpaceChartStarShaped)
  (hSm : SmoothP) (hLA : LinAlgP) (hCE : ChevalleyEilenbergMinorFormula) {n : ℕ} (ω : Alt D ℂ (n + 1)) (hω : ω ∈ Om D j (triv D ℂ) ⊥ (n + 1))
  (hcl : ∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D ℂ) (n + 1) ω X ℓ x = 0)

theorem chevalleyEilenbergValue_primitive_eq (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ ℂ) (x : RamanujanSelberg.G D.K D.N) :
    diagonalChevalleyEilenbergValue D j (triv D ℂ) n (βF D j hC hP hSm hLA hCE ω hω hcl) X ℓ x = ℓ (ω X x) := by
  rw [hCE hC D j ⊥ n _ (βF_mem D j hC hP hSm hLA hCE ω hω hcl) X ℓ x]
  simp_rw [key_ceR D j hC hP hSm hLA hCE ω hω hcl ℓ x]
  rw [(hLA D j (n + 1)).1 ω hω.1 X, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, dual_eq ℓ (xDet D j P.1 P.2 X * _)]
  unfold eQ
  ring
end
end ArtinGaloisProofs.ClosedFormPrimitive₂

theorem ArtinGalois.HarmonicFormComparison.exBotOf2_holds : ArtinGalois.HarmonicFormComparison.ExBotOf2 := by
  unfold ArtinGalois.HarmonicFormComparison.ExBotOf2 ArtinGalois.HarmonicFormComparison.ExBotOf ArtinGalois.HarmonicFormComparison.ExBot ArtinGalois.HarmonicFormComparison.ExT
  intro hC hSm hLA hCE hP B D j n ω hω hcl
  letI : LinearOrder (ArtinGalois.HarmonicFormComparison.xPT D j) :=
    LinearOrder.lift' (Fintype.equivFin (ArtinGalois.HarmonicFormComparison.xPT D j)) (Fintype.equivFin _).injective
  exact ⟨_, ArtinGaloisProofs.ClosedFormPrimitive₂.βF_mem D j hC hP hSm hLA hCE ω hω hcl,
    fun X ℓ x => ArtinGaloisProofs.ClosedFormPrimitive₂.chevalleyEilenbergValue_primitive_eq D j hC hP hSm hLA hCE ω hω hcl X ℓ x⟩
