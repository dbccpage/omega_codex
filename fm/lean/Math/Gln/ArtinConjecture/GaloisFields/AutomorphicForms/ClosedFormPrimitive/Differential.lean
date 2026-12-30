import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormPrimitive.Primitive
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

theorem dual_eq (ℓ : Module.Dual ℂ ℂ) (z : ℂ) : ℓ z = ℓ 1 * z := by
  rw [mul_comm, ← smul_eq_mul, ← LinearMap.map_smul, smul_eq_mul, mul_one]

theorem βF_eQ (R : Finset (xIx D j)) (hR : R.card = n) (y : RamanujanSelberg.G D.K D.N) :
    βF D j hC hP hSm hLA hCE ω hω hcl (eQ D j R hR) y =
      chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl (adelicFinitePart D y) (inf D j y, ()) R := by
  rw [βF_apply]
  exact sum_det_eQ D j hLA R hR (fun P => chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl (adelicFinitePart D y) (inf D j y, ()) P.1)

theorem key_ceR (ℓ : Module.Dual ℂ ℂ) (x : RamanujanSelberg.G D.K D.N) (Q : Finset (xIx D j)) (hQ : Q.card = n + 1) :
    ∑ m : Fin (n + 1), (-1 : ℂ) ^ (m : ℕ) *
      rightDerivative₃ D j (fun y => ℓ (βF D j hC hP hSm hLA hCE ω hω hcl
        (fun i => xE D j (Q.orderEmbOfFin hQ (m.succAbove i))) y)) (chartBasisCoord D j (Q.orderEmbOfFin hQ m)) x =
      ℓ 1 * ω (eQ D j Q hQ) x := by
  set f := adelicFinitePart D x
  set g := inf D j x
  have hb := smooth_bF D j hC hP hSm hLA hCE ω hω hcl f
  have e1 : ∀ m : Fin (n + 1), rightDerivative₃ D j (fun y => ℓ (βF D j hC hP hSm hLA hCE ω hω hcl
        (fun i => xE D j (Q.orderEmbOfFin hQ (m.succAbove i))) y)) (chartBasisCoord D j (Q.orderEmbOfFin hQ m)) x =
      ℓ 1 * LocallySymmetricDeRham.dRight (chartSymmetricPair D j) ((chartSymmetricPair D j).Y (Q.orderEmbOfFin hQ m)) (chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl f) (g, ())
        (Q.erase (Q.orderEmbOfFin hQ m)) := by
    intro m
    have h' : (Q.erase (Q.orderEmbOfFin hQ m)).card = n := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), hQ]; rfl
    rw [eQ_erase D j Q hQ m h', dRight_apply D j hSm _ hb (g, ())]
    unfold rightDerivative₃
    have e2 : (fun Y : RealLieAlgebraCoordinates D j => ℓ (βF D j hC hP hSm hLA hCE ω hω hcl (eQ D j (Q.erase (Q.orderEmbOfFin hQ m)) h')
        (x * ex D j Y))) = fun Y => ℓ 1 * chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl f (g * xExp D j Y, ())
          (Q.erase (Q.orderEmbOfFin hQ m)) := by
      funext Y
      rw [βF_eQ, dual_eq, map_mul, map_mul, ex_fin D j hC, inf_ex D j hC, mul_one]
    rw [e2, fderiv_const_mul]
    · rfl
    · exact (((hSm D j _).1.1 (hb _)) g).differentiable (by simp) _
  simp_rw [e1]
  have e3 := (hLA D j (n + 1)).2.2.2.2.2
    (fun i => LocallySymmetricDeRham.dRight (chartSymmetricPair D j) ((chartSymmetricPair D j).Y i) (chosenFramePrimitive D j hC hP hSm hLA hCE ω hω hcl f) (g, ())) Q hQ
  have e4 := congrFun (congrFun (dExt_bF_eq_cF D j hC hP hSm hLA hCE ω hω hcl f) (g, ())) Q
  simp only [LocallySymmetricDeRham.dExt] at e4
  rw [e4] at e3
  simp only [cF, dif_pos hQ] at e3
  rw [show pt D j hC f g = x from (decomp D j hC x).symm] at e3
  rw [e3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring
end
end ArtinGaloisProofs.ClosedFormPrimitive₂
