import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormPrimitive.FrameFormClosed
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)] (hC : ChartP)

instance lgG : SimpleTraceFormula.LG (xPT D j → GL (Fin D.N) ℂ) := {}

theorem prim (hP : PoincareSymmetricSpaceChartStarShaped) (hSm : SmoothP) (hLA : LinAlgP) (hCE : ChevalleyEilenbergMinorFormula) {n : ℕ} (ω : Alt D ℂ (n + 1))
    (hω : ω ∈ Om D j (triv D ℂ) ⊥ (n + 1)) (hcl : ∀ X ℓ x, diagonalChevalleyEilenbergValue D j (triv D ℂ) (n + 1) ω X ℓ x = 0) (f : FiniteAdelicGL₁₁ D) :
    ∃ b, LocallySymmetricDeRham.Form (chartSymmetricPair D j) ⊥ (ArithmeticGroupCohomology.Level.triv ℂ ⊤) b ∧ LocallySymmetricDeRham.dExt (chartSymmetricPair D j) b = cF D j hC (n + 1) ω f := by
  have H := LocallySymmetricDeRham.poincareLemmaSymmetricSpace_holds LocallySymmetricDeRham.calc_holds LocallySymmetricDeRham.star_holds (xPT D j → GL (Fin D.N) ℂ) _ _ _ Unit (chartSymmetricPair D j)
    LocallySymmetricDeRham.WedgeContractionCliffordRelations.lieGroup_punit (hP D.N (xPT D j)) inferInstance
  exact (H.1 (cF D j hC (n + 1) ω f) (n + 1) (form_cF D j hC hSm hLA ω hω f)
    (fun x P hP => by simp [cF, hP]) (dExt_cF_eq_zero D j hC hSm hLA hCE ω hω hcl f)).2 (Nat.succ_ne_zero n)
end ArtinGaloisProofs.ClosedFormPrimitive₂

namespace ArtinGaloisProofs.ClosedFormPrimitive₂
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)]

theorem lam_inv_apply {k : xPT D j → GL (Fin D.N) ℂ} (hk : k ∈ (chartSymmetricPair D j).K) (Q T : Finset (xIx D j)) :
    UnitaryBaseChange.Lam ((chartSymmetricPair D j).adp k⁻¹) Q T = UnitaryBaseChange.Lam ((chartSymmetricPair D j).adp k) T Q := by
  rw [UnitaryBaseChange.Sym.adp_inv_eq_transpose _ hk, UnitaryBaseChange.ExteriorMultiplicationMatrices.Lam_transpose']; rfl

theorem frm_K {n : ℕ} (b : LocallySymmetricDeRham.Frm (xPT D j → GL (Fin D.N) ℂ) Unit (xIx D j))
    (hb : LocallySymmetricDeRham.IsEquivariantForm₃ (chartSymmetricPair D j) ⊥ (ArithmeticGroupCohomology.Level.triv ℂ ⊤) b) {k : xPT D j → GL (Fin D.N) ℂ} (hk : k ∈ (chartSymmetricPair D j).K)
    (g : xPT D j → GL (Fin D.N) ℂ) (Q : Finset (xIx D j)) (hQ : Q.card = n) :
    b (g * k, ()) Q = ∑ P : {P : Finset (xIx D j) // P.card = n},
      ((UnitaryBaseChange.Lam ((chartSymmetricPair D j).adp k) P.1 Q : ℝ) : ℂ) * b (g, ()) P.1 := by
  have e := congrFun (hb.eqK k⁻¹ (inv_mem hk) (g * k, ())) Q
  simp only [mul_inv_cancel_right] at e
  rw [← e, Matrix.mulVec, dotProduct]
  rw [sum_card n _ (fun T hT => by
    have hne : T.card ≠ Q.card := fun h => hT (h.trans hQ)
    simp [LocallySymmetricDeRham.complexify₂, UnitaryBaseChange.Lam, hne])]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [LocallySymmetricDeRham.complexify₂, Matrix.map_apply]
  rw [lam_inv_apply D j hk]
end ArtinGaloisProofs.ClosedFormPrimitive₂
