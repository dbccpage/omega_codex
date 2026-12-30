import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.HadamardInequality
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.GeneralLinearGeometry
set_option autoImplicit false
open NumberField Matrix Module
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa finiteLatticeHeight atC)
open UnitaryCusps.UnitarySymmetricSpace₂ (archimedeanHeight archimedeanDetNormSq detF rationalToFiniteAdelic normalizedHeightGL PosDefHermitianCell)
open UnitaryCusps.UnitarySymmetricSpace₂.HadamardSmallHeight (hadamard_posSemidef_det_le_prod fin_le_prod)
noncomputable section
namespace ArtinGaloisProofs.t6_small

section fin
variable {E : Type} [Field E] [NumberField E]

theorem norm_det_le_prod_finitePlaceMaxNorm₂ {ι : Type} [Fintype ι] [DecidableEq ι] (u : Pl E) (M : Matrix ι ι (Fv E u)) :
    ‖M.det‖ ≤ ∏ j, ArithmeticGroupCohomology.finitePlaceMaxNorm u fun i => M i j := by
  rw [det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Finset.prod_nonneg fun j _ => ArithmeticGroupCohomology.LatticeHeightProductFormula.finitePlaceMaxNorm_nonneg _ _) fun σ _ => ?_
  have h1 : ‖(Equiv.Perm.sign σ) • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h1, norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ArithmeticGroupCohomology.LatticeHeightProductFormula.le_finitePlaceMaxNorm u (fun k => M k i) (σ i)

theorem finiteDetNorm_le_prod_finiteLatticeHeight {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (V : GL ι E)
    (hv : ∀ j, (fun i => V.val i j) ≠ 0) : detF (g⁻¹ * rationalToFiniteAdelic V) ≤ ∏ j, finiteLatticeHeight g fun i => V.val i j := by
  unfold detF
  simp only [ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_eq]
  refine fin_le_prod _ _ (fun u => NNReal.coe_nonneg _) (fun u => ?_) ?_ fun j => ArithmeticGroupCohomology.LatticeHeightProductFormula.fin_supp g (hv j)
  · rw [ArithmeticGroupCohomology.LatticeHeightProductFormula.absF_eq_norm, RingHom.map_det]
    refine (norm_det_le_prod_finitePlaceMaxNorm₂ u _).trans (le_of_eq (Finset.prod_congr rfl fun j _ => congrArg _ (funext fun i => ?_)))
    simp [ArithmeticGroupCohomology.LatticeHeightProductFormula.localTranslatedVector, RingHom.mapMatrix_apply, Matrix.mul_apply, mulVec, dotProduct, rationalToFiniteAdelic]
  · have := ArithmeticGroupCohomology.LatticeHeightProductFormula.finite_mulSupport_norm_ev_unit (Matrix.GeneralLinearGroup.det (g⁻¹ * rationalToFiniteAdelic V))
    simpa [ArithmeticGroupCohomology.LatticeHeightProductFormula.absF_eq_norm] using this
end fin

theorem smallG_of (h : ArtinGalois.RCt.HtAll) : ArtinGalois.RCt.SmallG := by
  intro E _ _ _ N Q g hN hspan
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨H1, H2, -, -, -, -, H7, H8, -⟩ := h E (Fin (n + 1))
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent E {v : Fin (n + 1) → E | normalizedHeightGL Q g v < 1}
  rw [hspan] at hbspan
  let B := Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
  let e : b ≃ Fin (n + 1) := B.indexEquiv (Pi.basisFun E (Fin (n + 1)))
  set v : Fin (n + 1) → Fin (n + 1) → E := fun j => (e.symm j : Fin (n + 1) → E) with hvdef
  have hvS : ∀ j, normalizedHeightGL Q g (v j) < 1 := fun j => hbS (e.symm j).2
  have hli : LinearIndependent E v := hbli.comp e.symm e.symm.injective
  have hv0 : ∀ j, v j ≠ 0 := fun j => hli.ne_zero j
  have hVu : IsUnit (Matrix.of fun i j => v j i) := Matrix.linearIndependent_cols_iff_isUnit.1 hli
  set V : GL (Fin (n + 1)) E := hVu.unit with hVdef
  have hA : ∀ j, 0 < archimedeanHeight Q.1 (v j) := fun j => H1 Q.1 (v j) Q.2.1 (hv0 j)
  have hF : ∀ j, 0 < finiteLatticeHeight g (v j) := fun j => H2 g (v j) (hv0 j)
  have hd : 0 < detF g := (H7 g g).1
  have arch : archimedeanDetNormSq V ≤ ∏ j, archimedeanHeight Q.1 (v j) := by
    unfold archimedeanHeight archimedeanDetNormSq
    rw [Finset.prod_comm]
    calc ∏ w, ‖(atC w V).val.det‖ ^ 2 = (∏ w, ‖(Q.1 w).det‖) * ∏ w, ‖(atC w V).val.det‖ ^ 2 := by
          rw [← norm_prod, Q.2.2, norm_one, one_mul]
      _ = ∏ w, ‖(Q.1 w).det‖ * ‖(atC w V).val.det‖ ^ 2 := by rw [Finset.prod_mul_distrib]
      _ ≤ _ := Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => hadamard_posSemidef_det_le_prod (Q.2.1 w).posSemidef _
  have fin : detF g⁻¹ * detF (rationalToFiniteAdelic V) ≤ ∏ j, finiteLatticeHeight g (v j) := by
    rw [← (H7 g⁻¹ (rationalToFiniteAdelic V)).2]
    exact finiteDetNorm_le_prod_finiteLatticeHeight g V (fun j => hv0 j)
  have d1 : detF (1 : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 1 := by
    have e1 := (H7 1 1).2
    rw [mul_one] at e1
    exact mul_left_cancel₀ (H7 1 1).1.ne' (e1.symm.trans (mul_one _).symm)
  have dinv : detF g * detF g⁻¹ = 1 := by rw [← (H7 g g⁻¹).2, mul_inv_cancel, d1]
  have h8 := H8 V
  have prod_eq : ∏ j, normalizedHeightGL Q g (v j) = (∏ j, archimedeanHeight Q.1 (v j)) * (∏ j, finiteLatticeHeight g (v j)) * detF g := by
    simp only [normalizedHeightGL, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Real.rpow_inv_natCast_pow hd.le (Nat.succ_ne_zero n)
  have ge : 1 ≤ ∏ j, normalizedHeightGL Q g (v j) := by
    rw [prod_eq]
    calc (1 : ℝ) = archimedeanDetNormSq V * (detF g⁻¹ * detF (rationalToFiniteAdelic V)) * detF g := by
          linear_combination (-(detF g * detF g⁻¹)) * h8 - dinv
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul arch fin
          (mul_nonneg (H7 g⁻¹ g).1.le (H7 (rationalToFiniteAdelic V) g).1.le) (Finset.prod_nonneg fun j _ => (hA j).le)) hd.le
  have h0 : ∀ j, 0 ≤ normalizedHeightGL Q g (v j) := fun j =>
    (mul_pos (mul_pos (hA j) (hF j)) (Real.rpow_pos_of_pos hd _)).le
  have lt : ∏ j, normalizedHeightGL Q g (v j) < 1 := by
    rw [Fin.prod_univ_succ]
    calc _ ≤ normalizedHeightGL Q g (v 0) :=
          mul_le_of_le_one_right (h0 0) (Finset.prod_le_one₀ (fun j _ => h0 _) fun j _ => (hvS _).le)
      _ < 1 := hvS 0
  linarith

end ArtinGaloisProofs.t6_small

namespace ArtinGalois.RCt

theorem smallOf_holds : SmallOf := ArtinGaloisProofs.t6_small.smallG_of

end ArtinGalois.RCt
