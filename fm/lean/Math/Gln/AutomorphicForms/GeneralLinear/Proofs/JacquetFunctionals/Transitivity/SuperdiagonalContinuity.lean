import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCell
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem permMatrix_mul_apply₈ (π : Equiv.Perm (Fin n)) (g : GL (Fin n) 𝕜) (a b : Fin n) : (pm π * g).val a b = g.val (π a) b := by
  rw [Units.val_mul]; simp [pm, Matrix.mul_apply, Matrix.one_apply]

theorem dlo_val (h : GL (Fin m) 𝕜) (a b : Fin (m + 1)) :
    (dlo h).val (finRotate (m + 1) a) (finRotate (m + 1) b) = (up (Nat.le_succ m) h).val a b := by
  have e : up (Nat.le_succ m) h = sg (m + 1) * dlo h * (sg (m + 1))⁻¹ := by unfold dlo; group
  rw [e]; unfold sg; rw [CellParametrisation.mul_permMatrix_inv_apply₃, permMatrix_mul_apply₈]

theorem lowerBlock_apply_succ_succ (h : GL (Fin m) 𝕜) (i j : Fin m) : (dlo h).val i.succ j.succ = h.val i j := by
  have := dlo_val h i.castSucc j.castSucc
  rwa [finRotate_apply, finRotate_apply, Fin.coeSucc_eq_succ, Fin.coeSucc_eq_succ, LastRowIntegrationFormula.up_cc] at this
theorem dlo_s0 (h : GL (Fin m) 𝕜) (i : Fin m) : (dlo h).val i.succ 0 = 0 := by
  have := dlo_val h i.castSucc (Fin.last m)
  rwa [finRotate_apply, finRotate_apply, Fin.coeSucc_eq_succ, Fin.last_add_one, LastRowIntegrationFormula.up_cl] at this
theorem dlo_00 (h : GL (Fin m) 𝕜) : (dlo h).val 0 0 = 1 := by
  have := dlo_val h (Fin.last m) (Fin.last m)
  rwa [finRotate_apply, Fin.last_add_one, LastRowIntegrationFormula.upper_left_embedding_last_last] at this

theorem cxp_dlo_mul_sg_inv_mul_uc (h : GL (Fin m) 𝕜) (x : Fin m → 𝕜) : cxp (dlo h * (sg (m + 1))⁻¹ * uc x) = x := by
  obtain ⟨c1, c2, _⟩ := CellParametrisation.coords (1 : 𝕜ˣ) h x (dlo h) (lowerBlock_apply_succ_succ h) (dlo_s0 h) (dlo_00 h)
  rw [CellBlockCoordinates.cellUnipotentCoordinate_eq _ (by rw [c1]; exact CellBlockCoordinates.det_val_ne_zero₂ h), c2]

theorem rsp_eq_zero_of_notMem (S : Set (Fin m → 𝕜)) (F : GL (Fin (m + 1)) 𝕜 → ℂ) (hF : IsSupportedInCellOver S F) (x : Fin m → 𝕜) (hx : x ∉ S) : lastColumnRestriction F x = 0 := by
  funext h
  unfold lastColumnRestriction
  by_contra hne
  have : F (dlo h * (sg (m + 1))⁻¹ * uc x) ≠ 0 := fun e => hne (by rw [e]; simp)
  exact hx (cxp_dlo_mul_sg_inv_mul_uc h x ▸ (hF _ this).2)

theorem md_det_wl_mul_uni_eq_one (y : GL (Fin n) 𝕜) (hy : Uni y) : md (wl n * y).val.det = 1 := by
  rw [Units.val_mul, Matrix.det_mul, CellParametrisation.det_uni y hy, mul_one]
  have : (wl n : GL (Fin n) 𝕜).val = (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix Fin.revPerm id := rfl
  rw [this, Matrix.det_permute, Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;> simp [h, md]

theorem rsp_apply_wl_mul_nN (F : GL (Fin (m + 1)) 𝕜 → ℂ) (x : Fin m → 𝕜) (y) :
    lastColumnRestriction F x (wl m * nN y) = F (dlo (wl m * nN y) * (sg (m + 1))⁻¹ * uc x) := by
  unfold lastColumnRestriction mp; rw [md_det_wl_mul_uni_eq_one _ (UnipotentGroupHaarMeasure.nN_uni y)]; simp

theorem sub_mem_inducedSpace (L : List CharacterEntry) (f g : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries L) (hg : g ∈ NormalisedPrincipalSeries L) : f - g ∈ NormalisedPrincipalSeries L := by
  refine ⟨fun x => ?_, fun y t x hy => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := hf.1 x
    obtain ⟨Ψ, h3, h4⟩ := hg.1 x
    exact ⟨Φ - Ψ, h1.sub h3, fun h => by rw [Pi.sub_apply, h2, h4]; rfl⟩
  · simp only [Pi.sub_apply]; rw [hf.2 y t x hy, hg.2 y t x hy, mul_sub]

theorem sup_cont : Continuous (fun g : GL (Fin n) 𝕜 => sup 0 g) := by
  unfold sup
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  split_ifs
  · exact ((continuous_apply b).comp (continuous_apply a)).comp (Units.continuous_val (M := Matrix (Fin n) (Fin n) 𝕜))
  · exact continuous_const

end GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity
