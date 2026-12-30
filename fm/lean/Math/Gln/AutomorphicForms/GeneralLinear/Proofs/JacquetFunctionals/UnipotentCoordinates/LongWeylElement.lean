import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.LastColumnCell
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.MatrixFubini

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentColumnDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.LastRowIntegrationFormula (gm_val StrictUpperIndexPair₂ sgF indexSuccEquiv glue glue_s up_cc up_cl up_lc upper_left_embedding_last_last mp_glue bijective_strictUpperIndexPair_succ)

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

def nM (u : StrictUpperIndexPair₂ n → 𝕜) : Mx n 𝕜 := fun a b => if a = b then 1 else if h : a < b then u ⟨(a, b), h⟩ else 0

theorem det_unipotentMatrix (u : StrictUpperIndexPair₂ n → 𝕜) : (of (nM u)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by simp [nM]
  · intro a b hab
    have hab' : b < a := hab
    simp [nM, hab'.ne', not_lt.2 hab'.le]

theorem nN_val (u : StrictUpperIndexPair₂ n → 𝕜) : (nN u).val = of (nM u) :=
  gm_val ((Matrix.isUnit_iff_isUnit_det _).2 (by show IsUnit (of (nM u)).det; rw [det_unipotentMatrix]; exact isUnit_one))

theorem nN_det (u : StrictUpperIndexPair₂ n → 𝕜) : (nN u).val.det = 1 := by rw [nN_val, det_unipotentMatrix]

theorem M_cc (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) (i k : Fin m) : nM (glue u b) i.castSucc k.castSucc = nM u i k := by
  unfold nM
  by_cases h : i = k
  · simp [h]
  · rw [if_neg h, if_neg (by simpa using h)]
    by_cases h' : i < k
    · rw [dif_pos h', dif_pos (Fin.castSucc_lt_castSucc_iff.2 h')]
      exact glue_s u b (Sum.inl ⟨(i, k), h'⟩)
    · rw [dif_neg h', dif_neg (by simpa using h')]

theorem M_cl (u : StrictUpperIndexPair₂ m → 𝕜) (b : Fin m → 𝕜) (i : Fin m) : nM (glue u b) i.castSucc (Fin.last m) = b i := by
  unfold nM
  rw [if_neg (Fin.castSucc_lt_last i).ne, dif_pos (Fin.castSucc_lt_last i)]
  exact glue_s u b (Sum.inr i)

theorem M_lc (u : StrictUpperIndexPair₂ (m + 1) → 𝕜) (k : Fin m) : nM u (Fin.last m) k.castSucc = 0 := by
  unfold nM
  rw [if_neg (Fin.castSucc_lt_last k).ne', dif_neg (not_lt.2 (Fin.le_last _))]

theorem unipotentMatrix_apply_self (u : StrictUpperIndexPair₂ n → 𝕜) (a : Fin n) : nM u a a = 1 := by simp [nM]

theorem M_zero (a b : Fin n) : nM (0 : StrictUpperIndexPair₂ n → 𝕜) a b = if a = b then 1 else 0 := by
  unfold nM; split_ifs <;> rfl

theorem columnUnipotent_eq_upperUnipotent_glue_zero (x : Fin m → 𝕜) : uc x = nN (glue 0 x) := by
  unfold uc nN
  congr 1
  funext a b
  show _ = nM (glue 0 x) a b
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun k => ?_) b
  · simp [unipotentMatrix_apply_self]
  · rw [M_lc]; simp [(Fin.castSucc_lt_last k).ne, (Fin.castSucc_lt_last k).ne']
  · rw [M_cl]; simp [(Fin.castSucc_lt_last i).ne]
  · rw [M_cc, M_zero]; simp [(Fin.castSucc_lt_last k).ne]

theorem key (u : StrictUpperIndexPair₂ m → 𝕜) (x : Fin m → 𝕜) : nN (glue u ((nN u).val.mulVec x)) = up m.le_succ (nN u) * uc x := by
  apply Units.ext
  rw [Units.val_mul, columnUnipotent_eq_upperUnipotent_glue_zero]
  simp only [nN_val]
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [of_apply]
  refine Fin.lastCases ?_ (fun i => ?_) r <;> refine Fin.lastCases ?_ (fun k => ?_) c
  · simp [unipotentMatrix_apply_self, up_lc, upper_left_embedding_last_last]
  · simp [M_lc, up_lc]
  · simp [M_cl, unipotentMatrix_apply_self, up_cc, up_cl, Matrix.mulVec, dotProduct, nN_val]
  · simp [M_cc, M_lc, M_zero, up_cc, up_cl, nN_val]

theorem weyl (m : ℕ) : (sg (m + 1) : GL (Fin (m + 1)) 𝕜) * wl (m + 1) = up m.le_succ (wl m) := by
  apply Units.ext
  ext r c
  have e1 : ((sg (m + 1) : GL (Fin (m + 1)) 𝕜) * wl (m + 1)).val r c = if Fin.rev (finRotate (m + 1) r) = c then 1 else 0 := by
    simp [sg, pm, wl, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (r + 1)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [e1]
  refine Fin.lastCases ?_ (fun i => ?_) r <;> refine Fin.lastCases ?_ (fun k => ?_) c
  · rw [upper_left_embedding_last_last]; simp
  · rw [up_lc]; simp [(Fin.castSucc_lt_last k).ne']
  · rw [up_cl, if_neg]
    intro h
    have := congrArg Fin.val h
    simp [Fin.val_rev] at this
    have := i.2; omega
  · rw [up_cc]
    have : (wl m : GL (Fin m) 𝕜).val i k = if Fin.rev i = k then 1 else 0 := by simp [wl, Matrix.one_apply]
    rw [this]
    congr 1
    simp only [Fin.ext_iff, Fin.val_rev, eq_iff_iff]
    simp

theorem longWeyl_succ_mul_upperUnipotent_glue (u : StrictUpperIndexPair₂ m → 𝕜) (x : Fin m → 𝕜) :
    wl (m + 1) * nN (glue u ((nN u).val.mulVec x)) = dlo (wl m * nN u) * (sg (m + 1))⁻¹ * uc x := by
  rw [key, dlo, map_mul, ← weyl]
  group

end GeneralLinearForms.Proofs₂.UnipotentColumnDecomposition
