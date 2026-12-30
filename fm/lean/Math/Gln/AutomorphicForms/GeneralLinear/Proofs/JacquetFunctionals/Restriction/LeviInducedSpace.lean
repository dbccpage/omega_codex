import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.LeviHolomorphic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetRestrictionProperties
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

variable {m : ℕ}

theorem Cw_add_eq_add (x y : Fin m → 𝕜) : CellParametrisation.LastColumnMatrix₂ (x + y) = CellParametrisation.LastColumnMatrix₂ x + CellParametrisation.LastColumnMatrix₂ y := by
  ext a b
  simp only [CellParametrisation.LastColumnMatrix₂, of_apply, Matrix.add_apply]
  split_ifs
  · induction a using Fin.lastCases <;> simp
  · simp

theorem unipotentColumn_mul_unipotentColumn (x y : Fin m → 𝕜) : uc x * uc y = uc (x + y) := by
  apply Units.ext
  rw [Units.val_mul, CellParametrisation.columnUnipotent_val_eq_one_add_lastColumnMatrix, CellParametrisation.columnUnipotent_val_eq_one_add_lastColumnMatrix, CellParametrisation.columnUnipotent_val_eq_one_add_lastColumnMatrix, Cw_add_eq_add, add_mul, mul_add, mul_add, CellParametrisation.Cw_mul_Cw_eq_zero]
  simp only [one_mul, mul_one, add_zero]
  abel

theorem unipotentColumn_zero₂ : uc (0 : Fin m → 𝕜) = 1 := by
  have := unipotentColumn_mul_unipotentColumn (0 : Fin m → 𝕜) 0
  rw [add_zero] at this
  exact mul_eq_left.mp this

theorem norm_Cw_apply_le_norm (x : Fin m → 𝕜) (a b : Fin (m + 1)) : ‖CellParametrisation.LastColumnMatrix₂ x a b‖ ≤ ‖x‖ := by
  simp only [CellParametrisation.LastColumnMatrix₂, of_apply]
  split_ifs
  · induction a using Fin.lastCases with
    | last => simp
    | cast a => simpa using norm_le_pi_norm x a
  · simp

theorem norm_unipotentColumn_sub_one_le (x : Fin m → 𝕜) (a b : Fin (m + 1)) : ‖((uc x).val - 1) a b‖ ≤ ‖x‖ := by
  rw [CellParametrisation.columnUnipotent_val_eq_one_add_lastColumnMatrix, add_sub_cancel_left]; exact norm_Cw_apply_le_norm x a b

theorem Bn_one_add_norm_uc (x : Fin m → 𝕜) : HasEntriesBoundedBy (1 + ‖x‖) (uc x) := by
  have h : ∀ (x : Fin m → 𝕜) a b, ‖(uc x).val a b‖ ≤ 1 + ‖x‖ := by
    intro x a b
    rw [CellParametrisation.columnUnipotent_val_eq_one_add_lastColumnMatrix, Matrix.add_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_Cw_apply_le_norm x a b))
    rw [Matrix.one_apply]; split_ifs <;> simp
  intro a b
  refine ⟨h x a b, ?_⟩
  have e : (uc x)⁻¹ = uc (-x) := by
    rw [inv_eq_iff_mul_eq_one, unipotentColumn_mul_unipotentColumn, add_neg_cancel, unipotentColumn_zero₂]
  have : (uc x).inv = (uc (-x)).val := by rw [← e]; rfl
  rw [this]
  simpa using h (-x) a b

theorem dlo_uni {y : GL (Fin m) 𝕜} (hy : Uni y) : Uni (dlo y) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    have : b = 0 := le_antisymm hab (Fin.zero_le _)
    subst this; simp [JacquetFunctionalTransitivity.dlo_00]
  | succ a => induction b using Fin.cases with
    | zero => simp [JacquetFunctionalTransitivity.dlo_s0, Fin.succ_ne_zero]
    | succ b => rw [JacquetFunctionalTransitivity.lowerBlock_apply_succ_succ, hy a b (Fin.succ_le_succ_iff.1 hab)]; simp [Fin.succ_inj]

theorem lowerBlock_diagonal (t : Fin m → 𝕜ˣ) : dlo (dg t) = dg (Fin.cons 1 t : Fin (m + 1) → 𝕜ˣ) := by
  have dv : ∀ {k : ℕ} (t : Fin k → 𝕜ˣ) a b, (dg t).val a b = if a = b then (t a).val else 0 := fun t a b => by
    show (diagonal fun i => (t i).val) a b = _
    rw [Matrix.diagonal_apply]
  ext a b
  rw [dv]
  induction a using Fin.cases with
  | zero => induction b using Fin.cases with
    | zero => simp [JacquetFunctionalTransitivity.dlo_00]
    | succ b => simp [UnipotentRowDecomposition.dlo_0s, (Fin.succ_ne_zero b).symm]
  | succ a => induction b using Fin.cases with
    | zero => simp [JacquetFunctionalTransitivity.dlo_s0, Fin.succ_ne_zero]
    | succ b => rw [JacquetFunctionalTransitivity.lowerBlock_apply_succ_succ, dv]; simp [Fin.succ_inj]

theorem leviRestriction_mem_inducedSpace (k1 : St_k1) {x₁ : CharacterEntry} {X : List CharacterEntry} {G : GL (Fin (m + 1)) 𝕜 → ℂ} (hG : G ∈ NormalisedPrincipalSeries (x₁ :: X)) : r0 G ∈ NormalisedPrincipalSeries X := by
  refine ⟨Sm_r0_of_Sm k1 hG.1, fun y t h hy => ?_⟩
  have e : (sg (m + 1))⁻¹ * up (Nat.le_succ m) (y * dg t * h) = dlo y * dg (Fin.cons 1 t : Fin (m + 1) → 𝕜ˣ) * ((sg (m + 1))⁻¹ * up (Nat.le_succ m) h) := by
    rw [← lowerBlock_diagonal]; simp only [dlo, map_mul]; group
  obtain ⟨-, -, hm, -, m1, ha⟩ := JacquetCharacterSmoothness.main 𝕜 0 (1 / 2)
  have d : mp (y * dg t * h).val.det (1 / 2) = (∏ i, mp (t i).val (1 / 2)) * mp h.val.det (1 / 2) := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, CellParametrisation.det_uni y hy, one_mul, CellParametrisation.det_diagonalUnits,
      hm _ _ (Finset.prod_ne_zero_iff.2 fun i _ => (t i).ne_zero) (CellBlockCoordinates.det_val_ne_zero₂ h), CellParametrisation.mp_prod _ m1 hm]
  simp only [r0]
  rw [e, hG.2 _ _ _ (dlo_uni hy), d, Fin.prod_univ_succ]
  obtain ⟨-, -, -, c1, m1', -⟩ := JacquetCharacterSmoothness.main 𝕜 x₁ ((((m + 1 : ℕ) : ℂ) - 1) / 2 - ((0 : Fin (m + 1)) : ℕ))
  have z : ch ((x₁ :: X).getD ((0 : Fin (m + 1)) : ℕ) 0) ((Fin.cons 1 t : Fin (m + 1) → 𝕜ˣ) 0) * mp ((Fin.cons 1 t : Fin (m + 1) → 𝕜ˣ) 0).val ((((m + 1 : ℕ) : ℂ) - 1) / 2 - ((0 : Fin (m + 1)) : ℕ)) = 1 := by
    simp only [Fin.cons_zero, Units.val_one, Fin.val_zero, List.getD_cons_zero]
    simp only [Fin.val_zero] at m1'
    rw [c1, m1', one_mul]
  rw [z, one_mul]
  have s : ∀ i : Fin m, ch ((x₁ :: X).getD (i.succ : Fin (m + 1)).val 0) ((Fin.cons 1 t : Fin (m + 1) → 𝕜ˣ) i.succ) * mp ((Fin.cons 1 t : Fin (m + 1) → 𝕜ˣ) i.succ).val ((((m + 1 : ℕ) : ℂ) - 1) / 2 - (i.succ : Fin (m + 1)).val) * mp (t i).val (1 / 2) =
      ch (X.getD i.val 0) (t i) * mp (t i).val (((m : ℂ) - 1) / 2 - i.val) := by
    intro i
    simp only [Fin.cons_succ, Fin.val_succ, List.getD_cons_succ]
    rw [mul_assoc, mul_comm (mp _ _) (mp _ (1 / 2)), ← ha]
    congr 2
    push_cast; ring
  have P := Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) => s i)
  rw [Finset.prod_mul_distrib] at P
  rw [← P]
  ring

end GeneralLinearForms.Proofs₂.JacquetRestrictionProperties
