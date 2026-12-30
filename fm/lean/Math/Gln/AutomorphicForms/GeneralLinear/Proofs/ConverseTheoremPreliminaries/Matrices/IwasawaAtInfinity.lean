import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.BlockEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem main : St_base → ArchimedeanIwasawaBounds := by
  intro hb k _ _ m
  refine ⟨((m : ℝ) + 1) ^ 3, fun y => ?_⟩
  have B := hb.bas k
  have MA := hb.mat (EE k) (m + 1)
  obtain ⟨a, o, ho, hl, -⟩ := (hb.om k (m + 1)).piv (jE y)
  set o' : GL (Fin (m + 1)) (EE k) := glInfiniteComponent o with ho'
  set z : (EE k)ˣ := Units.map (pinf : Ad k →+* EE k).toMonoidHom a with hz
  have eo : ∀ i j, ‖o'.val i j‖ ≤ 1 ∧ ‖o'.inv i j‖ ≤ 1 := fun i j => ⟨(ho i j).1.1, (ho i j).2.1⟩
  have key : ∀ i j, pinf ((jE y : G k (m + 1)).val i j) = y.val i j := fun i j => by
    rw [← GeneralLinearForms.Proofs₂.AdelicGroupComponents.infiniteComponent_val_apply, (GeneralLinearForms.Proofs₂.AdelicGroupComponents.components_infiniteEmbeddingGL B y).1]
  have hrow : ∀ j, y.val (Fin.last m) j = z.val * o'.val (Fin.last m) j := by
    intro j
    have e := congrFun hl j
    rw [lastRow_eq_val_last₂, lastRow_eq_val_last₂, Pi.smul_apply, smul_eq_mul] at e
    rw [← key, e, map_mul]
    try rfl
  have hzv : z.val = ∑ j, y.val (Fin.last m) j * o'.inv j (Fin.last m) := by
    have e := congrFun (congrFun o'.val_inv (Fin.last m)) (Fin.last m)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    simp_rw [hrow, mul_assoc, ← Finset.mul_sum, e, mul_one]
  have hzi : (z⁻¹ : (EE k)ˣ).val = ∑ j, o'.val (Fin.last m) j * y.inv j (Fin.last m) := by
    apply Units.inv_eq_of_mul_eq_one_right
    have e := congrFun (congrFun y.val_inv (Fin.last m)) (Fin.last m)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    rw [Finset.mul_sum, ← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrow, mul_assoc]
  have bz : ‖z.val‖ ≤ (m + 1) * ‖y.val‖ := by
    rw [hzv]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.univ, ‖y.val (Fin.last m) j * o'.inv j (Fin.last m)‖ ≤ ‖y.val‖ := by
      intro j _
      have h1 := GeneralLinearForms.Proofs₂.AdelicGroupComponents.entry_le y.val (Fin.last m) j
      have h2 := (eo j (Fin.last m)).2
      calc _ ≤ ‖y.val (Fin.last m) j‖ * ‖o'.inv j (Fin.last m)‖ := norm_mul_le _ _
        _ ≤ ‖y.val‖ * 1 := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        _ = _ := mul_one _
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have bzi : ‖(z⁻¹ : (EE k)ˣ).val‖ ≤ (m + 1) * ‖y.inv‖ := by
    rw [hzi]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.univ, ‖o'.val (Fin.last m) j * y.inv j (Fin.last m)‖ ≤ ‖y.inv‖ := by
      intro j _
      have h1 := GeneralLinearForms.Proofs₂.AdelicGroupComponents.entry_le y.inv j (Fin.last m)
      have h2 := (eo (Fin.last m) j).1
      calc _ ≤ ‖o'.val (Fin.last m) j‖ * ‖y.inv j (Fin.last m)‖ := norm_mul_le _ _
        _ ≤ 1 * ‖y.inv‖ := mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have hD : (blockScalarDiagonal (m + 1) z : GL (Fin (m + 1)) (EE k)).val = diagonal fun _ => z.val := by
    apply Matrix.ext; intro i j
    show (diagonal fun a : Fin (m + 1) => if a.val < m + 1 then z.val else 1) i j = _
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply, if_pos i.isLt]
  have hDi : ((blockScalarDiagonal (m + 1) z)⁻¹ : GL (Fin (m + 1)) (EE k)).val = diagonal fun _ => (z⁻¹ : (EE k)ˣ).val := by
    apply Matrix.ext; intro i j
    show (diagonal fun a : Fin (m + 1) => if a.val < m + 1 then (z⁻¹ : (EE k)ˣ).val else 1) i j = _
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply, if_pos i.isLt]
  set g' : GL (Fin (m + 1)) (EE k) := (blockScalarDiagonal (m + 1) z)⁻¹ * y * o'⁻¹ with hg'
  have hgl : lastRow₄ g' = lastRow₄ (1 : GL (Fin (m + 1)) (EE k)) := by
    rw [lastRow_eq_val_last₂, lastRow_eq_val_last₂]; funext j
    rw [hg', Units.val_mul, Units.val_mul, hDi, Matrix.mul_apply, Units.val_one]
    have e := congrFun (congrFun o'.val_inv (Fin.last m)) j
    rw [Matrix.mul_apply] at e
    rw [← e]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.diagonal_mul, hrow, ← mul_assoc, Units.inv_mul, one_mul]
    try rfl
  have hq : IsUnipotentFromRow m g' := ((MA.z0 g').2.2.2.2.2.1 m.succ_pos).2 hgl
  obtain ⟨u, hh, hu, hg⟩ := (MA.qz m m.le_succ g').1 hq
  refine ⟨z, u, o', hh, ?_, hu, ?_, ?_, ?_⟩
  · rw [mul_assoc (blockScalarDiagonal (m + 1) z) u, ← hg, hg']; group
  · simp only [BoundedEntriesSet₂, Set.mem_ofPred_eq]
    intro i j
    have f := GeneralLinearForms.Proofs₂.AdelicGroupComponents.components_infiniteEmbeddingGL B o'
    refine ⟨⟨?_, fun v => ?_⟩, ⟨?_, fun v => ?_⟩⟩
    · rw [← GeneralLinearForms.Proofs₂.AdelicGroupComponents.infiniteComponent_val_apply, f.1]; exact (eo i j).1
    · rw [← GeneralLinearForms.Proofs₂.AdelicGroupComponents.localComponent_val_apply₂, f.2 v]; exact GeneralLinearForms.Proofs₂.AdelicGroupComponents.one_le i j
    · rw [← GeneralLinearForms.Proofs₂.AdelicGroupComponents.ginf_inv_apply_eq_pinf, f.1]; exact (eo i j).2
    · rw [← GeneralLinearForms.Proofs₂.AdelicGroupComponents.localComponent_inv_apply, f.2 v]; exact GeneralLinearForms.Proofs₂.AdelicGroupComponents.one_le i j
  · have hn : 0 ≤ ‖y.val‖ + ‖y.inv‖ := by positivity
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (1 : ℝ) ≤ m + 1 := by linarith
    have c1 : ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ 3 := by
      calc ((m : ℝ) + 1) = (m + 1) * 1 := (mul_one _).symm
        _ ≤ (m + 1) * (m + 1) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1) (by linarith)
        _ = _ := by ring
    calc ‖z.val‖ + ‖z.inv‖ ≤ (m + 1) * ‖y.val‖ + (m + 1) * ‖y.inv‖ := add_le_add bz bzi
      _ = (m + 1) * nm y := by unfold nm; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c1 hn
  · have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have n2 : ‖o'.inv‖ ≤ (m + 1) * 1 := by
      simpa using norm_le_ent o'.inv zero_le_one fun i j => (eo i j).2
    have n2' : ‖o'.val‖ ≤ (m + 1) * 1 := by
      simpa using norm_le_ent o'.val zero_le_one fun i j => (eo i j).1
    have hG1 : ‖g'.val‖ ≤ (m + 1) ^ 2 * (‖y.val‖ * ‖y.inv‖) := by
      have e1 : g'.val = ((blockScalarDiagonal (m + 1) z)⁻¹ : GL (Fin (m + 1)) (EE k)).val * y.val * o'.inv := by
        rw [hg', Units.val_mul, Units.val_mul]; rfl
      have n1 : ‖((blockScalarDiagonal (m + 1) z)⁻¹ : GL (Fin (m + 1)) (EE k)).val‖ ≤ (m + 1) * ‖y.inv‖ := by
        rw [hDi, Matrix.linfty_opNorm_diagonal]
        exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => le_rfl).trans bzi
      rw [e1]
      calc _ ≤ ‖((blockScalarDiagonal (m + 1) z)⁻¹ : GL (Fin (m + 1)) (EE k)).val‖ * ‖y.val‖ * ‖o'.inv‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ((m + 1) * ‖y.inv‖) * ‖y.val‖ * ((m + 1) * 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right n1 (norm_nonneg _)) n2 (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _))
        _ = _ := by ring
    have hG2 : ‖g'.inv‖ ≤ (m + 1) ^ 2 * (‖y.val‖ * ‖y.inv‖) := by
      have e2 : g'.inv = o'.val * y.inv * (blockScalarDiagonal (m + 1) z : GL (Fin (m + 1)) (EE k)).val := by
        have : g'⁻¹ = o' * y⁻¹ * blockScalarDiagonal (m + 1) z := by rw [hg']; group
        show (g'⁻¹).val = _
        rw [this, Units.val_mul, Units.val_mul]; rfl
      have n1 : ‖(blockScalarDiagonal (m + 1) z : GL (Fin (m + 1)) (EE k)).val‖ ≤ (m + 1) * ‖y.val‖ := by
        rw [hD, Matrix.linfty_opNorm_diagonal]
        exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => le_rfl).trans bz
      rw [e2]
      calc _ ≤ ‖o'.val‖ * ‖y.inv‖ * ‖(blockScalarDiagonal (m + 1) z : GL (Fin (m + 1)) (EE k)).val‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ((m + 1) * 1) * ‖y.inv‖ * ((m + 1) * ‖y.val‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right n2' (norm_nonneg _)) n1 (norm_nonneg _)
              (mul_nonneg (by linarith) (norm_nonneg _))
        _ = _ := by ring
    have hh1 : ‖hh.val‖ ≤ m * ‖g'.val‖ := norm_le_ent hh.val (norm_nonneg _) fun i j => by
      rw [← blk_val u hh hu i j, ← hg]; exact GeneralLinearForms.Proofs₂.AdelicGroupComponents.entry_le _ _ _
    have hh2 : ‖hh.inv‖ ≤ m * ‖g'.inv‖ := norm_le_ent hh.inv (norm_nonneg _) fun i j => by
      rw [← blk_inv MA u hh hu i j, ← hg]; exact GeneralLinearForms.Proofs₂.AdelicGroupComponents.entry_le _ _ _
    have hP : 2 * (‖y.val‖ * ‖y.inv‖) ≤ nm y ^ 2 := by
      unfold nm; nlinarith [sq_nonneg (‖y.val‖ - ‖y.inv‖)]
    have hP0 : 0 ≤ ‖y.val‖ * ‖y.inv‖ := by positivity
    calc nm hh = ‖hh.val‖ + ‖hh.inv‖ := rfl
      _ ≤ m * ((m + 1) ^ 2 * (‖y.val‖ * ‖y.inv‖)) + m * ((m + 1) ^ 2 * (‖y.val‖ * ‖y.inv‖)) :=
        add_le_add (hh1.trans (mul_le_mul_of_nonneg_left hG1 h0)) (hh2.trans (mul_le_mul_of_nonneg_left hG2 h0))
      _ = (m : ℝ) * (m + 1) ^ 2 * (2 * (‖y.val‖ * ‖y.inv‖)) := by ring
      _ ≤ ((m : ℝ) + 1) * (m + 1) ^ 2 * nm y ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hP (by linarith) (by positivity)
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks
