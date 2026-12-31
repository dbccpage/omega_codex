import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Parabolic.LinearCombinations

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorParabolic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem spinorParabolic_scalar_val (hm : LeviEmbeddingProperties R n) (z : Rˣ) : (blockScalarDiagonal (2 ^ n) z : SpinorGL R n).val = z.val • 1 := (hm.mem false 1 z).2.2.1
theorem spinorParabolic_scalar_comm (hm : LeviEmbeddingProperties R n) (z : Rˣ) (g : SpinorGL R n) : blockScalarDiagonal (2 ^ n) z * g = g * blockScalarDiagonal (2 ^ n) z := (hm.mem false 1 z).2.2.2.1 g
theorem spinScalar_mul (hm : LeviEmbeddingProperties R n) (z z' : Rˣ) : (blockScalarDiagonal (2 ^ n) (z * z') : SpinorGL R n) = blockScalarDiagonal (2 ^ n) z * blockScalarDiagonal (2 ^ n) z' :=
  (hm.mem false 1 z).2.2.2.2 z'
theorem spinScalar_one (hm : LeviEmbeddingProperties R n) : (blockScalarDiagonal (2 ^ n) (1 : Rˣ) : SpinorGL R n) = 1 := by
  apply Units.ext
  rw [spinorParabolic_scalar_val hm]; simp
theorem spinScalar_inv (hm : LeviEmbeddingProperties R n) (z : Rˣ) : (blockScalarDiagonal (2 ^ n) z : SpinorGL R n)⁻¹ = blockScalarDiagonal (2 ^ n) z⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← spinScalar_mul hm, mul_inv_cancel, spinScalar_one hm]
theorem inv_leviEmbedding (hm : LeviEmbeddingProperties R n) (h : GL (Fin n) R) : (lv h)⁻¹ = lv h⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← hm.mul.2, mul_inv_cancel, hm.mul.1]

theorem parabolicElement_one₂ (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) : pp ((0, 1, 1) : ParabolicCoordinates d n R) = 1 := by
  show nn (0 : RadicalRoot d n → R) * blockScalarDiagonal (2 ^ n) 1 * lv 1 = 1
  rw [hn.mul.1, spinScalar_one hm, hm.mul.1, one_mul, one_mul]

theorem parabolicElement_mul₃ (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) (a b : ParabolicCoordinates d n R) : pp (parabolicCoordinatesMul a b) = pp a * pp b := by
  obtain ⟨x, z, h⟩ := a
  obtain ⟨y, z', h'⟩ := b
  show nn (x + act h y + br x (act h y)) * blockScalarDiagonal (2 ^ n) (z * z') * lv (h * h') =
    nn x * blockScalarDiagonal (2 ^ n) z * lv h * (nn y * blockScalarDiagonal (2 ^ n) z' * lv h')
  rw [← hn.mul.2, spinScalar_mul hm, hm.mul.2]
  have e1 := hn.act h y
  calc nn x * nn (act h y) * (blockScalarDiagonal (2 ^ n) z * blockScalarDiagonal (2 ^ n) z') * (lv h * lv h')
      = nn x * (nn (act h y) * blockScalarDiagonal (2 ^ n) z) * (blockScalarDiagonal (2 ^ n) z' * lv h) * lv h' := by group
    _ = nn x * (blockScalarDiagonal (2 ^ n) z * nn (act h y)) * (lv h * blockScalarDiagonal (2 ^ n) z') * lv h' := by
        rw [spinorParabolic_scalar_comm hm z, spinorParabolic_scalar_comm hm z']
    _ = nn x * blockScalarDiagonal (2 ^ n) z * (nn (act h y) * lv h) * blockScalarDiagonal (2 ^ n) z' * lv h' := by group
    _ = nn x * blockScalarDiagonal (2 ^ n) z * (lv h * nn y) * blockScalarDiagonal (2 ^ n) z' * lv h' := by rw [e1]
    _ = _ := by group

theorem sh_neg (x : RadicalRoot d n → R) : sh (-x) = -sh x := by
  ext i; unfold sh; split_ifs <;> simp

theorem bracket_neg_self_eq_zero (x : RadicalRoot d n → R) : br x (-x) = 0 := by
  ext α; unfold br; rw [sh_neg]; simp only [Pi.neg_apply, Pi.zero_apply]; ring

theorem parabolicElement_inv₃ (ha : St_act) (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) (a : ParabolicCoordinates d n R) :
    (pp a)⁻¹ = pp ((-act a.2.2⁻¹ a.1, a.2.1⁻¹, a.2.2⁻¹) : ParabolicCoordinates d n R) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← parabolicElement_mul₃ hm hn, ← parabolicElement_one₂ hm hn]
  congr 1
  obtain ⟨x, z, h⟩ := a
  obtain ⟨l, k, _⟩ := ha R n d
  have e : act h (-act h⁻¹ x) = -x := by
    rw [(l h).map_neg, ← (k x).2.1 h h⁻¹, mul_inv_cancel, (k x).1]
  show (x + act h (-act h⁻¹ x) + br x (act h (-act h⁻¹ x)), z * z⁻¹, h * h⁻¹) = _
  rw [e, bracket_neg_self_eq_zero, mul_inv_cancel, mul_inv_cancel, add_neg_cancel, add_zero]

theorem parabolicElement_mem_spinorGroup (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) (a : ParabolicCoordinates d n R) : pp a ∈ SpinorNormaliser R n d :=
  (SpinorNormaliser R n d).mul_mem ((SpinorNormaliser R n d).mul_mem (hn.mem a.1).1 (hm.mem d a.2.2 a.2.1).2.1) (hm.mem d a.2.2 a.2.1).1

theorem nM_oo_row_eq_single (hn : UnipotentElementProperties R n d) (x : RadicalRoot d n → R) (k : Fin (2 ^ n)) :
    nM x (oo n) k = 1 * (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k := by
  have := hn.tri x ∅ ((ix n).symm k) (by simp)
  rw [Equiv.apply_symm_apply] at this
  rw [this, one_mul, Pi.single_apply]
  by_cases h : k = oo n
  · rw [if_pos h, if_pos]; rw [h]; simp
  · rw [if_neg h, if_neg]; intro h'; apply h; show k = ix n ∅; rw [h']; simp

theorem pp_oo_row_eq_mul_single (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) (a : ParabolicCoordinates d n R) (k : Fin (2 ^ n)) :
    (pp a).val (oo n) k = a.2.1.val * (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k := by
  show ((nn a.1).val * (blockScalarDiagonal (2 ^ n) a.2.1 : SpinorGL R n).val * (lv a.2.2).val) (oo n) k = _
  rw [(hn.val a.1).1, spinorParabolic_scalar_val hm, mul_assoc, row_single _ _ _ _ _ (nM_oo_row_eq_single hn a.1), one_mul, smul_mul_assoc, one_mul,
    Matrix.smul_apply, smul_eq_mul, congrFun (hm.leviVacuumVector a.2.2) k]

theorem pp_mul_oo_row_eq_smul (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) (a : ParabolicCoordinates d n R) (g : SpinorMatrix R n) :
    ((pp a).val * g) (oo n) = a.2.1.val • g (oo n) := by
  funext k
  exact row_single _ _ _ _ _ (pp_oo_row_eq_mul_single hm hn a) k

theorem det_pp_sq_eq_pow (hm : LeviEmbeddingProperties R n) (hw : WeylElementProperties R n) (hn : UnipotentElementProperties R n d) (a : ParabolicCoordinates d n R) :
    GeneralLinearGroup.det (pp a) ^ 2 = (a.2.1 ^ 2 * GeneralLinearGroup.det a.2.2) ^ 2 ^ n := by
  have hz : GeneralLinearGroup.det (blockScalarDiagonal (2 ^ n) a.2.1 : SpinorGL R n) = a.2.1 ^ 2 ^ n := by
    apply Units.ext
    rw [GeneralLinearGroup.val_det_apply, spinorParabolic_scalar_val hm, det_smul, det_one, Fintype.card_fin, mul_one, Units.val_pow_eq_pow_val]
  show GeneralLinearGroup.det (nn a.1 * blockScalarDiagonal (2 ^ n) a.2.1 * lv a.2.2) ^ 2 = _
  rw [map_mul, map_mul, hn.det, hz, one_mul, mul_pow, hw.det, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 ^ n) 2]

end GeneralLinearForms.Proofs₂.SpinorParabolic
