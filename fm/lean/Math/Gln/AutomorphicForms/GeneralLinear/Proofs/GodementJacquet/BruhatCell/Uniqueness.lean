import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BruhatCell.TriangularFactorization

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BigBruhatCellDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂

variable {F : Type} [Field F] {n : ℕ}
open TriangularSubgroupsLongWeyl

def mkG (A : Matrix (Fin n) (Fin n) F) (h : A.det ≠ 0) : GL (Fin n) F :=
  ⟨A, A⁻¹, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 h), Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 h)⟩

theorem wl_mul_mul_wl_mem_UT_of_mem_LT {L : GL (Fin n) F} (hL : L ∈ (LT : Subgroup (GL (Fin n) F))) : wl n * L * wl n ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) F)) :=
  mem_upperTriangularGL_iff.2 fun a c h => by rw [longElement_conj_apply]; exact mem_LT.1 hL _ _ (Fin.rev_lt_rev.2 h)

theorem exist (hw : (wl n : GL (Fin n) F) * wl n = 1) (x : Matrix (Fin n) (Fin n) F)
    (hx : HasNonzeroMinors ((wl n : GL (Fin n) F).val * x)) :
    ∃ (y z : GL (Fin n) F) (t : Fin n → Fˣ), Uni y ∧ Uni z ∧ x = (y * dg t * wl n * z).val ∧
      z.val = MinorInverseRowMatrix ((wl n : GL (Fin n) F).val * x) * ((wl n : GL (Fin n) F).val * x) ∧
      ∀ i, (t i : F) * MinorInverseRowMatrix ((wl n : GL (Fin n) F).val * x) (Fin.rev i) (Fin.rev i) = 1 := by
  set M := (wl n : GL (Fin n) F).val * x with hMdef
  have hZ := z_low hx
  have hdet : (MinorInverseRowMatrix M).det * M.det = 1 := by rw [← det_mul, det_uni _ hZ]
  let RG : GL (Fin n) F := mkG (MinorInverseRowMatrix M) (left_ne_zero_of_mul_eq_one hdet)
  let MG : GL (Fin n) F := mkG M (right_ne_zero_of_mul_eq_one hdet)
  have hR : RG ∈ (LT : Subgroup (GL (Fin n) F)) := mem_LT.2 fun a c h => Rm_apply_eq_zero_of_lt M a c h
  have hb : wl n * RG⁻¹ * wl n ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) F)) := wl_mul_mul_wl_mem_UT_of_mem_LT (LT.inv_mem hR)
  obtain ⟨y, t, hy, ht, e⟩ := exists_eq_uni_mul_dg_of_mem_UT hb
  have hwi : (wl n : GL (Fin n) F)⁻¹ = wl n := inv_eq_of_mul_eq_one_right hw
  refine ⟨y, RG * MG, t, hy, fun a c h => hZ a c h, ?_, rfl, fun i => ?_⟩
  · rw [← e]
    have : wl n * RG⁻¹ * wl n * wl n * (RG * MG) = wl n * MG := by
      rw [mul_assoc (wl n * RG⁻¹), hw, mul_one, mul_assoc, inv_mul_cancel_left]
    rw [this, Units.val_mul]
    show x = (wl n : GL (Fin n) F).val * ((wl n : GL (Fin n) F).val * x)
    rw [← Matrix.mul_assoc, ← Units.val_mul, hw, Units.val_one, Matrix.one_mul]
  · have h1 := diag_inv hb i
    have h2 : (wl n * RG⁻¹ * wl n)⁻¹ = wl n * RG * wl n := by
      simp only [_root_.mul_inv_rev, inv_inv, hwi, mul_assoc]
    rw [h2, ← ht i, longElement_conj_apply] at h1
    exact h1

theorem uniq (hM : MatApi F n) (hw : (wl n : GL (Fin n) F) * wl n = 1) {y y' z z' : GL (Fin n) F} {t t' : Fin n → Fˣ}
    (hy : Uni y) (hy' : Uni y') (hz : Uni z) (hz' : Uni z') (e : y * dg t * wl n * z = y' * dg t' * wl n * z') :
    z = z' ∧ t = t' := by
  have hu : Uni (z' * z⁻¹) := (LocalWhittakerTest.UpperUnipotentSubgroup₂ hM).mul_mem hz' ((LocalWhittakerTest.UpperUnipotentSubgroup₂ hM).inv_mem hz)
  have hwi : (wl n : GL (Fin n) F)⁻¹ = wl n := inv_eq_of_mul_eq_one_right hw
  have e1 : (y' * dg t')⁻¹ * (y * dg t) = wl n * (z' * z⁻¹) * wl n := by
    rw [inv_mul_eq_iff_eq_mul]
    have : y * dg t = y' * dg t' * wl n * z' * z⁻¹ * (wl n)⁻¹ := by rw [← e]; group
    rw [this, hwi]; simp only [mul_assoc]
  have h1 : wl n * (z' * z⁻¹) * wl n ∈ (UpperTriangularGL₂ : Subgroup (GL (Fin n) F)) :=
    e1 ▸ UpperTriangularGL₂.mul_mem (UpperTriangularGL₂.inv_mem (UpperTriangularGL₂.mul_mem (unipotent_mem_upperTriangularGL hy') (dg_mem_upperTriangular t'))) (UpperTriangularGL₂.mul_mem (unipotent_mem_upperTriangularGL hy) (dg_mem_upperTriangular t))
  have h2 : z' * z⁻¹ ∈ (LT : Subgroup (GL (Fin n) F)) := by
    have := longElement_conj_mem_lowerTriangularGL h1
    have e2 : wl n * (wl n * (z' * z⁻¹) * wl n) * wl n = z' * z⁻¹ := by
      rw [mul_assoc (wl n) (z' * z⁻¹), ← mul_assoc (wl n) (wl n), hw, one_mul, mul_assoc, hw, mul_one]
    rwa [e2] at this
  have h3 := uni_LT hu h2
  have hzz : z = z' := (mul_inv_eq_one.1 h3).symm
  subst hzz
  have e4 : y * dg t = y' * dg t' := mul_right_cancel (mul_right_cancel e)
  refine ⟨rfl, funext fun i => Units.ext ?_⟩
  rw [← unipotent_mul_diagonal_val_diag hy t i, e4, unipotent_mul_diagonal_val_diag hy' t' i]

theorem hasNonzeroMinors_wl_mul_bruhat_product {y z : GL (Fin n) F} {t : Fin n → Fˣ} (hy : Uni y) (hz : Uni z) :
    HasNonzeroMinors ((wl n : GL (Fin n) F).val * (y * dg t * wl n * z).val) := by
  have : (wl n : GL (Fin n) F).val * (y * dg t * wl n * z).val = (wl n * (y * dg t) * wl n).val * z.val := by
    simp only [← Units.val_mul, mul_assoc]
  rw [this]
  refine hasNonzeroMinors_lowerTriangular_mul_unipotent _ _ (fun i c h => mem_LT.1 (longElement_conj_mem_lowerTriangularGL (UpperTriangularGL₂.mul_mem (unipotent_mem_upperTriangularGL hy) (dg_mem_upperTriangular t))) i c h) (fun i => ?_) hz
  rw [longElement_conj_apply, unipotent_mul_diagonal_val_diag hy]; exact (t _).ne_zero

end GeneralLinearForms.GodementJacquet.BigBruhatCellDecomposition
