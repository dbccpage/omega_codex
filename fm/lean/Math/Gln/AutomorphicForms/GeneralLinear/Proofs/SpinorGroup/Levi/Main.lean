import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Levi.ElementaryMatrices

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

theorem spinorLevi_scalar_val (z : Rˣ) : (RamanujanSelberg.blockScalarDiagonal (2 ^ n) z : SpinorGL R n).val = z.val • (1 : SpinorMatrix R n) := by
  show diagonal (fun a : Fin (2 ^ n) => if a.val < 2 ^ n then (z : R) else 1) = _
  ext a b
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

theorem conj_fwd (hr : Rel R n) (hw : St_row) (d : Bool) (g : GL (Fin n) R) (A : SpinorMatrix R n) :
    InV d A → InV d (((lv g)⁻¹).val * A * (lv g).val) := by
  rintro ⟨x, y, t, rfl, ht⟩
  refine ⟨(g⁻¹).val *ᵥ x, y ᵥ* g.val, t, ?_, ht⟩
  rw [leviEmbedding_inv hr hw]
  have hMiM : (lv g⁻¹).val * (lv g).val = 1 := by
    rw [← Units.val_mul, ← leviEmbedding_mul₅ hr hw, inv_mul_cancel, leviEmbedding_one₃ hr hw, Units.val_one]
  have hE : (lv g⁻¹).val * lc (eM R) x = lc (eM R) ((g⁻¹).val *ᵥ x) * (lv g⁻¹).val := by
    rw [leviEmbedding_val₂ hr hw]; exact cjA hr hw _ x
  have hF := linearCombination_fM_mul_leviEmbedding hr hw g y
  have hP : (lv g⁻¹).val * pM R n = pM R n * (lv g⁻¹).val := by
    rw [leviEmbedding_val₂ hr hw]; exact cjC hr hw _
  have t1 : (lv g⁻¹).val * lc (eM R) x * (lv g).val = lc (eM R) ((g⁻¹).val *ᵥ x) := by
    rw [hE, mul_assoc, hMiM, mul_one]
  have t2 : (lv g⁻¹).val * lc (fM R) y * (lv g).val = lc (fM R) (y ᵥ* g.val) := by
    rw [mul_assoc, hF, ← mul_assoc, hMiM, one_mul]
  have t3 : (lv g⁻¹).val * (t • pM R n) * (lv g).val = t • pM R n := by
    rw [mul_smul_comm, smul_mul_assoc, hP, mul_assoc, hMiM, mul_one]
  rw [mul_add, mul_add, add_mul, add_mul, t1, t2, t3]

theorem mem_all (hr : Rel R n) (hw : St_row) (d : Bool) (h : GL (Fin n) R) (z : Rˣ) :
    lv h ∈ SpinorNormaliser R n d ∧ RamanujanSelberg.blockScalarDiagonal (2 ^ n) z ∈ SpinorNormaliser R n d ∧
    (RamanujanSelberg.blockScalarDiagonal (2 ^ n) z : SpinorGL R n).val = z.val • 1 ∧ (∀ g : SpinorGL R n, RamanujanSelberg.blockScalarDiagonal (2 ^ n) z * g = g * RamanujanSelberg.blockScalarDiagonal (2 ^ n) z) ∧
    ∀ z', (RamanujanSelberg.blockScalarDiagonal (2 ^ n) (z * z') : SpinorGL R n) = RamanujanSelberg.blockScalarDiagonal (2 ^ n) z * RamanujanSelberg.blockScalarDiagonal (2 ^ n) z' := by
  refine ⟨?_, ?_, spinorLevi_scalar_val z, ?_, ?_⟩
  · intro A
    constructor
    · exact conj_fwd hr hw d h A
    · intro hA
      have := conj_fwd hr hw d h⁻¹ _ hA
      rw [← leviEmbedding_inv hr hw, inv_inv] at this
      simpa only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using this
  · intro A
    have hc : A * (RamanujanSelberg.blockScalarDiagonal (2 ^ n) z : SpinorGL R n).val = (RamanujanSelberg.blockScalarDiagonal (2 ^ n) z : SpinorGL R n).val * A := by
      rw [spinorLevi_scalar_val, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
    rw [mul_assoc, hc, Units.inv_mul_cancel_left]
  · intro g
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, spinorLevi_scalar_val, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · intro z'
    apply Units.ext
    rw [Units.val_mul, spinorLevi_scalar_val, spinorLevi_scalar_val, spinorLevi_scalar_val, Units.val_mul, smul_mul_smul_comm, mul_one]

theorem main : GeneralLinearForms.SpinorGroup.St_rel → GeneralLinearForms.SpinorGroup.St_row → GeneralLinearForms.SpinorGroup.AllLeviEmbeddingProperties := by
  intro hrel hw R _ n
  have hr := hrel R n
  exact {
    val := fun h => leviEmbedding_val₂ hr hw h
    mul := ⟨leviEmbedding_one₃ hr hw, leviEmbedding_mul₅ hr hw⟩
    cj := fun h x => ⟨by rw [leviEmbedding_val₂ hr hw]; exact cjA hr hw h.val x, linearCombination_fM_mul_leviEmbedding hr hw h x,
      by rw [leviEmbedding_val₂ hr hw]; exact cjC hr hw h.val⟩
    leviVacuumVector := fun h => by rw [leviEmbedding_val₂ hr hw]; exact leviMatrix_row_empty hr hw h.val
    deg := fun h I J hIJ => M_deg hr hw h I J hIJ
    one := fun h i j => M_one_entry hr hw h i j
    dg := fun t => lv_dg_val_eq_diagonal_prod hr hw t
    el := fun h i j y hij hv => lv_elementary_val_eq_one_add_smul hr hw h i j y hij hv
    tr := fun h => lv_tinv_eq_tinv_lv hr hw h
    mem := fun d h z => mem_all hr hw d h z }

end GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
