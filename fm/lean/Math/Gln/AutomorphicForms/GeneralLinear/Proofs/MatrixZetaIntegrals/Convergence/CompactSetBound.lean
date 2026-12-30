import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Convergence.TriangularMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.Proofs₂.ReductionIntegrability (box_mul box_mono one_box realIdele_mem_box)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def C1 (n : ℕ) : ℝ := 3 + 2 ^ n * (n.factorial * 3 ^ n)

theorem alg (B : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (ho : OmApi k n) {C h r : ℝ} (y o : G k n)
    (t c : Fin n → (Ad k)ˣ) (x : Fin (n * n) → Ad k) (hy : Uni y) (hoo : o ∈ BoundedEntriesSet₂ C) (hc : (dg c : G k n) ∈ BoundedEntriesSet₂ 2) (h1 : 1 ≤ h)
    (hb : ∀ i j, (y * dg t).val i j ∈ box h)
    (hr : n * (n.factorial * h ^ n) ≤ Real.exp (r / Module.finrank ℚ k))
    (hx : ∀ i j : Fin n, i < j → ((GeneralLinearGroup.det (y * dg t) * zr k (-r))⁻¹).val *
      (x (finProdFinEquiv (i, j)) - (y * dg t).val i j * (c j).val) ∈ box 1) :
    ((y * dg t * o)⁻¹).val * Mx x (t * c) ∈ Units.val '' (BoundedEntriesSet₂ (n * C * C1 n) : Set (G k n)) := by
  set b := y * dg t with hbdef
  set s := GeneralLinearGroup.det b * zr k (-r) with hs
  let Em : Matrix (Fin n) (Fin n) (Ad k) := Matrix.of fun i j =>
    if i < j then (s⁻¹).val * (x (finProdFinEquiv (i, j)) - b.val i j * (c j).val) else 0
  have hEm : ∀ i j, Em i j ∈ box 1 := fun i j => by
    show (if i < j then _ else _) ∈ _
    split_ifs with hij
    · exact hx i j hij
    · exact box_zero zero_le_one
  have hM : Mx x (t * c) = (b * dg c).val + s.val • Em := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, mul_diagonal_val_apply, smul_eq_mul]
    show (if i = j then _ else if i < j then _ else _) = _ + _ * (if i < j then _ else _)
    by_cases e : i = j
    · subst e
      rw [if_pos rfl, if_neg (lt_irrefl _), mul_zero, add_zero, hbdef, mul_diagonal_val_apply, hy i i le_rfl, if_pos rfl]
      simp
    · rw [if_neg e]
      by_cases e2 : i < j
      · rw [if_pos e2, if_pos e2, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]; ring
      · have e3 : j ≤ i := not_lt.1 e2
        rw [if_neg e2, if_neg e2, hbdef, mul_diagonal_val_apply, hy i j e3, if_neg e]; simp
  let W : Matrix (Fin n) (Fin n) (Ad k) := (dg c : G k n).val + (zr k (-r)).val • (adjugate b.val * Em)
  have hbW : b.val * W = Mx x (t * c) := by
    have e0 : s.val = b.val.det * (zr k (-r)).val := by rw [hs, Units.val_mul]; rfl
    rw [hM, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, e0, mul_comm (zr k (-r)).val, Units.val_mul b]
  have hex : Real.exp (-r / Module.finrank ℚ k) * (n * (n.factorial * h ^ n * 1)) ≤ 1 := by
    rw [neg_div, Real.exp_neg, mul_one, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]; exact hr
  have hW : ∀ i j, W i j ∈ box 3 := fun i j => by
    have e1 : (adjugate b.val * Em) i j ∈ box (n * (n.factorial * h ^ n * 1)) := by
      rw [Matrix.mul_apply]
      have := GeneralLinearForms.Proofs₂.IwasawaCompactSets.box_sum B (Finset.univ : Finset (Fin n)) (fun l => adjugate b.val i l * Em l j)
        (c := n.factorial * h ^ n * 1) fun l _ => box_mul (box_adj B _ h1 hb i l) (hEm l j)
      simpa using this
    have e2 := box_mono hex (box_mul (realIdele_mem_box hl (-r)) e1)
    have e3 := box_add B (hc i j).1 e2
    rw [show (2 : ℝ) + 1 = 3 by norm_num] at e3
    exact e3
  have hdb : b.val.det = ∏ i, (t i).val := by
    have : GeneralLinearGroup.det b = ∏ i, t i := by
      rw [hbdef, map_mul, (hm.z0 y).2.2.2.2.2.2 hy, one_mul, hm.dg.2.1]
    rw [← Matrix.GeneralLinearGroup.val_det_apply, this]; simp
  have hdet : W.det = ∏ i, (c i).val := by
    have e := congrArg Matrix.det hbW
    rw [Matrix.det_mul, det_triangularMatrix, hdb] at e
    simp only [Pi.mul_apply, Units.val_mul, Finset.prod_mul_distrib] at e
    have hu : IsUnit (∏ i, (t i).val) := by
      have : (∏ i, (t i).val) = (∏ i, t i : (Ad k)ˣ).val := by simp
      rw [this]; exact Units.isUnit _
    exact hu.mul_left_cancel e
  let z : (Ad k)ˣ := ∏ i, (c i)⁻¹
  have hz : z.val * W.det = 1 := by
    rw [hdet]
    have : (∏ i, (c i).val) = (∏ i, c i : (Ad k)ˣ).val := by simp
    rw [this, ← Units.val_mul]; simp [z]
  let U : G k n := ⟨W, z.val • adjugate W,
    by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hz, one_smul],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hz, one_smul]⟩
  have hzb : z.val ∈ box (2 ^ n) := by
    have : z.val = ∏ i, ((c i)⁻¹).val := by
      show ((∏ i, (c i)⁻¹ : (Ad k)ˣ)).val = _
      rw [Units.coe_prod]
    rw [this]
    have := box_prod (Finset.univ : Finset (Fin n)) (fun i => ((c i)⁻¹).val) (c := 2)
      fun i _ => (GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.mem_box_of_dg_mem_Om hc i).2
    simpa using this
  have hpos : (0 : ℝ) ≤ 2 ^ n * (n.factorial * 3 ^ n) := by positivity
  have hU : U ∈ (BoundedEntriesSet₂ (C1 n) : Set (G k n)) := fun i j =>
    ⟨box_mono (by unfold C1; linarith) (hW i j),
      box_mono (by unfold C1; linarith) (box_mul hzb (box_adj B W (by norm_num) hW i j))⟩
  refine ⟨o⁻¹ * U, (ho.mul C (C1 n) o⁻¹ (ho.mul C C o hoo).1).2 U hU, ?_⟩
  rw [← hbW, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (b⁻¹).val, Units.inv_mul, Matrix.one_mul]

end GeneralLinearForms.Proofs₂.MatrixZetaConvergence
