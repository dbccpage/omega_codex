import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Parabolic.RowStabiliser

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorParabolic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

theorem eM_form (j : Fin n) : eM R j = lc (eM R) (Pi.single j 1) + lc (fM R) 0 + (0 : R) • pM R n := by
  rw [lc_single, lc_zero, zero_smul, add_zero, add_zero]

theorem core (hU : St_row) (hr : Rel R n) (hn : UnipotentElementProperties R n d) (u : SpinorGL R n) (hu : u ∈ SpinorNormaliser R n d)
    (h1 : ∀ k, u.val (oo n) k = (Pi.single (oo n) (1 : R) : Fin (2 ^ n) → R) k)
    (hc : ∀ x, u.val * lc (eM R) x = lc (eM R) x * u.val) : ∃ x : RadicalRoot d n → R, u = nn x := by
  have hV : ∀ i, InV d ((u⁻¹).val * fM R i * u.val) := fun i => (hu _).1 (by rw [← lc_single (fM R) i]; exact inV_linearCombination_fM _)
  choose X Y T hγ hT using hV
  have ce : ∀ j, Commute u.val (eM R j) := fun j => by
    have := hc (Pi.single j 1)
    rwa [lc_single] at this
  have ce' : ∀ j, (u⁻¹).val * eM R j = eM R j * (u⁻¹).val := fun j => ((ce j).units_inv_left).eq
  have uu : u.val * (u⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have uu' : (u⁻¹).val * u.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hY : ∀ i j, Y i j = if j = i then 1 else 0 := by
    intro i j
    have a1 := pair hr (X i) (Y i) (Pi.single j 1) 0 (T i) 0
    have a2 := pair hr (Pi.single j 1) 0 (X i) (Y i) 0 (T i)
    rw [← hγ, ← eM_form] at a1 a2
    rw [dotProduct_single_one, mul_zero, add_zero] at a1
    rw [zero_dotProduct, zero_mul, add_zero] at a2
    have e : (u⁻¹).val * fM R i * u.val * eM R j + eM R j * ((u⁻¹).val * fM R i * u.val) = if j = i then 1 else 0 := by
      have s1 : (u⁻¹).val * fM R i * u.val * eM R j = (u⁻¹).val * (fM R i * eM R j) * u.val := by
        rw [mul_assoc, (ce j).eq]; simp only [mul_assoc]
      have s2 : eM R j * ((u⁻¹).val * fM R i * u.val) = (u⁻¹).val * (eM R j * fM R i) * u.val := by
        simp only [← mul_assoc]; rw [← ce' j]
      rw [s1, s2, ← add_mul, ← mul_add, add_comm, hr.ef j i]
      split_ifs
      · rw [mul_one, uu']
      · rw [mul_zero, zero_mul]
    have e' := congrFun (congrFun (congrArg (fun M : SpinorMatrix R n => (M : Fin (2 ^ n) → Fin (2 ^ n) → R)) e) (oo n)) (oo n)
    simp only [Matrix.add_apply] at e'
    rw [a1, a2, add_zero] at e'
    rw [e']
    split_ifs <;> simp
  have hY' : ∀ i, Y i = Pi.single i 1 := fun i => by
    ext j; rw [hY, Pi.single_apply]
  have hpr : ∀ i j, ((u⁻¹).val * (fM R i * fM R j) * u.val) (oo n) (oo n) = X j i + T i * T j := by
    intro i j
    have a1 := pair hr (X i) (Y i) (X j) (Y j) (T i) (T j)
    rw [← hγ, ← hγ, hY', single_one_dotProduct] at a1
    rw [← a1]
    refine congrFun (congrFun (congrArg (fun M : SpinorMatrix R n => (M : Fin (2 ^ n) → Fin (2 ^ n) → R)) ?_) (oo n)) (oo n)
    calc (u⁻¹).val * (fM R i * fM R j) * u.val = (u⁻¹).val * fM R i * 1 * fM R j * u.val := by simp only [mul_assoc, one_mul]
      _ = _ := by rw [← uu]; simp only [mul_assoc]
  have r1 : ∀ i, X i i + T i * T i = 0 := fun i => by
    rw [← hpr, (hr.ff i i).2, mul_zero, zero_mul]; rfl
  have r2 : ∀ i j, (X i j + T i * T j) + (X j i + T j * T i) = 0 := fun i j => by
    have e1 := hpr j i
    have e2 := hpr i j
    have e3 : ((u⁻¹).val * (fM R j * fM R i) * u.val) (oo n) (oo n) + ((u⁻¹).val * (fM R i * fM R j) * u.val) (oo n) (oo n) = 0 := by
      rw [← Matrix.add_apply, ← add_mul, ← mul_add, (hr.ff j i).1, mul_zero, zero_mul]; rfl
    rw [e1, e2] at e3
    linear_combination e3
  let x : RadicalRoot d n → R := fun α => if α.1.1 = α.1.2 then T α.1.1 else X α.1.1 α.1.2 + T α.1.1 * T α.1.2
  have hsh : sh x = T := by
    ext i
    unfold sh
    split_ifs with hd
    · simp [x]
    · exact (hT i (by simpa using hd)).symm
  have hsk : ∀ i j, sk x i j = X i j + T i * T j := by
    intro i j
    unfold sk
    rw [Matrix.of_apply]
    split_ifs with h h'
    · simp [x, h.ne]
    · simp only [x, h'.ne, if_false]
      linear_combination -(r2 i j)
    · have : i = j := le_antisymm (not_lt.1 h') (not_lt.1 h)
      subst this
      exact (r1 i).symm
  refine ⟨x, Units.ext ?_⟩
  rw [(hn.val x).1]
  refine (hU R n fun i => lc (eM R) (X i) + lc (fM R) (Y i) + T i • pM R n).1 _ _ ?_ ?_ ?_
  · funext k
    rw [h1, nM_oo_row_eq_single hn, one_mul]
  · intro i
    rw [← hγ]
    simp only [← mul_assoc]
    rw [uu, one_mul]
  · intro i
    have := (hn.cj x (Pi.single i 1)).2
    rw [lc_single, hsh, single_one_dotProduct] at this
    rw [this, hY', lc_single]
    congr 1
    have e : (Pi.single i 1 ᵥ* sk x - T i • T) = X i := by
      ext j
      rw [single_one_vecMul]
      show sk x i j - T i * T j = X i j
      rw [hsk]; ring
    rw [e]; abel

theorem par (hU : St_row) (hr : Rel R n) (hm : LeviEmbeddingProperties R n) (hn : UnipotentElementProperties R n d) (g : SpinorGL R n) (hg : g ∈ SpinorNormaliser R n d)
    (h0 : ∀ B ≠ oo n, g.val (oo n) B = 0) : ∃ a : ParabolicCoordinates d n R, g = pp a := by
  obtain ⟨z, z1, z2⟩ := unit_row g h0
  obtain ⟨h, hh⟩ := exists_gl_mul_linearCombination_eM hr g hg z z1 z2
  have hval : (g * lv h⁻¹ * blockScalarDiagonal (2 ^ n) z⁻¹).val = (z⁻¹).val • (g.val * (lv h⁻¹).val) := by
    rw [Units.val_mul, Units.val_mul, spinorParabolic_scalar_val hm, mul_smul_comm, mul_one]
  obtain ⟨x, hx⟩ := core hU hr hn (g * lv h⁻¹ * blockScalarDiagonal (2 ^ n) z⁻¹)
    ((SpinorNormaliser R n d).mul_mem ((SpinorNormaliser R n d).mul_mem hg (hm.mem d h⁻¹ z⁻¹).1) (hm.mem d h⁻¹ z⁻¹).2.1)
    (fun k => by
      rw [hval, Matrix.smul_apply, row_single _ _ _ _ _ z1, congrFun (hm.leviVacuumVector h⁻¹) k, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_mul])
    (fun y => by
      rw [hval, smul_mul_assoc, mul_smul_comm, mul_assoc, (hm.cj h⁻¹ y).1, ← mul_assoc, hh, mulVec_mulVec, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_mulVec, mul_assoc])
  refine ⟨(x, z, h), ?_⟩
  show g = nn x * blockScalarDiagonal (2 ^ n) z * lv h
  rw [← hx, ← inv_leviEmbedding hm, ← spinScalar_inv hm]
  group

end GeneralLinearForms.Proofs₂.SpinorParabolic
