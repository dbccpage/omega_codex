import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.NearbyUnitMatrix
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem exists_nearby_datum_uniform (δ : Dat lam o) (hA : Coef p A) (hM : T.AmaxCoefficientProperties p A) (hD : T.DeRhamRingEmbedding p A) (hF : T.FundamentalExactSequence p A)
    (hC : T.Cmp p) : ∃ h : ℕ, ∀ s : ℕ, ∃ κ m : ℕ, ∀ γ' : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A),
      (∀ i j, IsSmallInDeRham p A κ m ((γ' - δ.γ.val) i j)) → ∃ (δ' : Dat lam o) (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)),
        δ'.A0 = δ.A0 ∧ δ'.γ.val = γ' ∧ (∀ i j, IsPowMultipleOfAmax p A s (X i j)) ∧
        (tB p A ^ h • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) + X) * δ'.P = tB p A ^ h • δ.P := by
  obtain ⟨h, Δ', h0, hΔ, hΔ'⟩ := Del_compl hC lam o
  refine ⟨h, fun s => ?_⟩
  obtain ⟨u, hu⟩ := hD.iota_t.symm
  rw [← ιH_eq hD] at hu
  let S := ab hM hD hF
  let Q := δ.γ.val * Δ' * δ.M⁻¹.val
  have hQP : Q * δ.P.map (ιH hD) = xiD p A ^ h • 1 := by
    simp only [Q, δ.lat' hD, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc Δ', hΔ']; simp
  obtain ⟨bt, hbt⟩ := exists_mem_FB (tB p A ^ h)
  obtain ⟨c, hc⟩ := coef_near hM (h * n)
  obtain ⟨m, hm⟩ := S.exists_N h (δ.P.map (ιH hD)) Q (u.val ^ h • Q) hQP
    (max (bt + max 0 (1 + c - n * bt)) (s : ℤ))
  obtain ⟨b, hb⟩ := Ab.exists_hasEntriesInLattice (S := S) h δ.γ⁻¹.val
  refine ⟨h, (max 1 m - b).toNat, fun γ' hγ => ?_⟩
  have h1 : S.HasEntriesInLattice h (max 1 m) ((γ' - δ.γ.val) * δ.γ⁻¹.val) :=
    (Ab.HasEntriesInLattice.mul (S := S) (fun i j => (mem_GD_natCast_iff_SmD hD _ _ _).2 (hγ i j)) hb).mono le_rfl (by omega)
  obtain ⟨w, hw, hw'⟩ := inv_near hD h h0 _ (le_max_left _ _) _ h1
  have hγ' : (w * δ.γ).val = γ' := by
    rw [Units.val_mul, hw, Matrix.add_mul, Matrix.mul_assoc, Units.inv_mul]; simp
  obtain ⟨N, z, v, n1, n2, n3, n4⟩ := hm (w⁻¹.val - 1) fun i j =>
    GD_le_GD_of_le_of_le hD le_rfl (le_max_right _ _) (hw' i j)
  have n1' : ∀ i j, N i j ∈ FB p A (bt + max 0 (1 + c - n * bt)) := fun i j =>
    FB_le_FB_of_le (le_max_left _ _) (n1 i j)
  have nS : ∀ i j, IsPowMultipleOfAmax p A s (N i j) := fun i j =>
    (mem_FB_natCast_iff_SmB s (N i j)).1 (FB_le_FB_of_le (le_max_right _ _) (n1 i j))
  change N.map (mφ p A).B = (p : BmaxPlusWithCoefficients p A) ^ h • N at n2
  change Q * N.map (ιH hD) = xiD p A ^ h • z at n3
  change N.map (ιH hD) + _ = xiD p A ^ h • v at n4
  let U := tB p A ^ h • (1 : Matrix _ _ _) + N
  have φU : U.map (mφ p A).B = (p : BmaxPlusWithCoefficients p A) ^ h • U := by
    simp only [U, Matrix.map_add _ (map_add _), map_smul_one, map_pow, hM.t_phi, n2, smul_add,
      Matrix.map_one _ (map_zero _) (map_one _), smul_smul, mul_pow]
  have ιU : U.map (ιH hD) = (xiD p A * u) ^ h • (1 : Matrix _ _ _) + N.map (ιH hD) := by
    simp only [U, Matrix.map_add _ (map_add _), map_smul_one, map_pow, hu,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have QU : Q * U.map (ιH hD) = xiD p A ^ h • (u.val ^ h • Q + z) := by
    rw [ιU, Matrix.mul_add, n3, smul_add, smul_smul, mul_pow]; simp
  let L := δ.M⁻¹.val * (u.val ^ h • (1 : Matrix _ _ _) + v)
  have hPQ := mul_comm_of_smul (pow_mem hD.nzd h) hQP
  have key : Del lam o * (w * δ.γ)⁻¹.val * (u.val ^ h • Q + z) = xiD p A ^ h • L := by
    have e1 : Del lam o * (w * δ.γ)⁻¹.val = δ.M⁻¹.val * (δ.P.map (ιH hD) * w⁻¹.val) := by
      simp only [δ.lat' hD, mul_inv_rev, Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    have e2 : δ.P.map (ιH hD) * (u.val ^ h • Q + z) = U.map (ιH hD) := by
      apply smul_cancel (pow_mem hD.nzd h)
      rw [← Matrix.mul_smul, ← QU, ← Matrix.mul_assoc, hPQ, Matrix.smul_mul, Matrix.one_mul]
    rw [e1, Matrix.mul_assoc, ← Matrix.mul_smul (δ.M⁻¹).val, smul_add (xiD p A ^ h), ← n4, smul_smul,
      ← mul_pow, ← add_assoc, ← ιU, ← e2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, add_sub_cancel]
  have key2 : Del lam o * (w * δ.γ)⁻¹.val * Q * U.map (ιH hD) = (xiD p A ^ h * xiD p A ^ h) • L := by
    rw [Matrix.mul_assoc, QU, Matrix.mul_smul, key, smul_smul]
  have dΔ : (Del lam o).det * Δ'.det = xiD p A ^ (h * n) := by
    rw [← Matrix.det_mul, hΔ]; simp [pow_mul]
  obtain ⟨e, he⟩ : IsUnit ((w * δ.γ)⁻¹.val.det * δ.γ.val.det * δ.M⁻¹.val.det) :=
    ((Matrix.isUnits_det_units _).mul (Matrix.isUnits_det_units _)).mul (Matrix.isUnits_det_units _)
  have dU : e * ιH hD U.det = xiD p A ^ (h * n) * L.det := by
    have := congrArg Matrix.det key2
    simp only [Q, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul] at this
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hD.nzd (h * n))).1 ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, he, ← mul_assoc (xiD p A ^ (h * n)) (_ ^ _), ← this,
      ← dΔ]
    ring
  obtain ⟨a, k, ha⟩ := hF.fs2 (h * n) U.det (by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, φU]; simp [pow_mul])
    (by rw [← ιH_eq hD]; exact (Units.dvd_mul_left (u := e)).1 (Dvd.intro _ dU.symm))
  obtain ⟨a', ha'⟩ := hc k 1 (a - p ^ k) (by
    have := (pU_zpow_mul_mem_FB_add_iff _ k _).2 (det_near _ bt hbt _ (le_max_left _ _) N n1')
    rw [zpow_natCast, Units.val_pow_eq_pow_val, unit_p_val_bmaxPlus, mul_sub, ha, ← pow_mul] at this
    refine FB_le_FB_of_le (b := k + (n * bt + max 0 (1 + c - n * bt))) (by push_cast; omega) ?_
    convert this using 1
    simp only [map_sub, map_pow, map_natCast]; ring)
  obtain ⟨r, hr⟩ := ((isUnit_one_add_p hA a').map (aR p A)).map (rB p A)
  have dU' : U.det = tB p A ^ (h * n) * r := by
    refine (isUnit_p_bmaxPlus.pow k).mul_left_cancel ?_
    rw [ha, hr, eq_add_of_sub_eq ha']
    simp only [map_add, map_mul, map_pow, map_natCast, map_one]; ring
  have φr : (mφ p A).B r = r := by rw [hr, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl
  obtain ⟨L', hL'⟩ : IsUnit L := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [dU', map_mul, map_pow, ← hu, mul_pow, ← mul_assoc, mul_comm e.val, mul_assoc, mul_assoc,
      mul_cancel_left_mem_nonZeroDivisors (pow_mem hD.nzd _)] at dU
    exact dU ▸ (u.isUnit.pow _).mul (e.isUnit.mul (r.isUnit.map _)))
  let W := U.adjugate * (tB p A ^ h • δ.P)
  have UW : U * W = (tB p A ^ (h * n) * r) • tB p A ^ h • δ.P := by
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, dU', Matrix.smul_mul, Matrix.one_mul]
  have nz : tB p A ^ (h * n) * r ∈ nonZeroDivisors _ :=
    mul_mem (pow_mem hM.t_nzd _) r.isUnit.mem_nonZeroDivisors
  have canc : ∀ X Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), U * X = U * Y → X = Y := fun X Y e => by
    apply smul_cancel nz
    have := congrArg (U.adjugate * ·) e
    simpa only [← Matrix.mul_assoc, Matrix.adjugate_mul, dU', Matrix.smul_mul, Matrix.one_mul] using this
  have lat0 : ∀ (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) s, U * X = s • tB p A ^ h • δ.P →
      X.map (ιH hD) * (w * δ.γ).val = ιH hD s • ((u.val ^ h • L'⁻¹.val) * Del lam o) := fun X s e => by
    have e1 := congrArg (fun Y => L'⁻¹.val * (Del lam o * (w * δ.γ)⁻¹.val * Q * Y.map (ιH hD)) *
      (w * δ.γ).val) e
    simp only [Matrix.map_mul, map_smul_one, map_pow, ← hu, Matrix.mul_smul, Matrix.smul_mul] at e1
    rw [← Matrix.mul_assoc _ _ (X.map _), key2, Matrix.mul_assoc _ Q, hQP, ← hL', Matrix.smul_mul,
      Matrix.mul_smul, Units.inv_mul_cancel_left] at e1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, Units.inv_mul,
      smul_smul] at e1
    apply smul_cancel (mul_mem (pow_mem hD.nzd h) (pow_mem hD.nzd h))
    rw [e1, Matrix.smul_mul, smul_smul, smul_smul]
    congr 1; ring
  obtain ⟨P', hP'⟩ := exists_eq_t_pow_smul hM hD hF (h * n) W
    (Units.map (algebraMap (BmaxPlusWithCoefficients p A) _).toMonoidHom (primeUnitBmaxPlus p A ^ (h * n)) * δ.A0) (by
      apply smul_cancel (isUnit_p_bmaxPlus.pow h).mem_nonZeroDivisors
      apply canc
      have := congrArg (·.map (mφ p A).B) UW
      simp only [Matrix.map_mul, φU, map_smul_one, map_mul, map_pow, hM.t_phi, φr, δ.phi] at this
      rw [Matrix.mul_smul, ← Matrix.smul_mul, this, Matrix.mul_smul, ← Matrix.mul_assoc, UW, scalarUnit_mul_val]
      simp only [smul_smul, unit_p_val_bmaxPlus, mul_pow, Matrix.mul_smul, Matrix.smul_mul, Units.val_pow_eq_pow_val]
      congr 1; ring)
    ((u.val ^ (h * n) * ιH hD r) • ((u.val ^ h • L'⁻¹.val) * Del lam o * (w * δ.γ)⁻¹.val)) (by
      rw [smul_smul, ← mul_assoc, ← mul_pow, hu, ← map_pow, ← map_mul, ← Matrix.smul_mul,
        ← lat0 W _ UW, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one])
  have UP : U * (r⁻¹.val • P') = (1 : BmaxPlusWithCoefficients p A) • tB p A ^ h • δ.P := by
    apply smul_cancel nz
    rw [one_smul, ← UW, hP', Matrix.mul_smul, Matrix.mul_smul, smul_smul, Units.mul_inv_cancel_right]
  refine ⟨⟨r⁻¹.val • P', δ.Q * U, δ.c + h, canc _ _ ?_, δ.A0, ?_, δ.sm, w * δ.γ,
    Units.map (algebraMap (BdRPlusWithCoefficients p A) _).toMonoidHom (u ^ h) * L'⁻¹, ?_⟩, N, rfl, hγ', nS,
    UP.trans (one_smul _ _)⟩
  · rw [← Matrix.mul_assoc, UP, one_smul, Matrix.smul_mul, ← Matrix.mul_assoc, δ.PQ]
    simp [smul_smul, pow_add, mul_comm]
  · apply smul_cancel (isUnit_p_bmaxPlus.pow h).mem_nonZeroDivisors
    apply canc
    have := congrArg (·.map (mφ p A).B) UP
    simp only [Matrix.map_mul, φU, map_smul_one _ (tB p A ^ h), map_pow, hM.t_phi, δ.phi,
      one_smul] at this
    rw [Matrix.mul_smul, ← Matrix.smul_mul, this, Matrix.mul_smul, ← Matrix.mul_assoc, UP]
    simp [smul_smul, mul_pow]
  · rw [← ιH_eq hD, lat0 _ 1 UP]
    rw [scalarUnit_mul_val, map_one, one_smul, Units.val_pow_eq_pow_val]

end ArtinAllFieldsProofs.NearbyUnitMatrix
