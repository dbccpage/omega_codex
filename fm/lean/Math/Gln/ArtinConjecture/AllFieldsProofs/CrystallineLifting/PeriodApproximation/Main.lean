import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PeriodApproximation.Iteration
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PeriodApproximation.UnitBound
set_option autoImplicit false
open scoped TensorProduct Matrix
open Ideal PadicHodge
noncomputable section
namespace ArtinAllFieldsProofs.SuccessiveApproximationLemma
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem toG (hD : T.DeRhamRingEmbedding p A) {κ k b : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ k ((p : BdRPlusWithCoefficients p A) ^ b * y)) :
    y ∈ PrimeXiPowerSubgroup hD κ ((k : ℤ) - b) := by
  refine (pV_zpow_mul_mem_GD_add_iff hD κ ((k : ℤ) - b) b y).1 ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_pV_eq_natCast, add_sub_cancel]
  exact (mem_GD_natCast_iff_SmD hD _ _ _).2 h

theorem mem_GD_of_xiD_pow_mul_mem (hD : T.DeRhamRingEmbedding p A) (h κ : ℕ) (a : ℤ) (z : BdRPlusWithCoefficients p A) (hz : xiD p A ^ h * z ∈ PrimeXiPowerSubgroup hD (h + κ) a) :
    z ∈ PrimeXiPowerSubgroup hD κ a := by
  obtain ⟨r, d, e⟩ := hz
  obtain ⟨r', rfl⟩ := int_pow hD h r ((Units.dvd_mul_left (u := pV hD ^ a)).1
    ⟨z - xiD p A ^ κ * d, by rw [mul_sub, e, pow_add]; ring⟩)
  refine ⟨r', d, (mul_cancel_left_mem_nonZeroDivisors (pow_mem hD.nzd h)).1 ?_⟩
  rw [e, map_mul, map_pow, pow_add]
  change _ * (xiD p A ^ h * _) + _ = _
  ring

theorem lemma1 (N m : ℕ) (hm : 1 ≤ m) (b : ℕ) : ∃ C : ℕ, ∀ (E : PadicCoeffField p), FiniteDimensional ℚ_[p] E →
    ∀ P P' η : Matrix (Fin N) (Fin N) (BdRPlusWithCoefficients p (OE E)),
    P' * P = iota p (OE E) (tB p (OE E)) ^ m • (1 : Matrix (Fin N) (Fin N) (BdRPlusWithCoefficients p (OE E))) →
    (∀ i j, IsSmallInDeRham p (OE E) (3 * m) 0 ((p : BdRPlusWithCoefficients p (OE E)) ^ b * P i j)) →
    (∀ i j, IsSmallInDeRham p (OE E) (3 * m) 0 ((p : BdRPlusWithCoefficients p (OE E)) ^ b * P' i j)) →
    (∀ i j, IsSmallInDeRham p (OE E) (3 * m) C (η i j)) →
    ∃ X : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E)),
      X.map (mφ p (OE E)).B = (p : BmaxPlusWithCoefficients p (OE E)) ^ m • X ∧
      (∀ k : ℕ, (∀ i j, IsSmallInDeRham p (OE E) (3 * m) (k + C) (η i j)) → ∀ i j, IsPowMultipleOfAmax p (OE E) k (X i j)) ∧
      (∃ W : GL (Fin N) (BdRPlusWithCoefficients p (OE E)),
        P * (1 + η) * P' *
            (tB p (OE E) ^ m • (1 : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) + X).map (iota p (OE E)) =
          iota p (OE E) (tB p (OE E)) ^ (2 * m) • W.val) ∧
      ∃ (c : OE E) (k : ℕ), c ≠ 0 ∧
        (p : BmaxPlusWithCoefficients p (OE E)) ^ k *
            (tB p (OE E) ^ m • (1 : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) + X).det =
          rB p (OE E) (aR p (OE E) c) * tB p (OE E) ^ (m * N) := by
  obtain ⟨c, hc⟩ := fs1_ab (p := p) m
  obtain ⟨au, hau⟩ := unit_bound (p := p) (3 * m) m
  refine ⟨c + 2 * b + au + 2 * m + 1, fun E hE P P' η hPP hP hP' hη => ?_⟩
  obtain ⟨u, hu, hub⟩ := hau E hE
  have hA := coef_ringOfIntegers E hE
  have hM := PadicHodge.max (OE E) hA
  have hD := PadicHodge.drs (OE E) hA
  have hF := PadicHodge.fs (OE E) hA
  have := nontrivial_D E hE
  let S := ab hM hD hF
  let T := xiD p (OE E) ^ m * ((u ^ m : _ˣ) : BdRPlusWithCoefficients p (OE E))
  have eT : iota p (OE E) (tB p (OE E)) ^ m = T := by simp [T, hu, mul_pow]
  have nT : T ∈ nonZeroDivisors (BdRPlusWithCoefficients p (OE E)) :=
    mul_mem (pow_mem hD.nzd _) (u ^ m).isUnit.mem_nonZeroDivisors
  rw [eT] at hPP
  have hPP' := mul_comm_of_smul nT hPP
  have gP : S.HasEntriesInLattice (3 * m) (-b) P := fun i j => show P i j ∈ PrimeXiPowerSubgroup hD (3 * m) (-b) by simpa using toG hD (hP i j)
  have gP' : S.HasEntriesInLattice (3 * m) (-b) P' := fun i j => show P' i j ∈ PrimeXiPowerSubgroup hD (3 * m) (-b) by simpa using toG hD (hP' i j)
  have gu : ((u⁻¹ ^ m : _ˣ) : BdRPlusWithCoefficients p (OE E)) ∈ PrimeXiPowerSubgroup hD (3 * m) (-au) := by simpa using toG hD hub
  let ui : BdRPlusWithCoefficients p (OE E) := ((u⁻¹ ^ m : _ˣ) : BdRPlusWithCoefficients p (OE E))
  have uT : ui * T = xiD p (OE E) ^ m := by
    simp only [ui, T]
    rw [mul_left_comm, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, mul_one]
  have uv : ((u ^ m : _ˣ) : BdRPlusWithCoefficients p (OE E)) * ui = 1 := by
    simp only [ui]
    rw [← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
  let Q := ui • P'
  have gQ : S.HasEntriesInLattice (3 * m) (-au - b) Q := fun i j => by
    rw [sub_eq_add_neg]
    exact mul_mem_deRhamLattice hD gu (gP' i j)
  have hQP : Q * P = xiD p (OE E) ^ m • 1 := by rw [Matrix.smul_mul, hPP, smul_smul, uT]
  let C := c + 2 * b + au + 2 * m + 1
  let H : ℕ → Prop := fun k => ∀ i j, IsSmallInDeRham p (OE E) (3 * m) (k + C) (η i j)
  have H0 : H 0 := by simpa [H, C] using hη
  have gη : ∀ k, H k → S.HasEntriesInLattice (3 * m) ((k + C : ℕ) : ℤ) η := fun k hk i j => (mem_GD_natCast_iff_SmD hD _ _ _).2 (hk i j)
  obtain ⟨X, z, v, n2, n3, n4, nk, nW⟩ : ∃ (X : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E)))
      (z v : Matrix (Fin N) (Fin N) (BdRPlusWithCoefficients p (OE E))),
      X.map (mφ p (OE E)).B = (p : BmaxPlusWithCoefficients p (OE E)) ^ m • X ∧
      Q * X.map (ιH hD) = xiD p (OE E) ^ m • z ∧
      X.map (ιH hD) + P * η * (P' + z) = xiD p (OE E) ^ m • v ∧
      (∀ k, H k → ∀ i j, IsPowMultipleOfAmax p (OE E) k (X i j)) ∧
      ∀ i j, (ui • v) i j ∈ PrimeXiPowerSubgroup hD 1 1 := by
    by_cases hall : ∀ k, H k
    · obtain ⟨Y, hY⟩ := Ab.eq_xi_pow_smul_of_hasEntriesInLattice (S := S) (3 * m) (C : ℤ) η fun k => by
        simpa [add_comm] using gη k (hall k)
      change η = xiD p (OE E) ^ (3 * m) • Y at hY
      refine ⟨0, 0, xiD p (OE E) ^ (2 * m) • (P * Y * P'), by simp, by simp, ?_, fun k _ i j => ⟨0, by simp⟩,
        fun i j => ?_⟩
      · rw [hY]
        simp [smul_smul, ← pow_add, show m + 2 * m = 3 * m by omega]
      · rw [smul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm ui, mul_assoc,
          show 2 * m = 1 + (2 * m - 1) by omega, pow_add, mul_assoc]
        exact S.Gxi 1 1 _
    · classical
      push Not at hall
      have hk0 : 0 < Nat.find hall := Nat.pos_of_ne_zero fun e => Nat.find_spec hall (e ▸ H0)
      obtain ⟨k, hk⟩ : ∃ k, Nat.find hall = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk0).symm⟩
      have Hk : H k := not_not.1 (Nat.find_min hall (by omega))
      have Hle : ∀ j, H j → j ≤ k := fun j hj => by
        by_contra hjk
        exact Nat.find_spec hall fun i l => (hj i l).mono hD le_rfl (by omega)
      have ge := gη k Hk
      obtain ⟨X, z, v, n1, n2, n3, n4⟩ := exists_N' (S := S) (hc E hE) P Q P' hQP
        (gP.mono (by omega) le_rfl) (gQ.mono (by omega) le_rfl) (gP'.mono (by omega) le_rfl)
        ((k : ℤ) + 2 * m + au + 1) η (ge.mono (by omega) (by push_cast [C]; omega))
        (ge.mono (by omega) (by push_cast [C]; omega))
      change Q * X.map (ιH hD) = xiD p (OE E) ^ m • z at n3
      change X.map (ιH hD) + _ = xiD p (OE E) ^ m • v at n4
      refine ⟨X, z, v, n2, n3, n4, fun j hj i l => (mem_FB_natCast_iff_SmB _ _).1
        (FB_le_FB_of_le (by have := Hle j hj; omega) (n1 i l)), ?_⟩
      have gz : S.HasEntriesInLattice (2 * m) ((k : ℤ) + 2 * m + au + 1 - (3 * m : ℕ) + (-au - b)) z := fun i j => by
        refine mem_GD_of_xiD_pow_mul_mem hD m (2 * m) _ _ ?_
        have := gQ.mul (Ab.HasEntriesInFiltration.iota (3 * m) n1) i j
        change (Q * X.map (ιH hD)) i j ∈ PrimeXiPowerSubgroup hD _ _ at this
        rw [n3] at this
        exact GD_le_GD_of_le_of_le hD (by omega) (by omega) this
      have gv : S.HasEntriesInLattice (2 * m) ((au : ℤ) + 1) (xiD p (OE E) ^ m • v) := by
        rw [← n4, Matrix.mul_add]
        exact ((Ab.HasEntriesInFiltration.iota (2 * m) n1).mono le_rfl (by push_cast; omega)).add
          (((((gP.mul ge).mul gP').mono (by omega) (by push_cast [C]; omega))).add
            ((((gP.mul ge).mono (show 2 * m ≤ 3 * m by omega) le_rfl).mul gz).mono le_rfl
              (by push_cast [C]; omega)))
      intro i j
      have h1 : v i j ∈ PrimeXiPowerSubgroup hD m ((au : ℤ) + 1) := mem_GD_of_xiD_pow_mul_mem hD m m _ _ (by rw [← two_mul]; exact gv i j)
      exact GD_le_GD_of_le_of_le hD hm (by omega) (mul_mem_deRhamLattice hD (GD_le_GD_of_le_of_le hD (show m ≤ 3 * m by omega) le_rfl gu) h1)
  let U := tB p (OE E) ^ m • (1 : Matrix (Fin N) (Fin N) (BmaxPlusWithCoefficients p (OE E))) + X
  have ιU : U.map (ιH hD) = T • (1 : Matrix (Fin N) (Fin N) (BdRPlusWithCoefficients p (OE E))) + X.map (ιH hD) := by
    rw [← eT, ← ιH_eq hD]
    simp only [U, Matrix.map_add _ (map_add _), map_smul_one, map_pow,
      Matrix.map_one _ (map_zero (ιH hD)) (map_one (ιH hD))]
  have hP'X : P' * X.map (ιH hD) = T • z := by
    have := congrArg (((u ^ m : _ˣ) : BdRPlusWithCoefficients p (OE E)) • ·) n3
    simp only [Q, Matrix.smul_mul, smul_smul, uv, one_smul] at this
    rw [this, mul_comm]
  have hPz : P * z = X.map (ιH hD) := smul_cancel nT (by
    rw [← Matrix.mul_smul, ← hP'X, ← Matrix.mul_assoc, hPP', Matrix.smul_mul, Matrix.one_mul])
  obtain ⟨w, hw, -⟩ := inv_near hD 1 one_pos 1 le_rfl (ui • v) nW
  have key : P * (1 + η) * P' * U.map (ιH hD) = T ^ 2 • w.val := by
    have e1 : P * (1 + η) * P' * U.map (ιH hD) = T • (P * (1 + η) * (P' + z)) := by
      rw [ιU, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc (P * (1 + η)) P' (X.map _),
        hP'X, Matrix.mul_smul, Matrix.mul_add (P * (1 + η)), smul_add]
    have e2 : P * (1 + η) * (P' + z) = T • (1 : Matrix _ _ _) + xiD p (OE E) ^ m • v := by
      rw [← n4, Matrix.mul_add P, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add P, hPP', hPz]
      abel
    rw [e1, e2, hw, smul_add, smul_add, smul_smul, smul_smul, smul_smul, pow_two, mul_assoc T T ui,
      mul_comm T ui, uT]
  obtain ⟨e, he, -⟩ := inv_near hD 1 one_pos 1 le_rfl η fun i j =>
    GD_le_GD_of_le_of_le hD (by omega) (by simp only [C]; omega) (gη 0 H0 i j)
  have φU : U.map (mφ p (OE E)).B = (p : BmaxPlusWithCoefficients p (OE E)) ^ m • U := by
    simp only [U, Matrix.map_add _ (map_add _), map_smul_one, map_pow, hM.t_phi, n2, smul_add,
      Matrix.map_one _ (map_zero (mφ p (OE E)).B) (map_one (mφ p (OE E)).B), smul_smul, mul_pow]
  have dU : e.val.det * ιH hD U.det = T ^ N * w.val.det := by
    have := congrArg Matrix.det key
    rw [← he] at this
    simp only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at this
    have h2 : P'.det * P.det = T ^ N := by
      have := congrArg Matrix.det hPP
      simpa [Matrix.det_mul, Matrix.det_smul] using this
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem nT N)).1 ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← mul_assoc (T ^ N) (T ^ N), ← pow_add, ← two_mul,
      pow_mul, ← this, ← h2]
    ring
  obtain ⟨a, k, ha⟩ := hF.fs2 (m * N) U.det (by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, φU]; simp [pow_mul])
    (by
      rw [← ιH_eq hD]
      refine ((Matrix.isUnits_det_units e).dvd_mul_left).1 ⟨((u ^ m : _ˣ) : BdRPlusWithCoefficients p (OE E)) ^ N * w.val.det, ?_⟩
      rw [dU, mul_pow, ← pow_mul, mul_assoc])
  refine ⟨X, n2, nk, ⟨w, ?_⟩, a, k, fun ha0 => ?_, by rw [ha, mul_comm]⟩
  · rw [← ιH_eq hD, pow_mul', ιH_eq hD, eT, ← key, ιH_eq hD]
  · rw [ha0, map_zero, map_zero, mul_zero] at ha
    have h0 := (isUnit_p_bmaxPlus.pow k).mul_right_eq_zero.1 ha
    rw [h0, map_zero, mul_zero] at dU
    exact (Matrix.isUnits_det_units w).ne_zero ((mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem nT N)).1
      (by rw [mul_comm]; exact dU.symm))

end ArtinAllFieldsProofs.SuccessiveApproximationLemma
