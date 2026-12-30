import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.ArtinianCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Ab Ideal

namespace BreuilKisin.DeformedFamilies
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

theorem phi_zpow (a : ℤ) : (mφ p A).B ((primeUnitBmaxPlus p A ^ a : _ˣ) : BmaxPlusWithCoefficients p A) = (primeUnitBmaxPlus p A ^ a : _ˣ) := by
  have : Units.map (mφ p A).B.toMonoidHom (primeUnitBmaxPlus p A) = primeUnitBmaxPlus p A := Units.ext (map_natCast (mφ p A).B p)
  conv_rhs => rw [← this, ← map_zpow]
  rfl

def ab2 (hA : Coef p A) (hR : T.CoefficientPeriodRingProperties p A) : FilteredPeriodPair (BmaxPlusWithCoefficients p A) (BdRPlusWithCoefficients p A) where
  toAb := ab (max A hA) (drs A hA) (fs A hA)
  t := tB p A
  FMulMem := mul_mem_scaledAmaxLattice
  Fil_exhaustive := exists_mem_FB
  t_nzd := (max A hA).t_nzd
  pi_mem_nonZeroDivisors := isUnit_p_bmaxPlus.mem_nonZeroDivisors
  φt := (max A hA).t_phi
  ιt := by have := (drs A hA).iota_t.symm.dvd; rwa [← ιH_eq (drs A hA)] at this
  surj h := by
    obtain ⟨c, hc⟩ := hR.surj h
    refine ⟨c, fun a b hb => ?_⟩
    obtain ⟨w, w1, w2, w3⟩ := hc ((primeUnitBmaxPlus p A ^ (c - a) : _ˣ) * b) ((mem_FB_natCast_iff_SmB _ _).1 (by
      simpa using (pU_zpow_mul_mem_FB_add_iff a (c - a) b).2 hb))
    refine ⟨(primeUnitBmaxPlus p A ^ (a - c) : _ˣ) * w, show _ ∈ FB p A _ by
      simpa using (pU_zpow_mul_mem_FB_add_iff 0 (a - c) w).2 ((mem_FB_natCast_iff_SmB 0 _).2 w1), ?_, ?_⟩
    · change _ ∣ ιH (drs A hA) _
      rw [map_mul, ιH_eq]; exact w2.mul_left _
    · change (mφ p A).B _ - (p : BmaxPlusWithCoefficients p A) ^ h * _ = _
      rw [map_mul, phi_zpow, mul_left_comm, ← mul_sub, w3, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      simp
  tdiv h := by
    obtain ⟨c, hc⟩ := hR.tdiv h
    refine ⟨c, fun a y hy => (pU_zpow_mul_mem_FB_add_iff _ (c - a) y).1 ?_⟩
    have := (mem_FB_natCast_iff_SmB 0 _).2 (hc 0 ((primeUnitBmaxPlus p A ^ (c - a) : _ˣ) * y) ((mem_FB_natCast_iff_SmB _ _).1 (by
      simpa [mul_left_comm] using (pU_zpow_mul_mem_FB_add_iff a (c - a) _).2 hy)))
    simpa using this
  tcrit h b hb := hR.tcrit h b fun m => by have := hb m; rwa [← ιH_eq (drs A hA)]

theorem unit_near {T : Type} [CommRing T] (hT : IsAdicComplete (span {(p : T)}) T)
    {X Y : Matrix (Fin n) (Fin n) T} (hX : IsUnit X) (h : ∀ i j, (p : T) ∣ (Y - X) i j) : IsUnit Y := by
  obtain ⟨a, ha⟩ := mem_span_singleton'.1 (det_add_sub (span {(p : T)}) X (Y - X)
    fun i j => mem_span_singleton.2 (h i j))
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).1 hX
  have j := Ideal.mem_jacobson_bot.1
    (IsAdicComplete.le_jacobson_bot (span {(p : T)}) (mem_span_singleton_self _)) (a * u⁻¹)
  rw [Matrix.isUnit_iff_isUnit_det]
  rw [add_sub_cancel, ← hu] at ha
  have : Y.det = ((p : T) * (a * u⁻¹) + 1) * u := by
    rw [add_mul, mul_assoc, mul_assoc, Units.inv_mul]; linear_combination -ha
  exact this ▸ j.mul u.isUnit

theorem exists_unit_one_add_of_small (hA : Coef p A) (m : ℕ) (hm : 1 ≤ m) (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
    (hX : ∀ i j, IsPowMultipleOfAmax p A m (X i j)) :
    ∃ u : GL (Fin n) (BmaxPlusWithCoefficients p A), u.val = 1 + X ∧ ∀ i j, (u⁻¹.val - 1) i j ∈ FB p A m := by
  choose z hz using hX
  obtain ⟨v, hv⟩ := unit_near (max A hA).complete (Y := 1 + (p : AmaxWithCoefficients p A) ^ m • Matrix.of z) isUnit_one
    fun i j => by simpa using (dvd_pow_self _ (by omega)).mul_right _
  have e : (Matrix.GeneralLinearGroup.map (algebraMap _ (BmaxPlusWithCoefficients p A)) v).val = 1 + X := by
    change v.val.map _ = _
    rw [hv, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    congr 1; ext i j; simp [hz]
  refine ⟨_, e, fun i j => ?_⟩
  have := (Matrix.GeneralLinearGroup.map (algebraMap _ (BmaxPlusWithCoefficients p A)) v).inv_mul
  rw [e, Matrix.mul_add, Matrix.mul_one] at this
  rw [← this, sub_add_cancel_left, Matrix.neg_apply, Matrix.mul_apply]
  refine neg_mem (sum_mem fun k _ => ?_)
  have := mul_mem_scaledAmaxLattice (algebraMap_mem_FB_zero (v⁻¹.val i k)) ((mem_FB_natCast_iff_SmB _ _).2 ⟨_, hz k j⟩)
  rw [zero_add] at this
  exact this

theorem eig (hA : Coef p A) (c : ℕ) : ∃ c3 : ℕ, ∀ (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) V
    (a₁ : Matrix (Fin n) (Fin n) A), X.map (fB A) = (p : BmaxPlusWithCoefficients p A) ^ c • X →
    X.map (ιH (drs A hA)) = xiD p A ^ c • V →
    (∀ i j, (X - tB p A ^ c • a₁.map (aB A) : Matrix _ _ _) i j ∈ FB p A c3) →
    ∃ a', X = tB p A ^ c • (a₁ + (p : A) • a').map (aB A) := by
  obtain ⟨c3, h3⟩ := coef_near (max A hA) c
  refine ⟨1 + c3, fun X V a₁ h1 h2 h => ?_⟩
  rw [ιH_eq] at h2
  obtain ⟨k, hk⟩ := exists_p_pow_smul_eq_t_pow_smul_matrix (fs A hA) c X h1 V h2
  obtain ⟨a, ha⟩ := hk k le_rfl
  choose a' ha' using fun i j => h3 k 1 ((a - (p : A) ^ k • a₁) i j) (by
    have h2 := (pU_zpow_mul_mem_FB_add_iff _ k _).2 (h i j)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, unit_p_val_bmaxPlus, ← smul_eq_mul, ← Matrix.smul_apply,
      smul_sub, ha] at h2
    refine FB_le_FB_of_le (b := k + (1 + c3 : ℕ)) (by push_cast; omega) ?_
    convert h2 using 1
    simp [mul_sub, mul_left_comm])
  refine ⟨Matrix.of a', smul_cancel (isUnit_p_bmaxPlus.pow k).mem_nonZeroDivisors ?_⟩
  have e1 : a = (p : A) ^ k • (a₁ + (p : A) • Matrix.of a') := by
    rw [smul_add, smul_smul, ← pow_succ, ← sub_eq_iff_eq_add']
    exact Matrix.ext ha'
  rw [ha, e1, map_smul_one, map_pow, map_natCast, smul_comm]

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}
structure Out (hA : Coef p A) (δ δ' : Dat lam o) (s : ℤ) (u : GL (Fin n) (BmaxPlusWithCoefficients p A))
    (w : GL (Fin n) (BdRPlusWithCoefficients p A)) (Q' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (e : GL (Fin n) A) : Prop where
  A0 : δ'.A0 = u * δ.A0
  γ : δ'.γ = w * δ.γ
  P : ∀ i j, (δ'.P - δ.P) i j ∈ FB p A s
  Q : ∀ i j, (Q' - δ.Q) i j ∈ FB p A s
  e1 : ∀ i j, (p : A) ∣ (e.val - 1) i j
  PQ : δ'.P * Q' = tB p A ^ δ.c • e.val.map (aB A)
  φQ : δ'.A0.val * Q'.map (fB A) = (p : BmaxPlusWithCoefficients p A) ^ δ.c • Q'
  L1 : ∃ L, δ'.P.map (ιH (drs A hA)) * w.val * δ.Q.map (ιH (drs A hA)) = xiD p A ^ δ.c • L
  L2 : ∃ L, δ.P.map (ιH (drs A hA)) * w⁻¹.val * Q'.map (ιH (drs A hA)) = xiD p A ^ δ.c • L

theorem deform (hA : Coef p A) (hR : T.CoefficientPeriodRingProperties p A) (δ : Dat lam o) (s₀ : ℤ) : ∃ m : ℕ, ∀ η₁ η₂,
    (∀ i j, IsPowMultipleOfAmax p A m (η₁ i j)) → (∀ i j, IsSmallInDeRham p A (δ.c + 1) m (η₂ i j)) →
    (∀ i j, Smooth (fun g => (mσ A g).B) (((1 + η₁) * δ.A0.val) i j)) →
    ∃ δ' u w Q' e, u.val = 1 + η₁ ∧ w.val = 1 + η₂ ∧ Out hA δ δ' s₀ u w Q' e := by
  have hM := max A hA
  have hD := drs A hA
  let S := ab2 hA hR
  obtain ⟨c3, h3⟩ := eig (n := n) hA δ.c
  obtain ⟨bP, hP⟩ := S.exists_matrix_filtration_level δ.P
  obtain ⟨bQ, hQ⟩ := S.exists_matrix_filtration_level δ.Q
  let s := Max.max s₀ (Max.max (c3 - bP) (Max.max (c3 - bQ) (Max.max c3 0)))
  let A1 : GL (Fin n) (BmaxPlusWithCoefficients p A) := Units.map (algebraMap (BmaxPlusWithCoefficients p A) _).toMonoidHom (primeUnitBmaxPlus p A ^ δ.c) *
    W.inverseTransposeGL δ.A0
  have hA1 : A1.val = (p : BmaxPlusWithCoefficients p A) ^ δ.c • δ.A0⁻¹.valᵀ := scalarUnit_mul_val _ _
  obtain ⟨m1, h1⟩ := S.solve δ.c δ.P δ.Q δ.A0 δ.PQ (δ.mul_map_frobenius_eq_p_pow_smul hM) s
  obtain ⟨m2, h2⟩ := S.solve δ.c δ.Qᵀ δ.Pᵀ A1 (by
      rw [← Matrix.transpose_mul, δ.PQ, Matrix.transpose_smul, Matrix.transpose_one]; rfl) (by
      change _ * δ.Pᵀ.map (mφ p A).B = (p : BmaxPlusWithCoefficients p A) ^ δ.c • _
      rw [hA1, Matrix.transpose_map, δ.phi, Matrix.smul_mul, ← Matrix.transpose_mul,
        Units.mul_inv_cancel_right]) s
  refine ⟨(Max.max 1 (Max.max m1 m2)).toNat, fun η₁ η₂ a1 a2 a3 => ?_⟩
  obtain ⟨u, hu, hu'⟩ := exists_unit_one_add_of_small hA _ (by omega) η₁ a1
  obtain ⟨w, hw, hw'⟩ := inv_near hD _ δ.c.succ_pos _ (by omega) η₂ fun i j => (mem_GD_natCast_iff_SmD hD _ _ _).2 (a2 i j)
  obtain ⟨z2, L2, b1, b2, b3⟩ := h1 (u⁻¹.val - 1) (w⁻¹.val - 1) (fun i j => FB_le_FB_of_le (by omega) (hu' i j))
    fun i j => GD_le_GD_of_le_of_le hD (by omega) (by omega) (hw' i j)
  obtain ⟨z1, L1, c1, c2, c3'⟩ := h2 η₁ᵀ η₂ᵀ (fun i j => FB_le_FB_of_le (by omega) ((mem_FB_natCast_iff_SmB _ _).2 (a1 j i)))
    fun i j => GD_le_GD_of_le_of_le hD (by omega) (by omega) ((mem_GD_natCast_iff_SmD hD _ _ _).2 (a2 j i))
  rw [add_sub_cancel] at b2 b3
  change _ * (δ.Q + z2).map (fB A) = (p : BmaxPlusWithCoefficients p A) ^ δ.c • _ at b2
  change δ.P.map (ιH hD) * _ * (δ.Q + z2).map (ιH hD) = xiD p A ^ δ.c • _ at b3
  let P' := δ.P + z1ᵀ
  have eP : δ.Pᵀ + z1 = P'ᵀ := by simp [P']
  have φP : P'.map (mφ p A).B = P' * (u * δ.A0).val := by
    change A1.val * (δ.Pᵀ + z1).map (mφ p A).B = (p : BmaxPlusWithCoefficients p A) ^ δ.c • _ at c2
    rw [hA1, eP, Matrix.smul_mul, ← Matrix.transpose_one, ← Matrix.transpose_add, ← hu,
      Matrix.transpose_map, ← Matrix.transpose_mul, ← Matrix.transpose_mul] at c2
    have := Matrix.transpose_injective (smul_cancel (isUnit_p_bmaxPlus.pow _).mem_nonZeroDivisors c2)
    rw [Units.val_mul, ← Matrix.mul_assoc, ← this, Units.inv_mul_cancel_right]
  have ιP : P'.map (ιH hD) * w.val * δ.Q.map (ιH hD) = xiD p A ^ δ.c • L1ᵀ := by
    change δ.Qᵀ.map (ιH hD) * _ * (δ.Pᵀ + z1).map (ιH hD) = xiD p A ^ δ.c • _ at c3'
    rw [eP, ← Matrix.transpose_one, ← Matrix.transpose_add, ← hw, Matrix.transpose_map,
      Matrix.transpose_map, ← Matrix.transpose_mul, ← Matrix.transpose_mul] at c3'
    rw [Matrix.mul_assoc, ← Matrix.transpose_smul, ← c3', Matrix.transpose_transpose]
  have φQ : (u * δ.A0).val * (δ.Q + z2).map (fB A) = (p : BmaxPlusWithCoefficients p A) ^ δ.c • (δ.Q + z2) := by
    rw [Units.val_mul, Matrix.mul_assoc, b2, Matrix.mul_smul, Units.mul_inv_cancel_left]
  obtain ⟨τ, hτ⟩ := hD.iota_t.symm
  rw [← ιH_eq hD] at hτ
  have ιQP : δ.Q.map (ιH hD) * δ.P.map (ιH hD) = (xiD p A ^ δ.c * τ ^ δ.c) • 1 := by
    rw [← Matrix.map_mul, δ.datumQ_mul_datumP_eq_t_pow_smul_one hM, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), map_pow,
      ← hτ, mul_pow]
  have ιX : (P' * (δ.Q + z2)).map (ιH hD) = xiD p A ^ δ.c • (τ⁻¹.val ^ δ.c • (L1ᵀ * L2)) := by
    apply smul_cancel (mul_mem (pow_mem hD.nzd δ.c) (τ.isUnit.pow δ.c).mem_nonZeroDivisors)
    have := congrArg₂ (· * ·) ιP b3
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (δ.Q.map _), ιQP, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Units.mul_inv_cancel_left, smul_smul] at this
    rw [Matrix.map_mul, this, smul_smul, smul_smul]
    congr 1
    rw [mul_right_comm _ (τ.val ^ _), mul_assoc _ (τ.val ^ _), ← mul_pow τ.val, Units.mul_inv, one_pow, mul_one]
  obtain ⟨a, ha⟩ := h3 (P' * (δ.Q + z2)) _ 1 (by
      rw [Matrix.map_mul, φP, Matrix.mul_assoc, φQ, Matrix.mul_smul]) ιX (by
    have c1' : S.HasEntriesInFiltration s z1ᵀ := fun i j => c1 j i
    have : P' * (δ.Q + z2) - tB p A ^ δ.c • (1 : Matrix _ _ A).map (aB A) =
        δ.P * z2 + z1ᵀ * δ.Q + z1ᵀ * z2 := by
      rw [Matrix.map_one _ (map_zero _) (map_one _), ← δ.PQ]
      simp only [P', Matrix.mul_add, Matrix.add_mul]; abel
    rw [this]
    exact S.add (S.add (S.mono (S.mul hP b1) (by omega)) (S.mono (S.mul c1' hQ) (by omega)))
      (S.mono (S.mul c1' b1) (by omega)))
  obtain ⟨e, he⟩ := unit_near hA.2 (Y := 1 + (p : A) • a) isUnit_one fun i j => by simp
  rw [← he] at ha
  obtain ⟨L, hL⟩ : IsUnit L1ᵀ := by
    rw [ha, map_smul_one, map_pow, ← hτ, mul_pow, ← smul_smul] at ιX
    have := congrArg Matrix.det (smul_cancel (pow_mem hD.nzd _) ιX)
    rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_mul, Matrix.map_map] at this
    have hu : IsUnit (e.val.map ((ιH hD).comp (aB A))).det :=
      Matrix.isUnits_det_units (Matrix.GeneralLinearGroup.map _ e)
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right
      (this ▸ ((τ.isUnit.pow _).pow _).mul hu))
  refine ⟨⟨P', (δ.Q + z2) * e⁻¹.val.map (aB A), δ.c, ?_, u * δ.A0, φP, by
    rw [Units.val_mul, hu]; exact a3, w * δ.γ, Units.map (algebraMap (BdRPlusWithCoefficients p A) _).toMonoidHom
      (τ⁻¹ ^ δ.c) * (L * δ.M), ?_⟩, u, w, δ.Q + z2, e, hu, hw, rfl, rfl, fun i j => ?_, fun i j => ?_,
    fun i j => by simp [he], ha, φQ, ⟨_, ιP⟩, ⟨_, b3⟩⟩
  · rw [← Matrix.mul_assoc, ha, Matrix.smul_mul, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · apply smul_cancel (mul_mem (pow_mem hD.nzd δ.c) (τ.isUnit.pow δ.c).mem_nonZeroDivisors)
    have := congrArg (· * (δ.P.map (ιH hD) * δ.γ.val)) ιP
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (δ.Q.map _), ιQP, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul] at this
    rw [← ιH_eq hD, Units.val_mul, this, scalarUnit_mul_val, ιH_eq, δ.lat, Matrix.smul_mul, smul_smul, Units.val_mul,
      hL, Matrix.mul_assoc, Units.val_pow_eq_pow_val, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  · simpa [P'] using FB_le_FB_of_le (le_max_left _ _) (c1 j i)
  · simpa using FB_le_FB_of_le (le_max_left _ _) (b1 i j)
end
end BreuilKisin.DeformedFamilies
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Ab Ideal

namespace BreuilKisin.DeformedFamilies
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem galois_coefficient (g : Γ p) (a : A) : gB A g (aB A a) = aB A a := by
  simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]
theorem frobenius_coefficient_eq (a : A) : fB (p := p) A (aB A a) = aB A a := by
  simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mφ]
theorem matrix_map_coefficient_map_galois (g : Γ p) (a : Matrix (Fin n) (Fin n) A) : (a.map (aB A)).map (gB A g) = a.map (aB A) :=
  Matrix.ext fun _ _ => galois_coefficient g _
theorem matrix_map_coefficient_map_frobenius (a : Matrix (Fin n) (Fin n) A) : (a.map (aB (p := p) A)).map (fB A) = a.map (aB A) :=
  Matrix.ext fun _ _ => frobenius_coefficient_eq _
theorem matrix_map_galois_map_frobenius_comm (g : Γ p) (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    (X.map (gB A g)).map (fB A) = (X.map (fB A)).map (gB A g) :=
  Matrix.ext fun _ _ => (σB_φB g _).symm
theorem map_gι (hD : T.DeRhamRingEmbedding p A) (g : Γ p) (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    (X.map (gB A g)).map (ιH hD) = (X.map (ιH hD)).map (gD A g) :=
  Matrix.ext fun _ _ => by simpa only [Matrix.map_apply, ιH_eq] using hD.iota_σ g _
theorem left_cancel (hA : Coef p A) (δ : Dat lam o) {X Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (h : δ.P * X = δ.P * Y) : X = Y := by
  apply smul_cancel (pow_mem (max A hA).t_nzd δ.c)
  have := congrArg (δ.Q * ·) h
  simpa only [← Matrix.mul_assoc, δ.datumQ_mul_datumP_eq_t_pow_smul_one (max A hA), Matrix.smul_mul, Matrix.one_mul] using this
theorem g_smul_one (hA : Coef p A) (g : Γ p) (c : ℕ) :
    (tB p A ^ c • (1 : Matrix (Fin n) (Fin n) _)).map (gB A g) =
      (aB A (cyclotomicCharacterUnits₃ A g) ^ c * tB p A ^ c) • 1 := by
  rw [map_smul_one, map_pow, σ_t (coord A hA) (max A hA), Matrix.map_one _ (map_zero _) (map_one _),
    mul_pow]; rfl

section
variable (hA : Coef p A) (δ : Dat lam o) {g : Γ p} {r : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
  {ρ : Matrix (Fin n) (Fin n) A} (h : ρ.map (aB A) * δ.P.map (gB A g) = δ.P * r)
include hA h
theorem r_A0 : r * δ.A0.val.map (gB A g) = δ.A0.val * r.map (fB A) := by
  apply left_cancel hA δ
  have := congrArg (·.map (fB A)) h
  simp only [Matrix.map_mul, matrix_map_coefficient_map_frobenius, matrix_map_galois_map_frobenius_comm, δ.phi] at this
  rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, this, Matrix.mul_assoc]
theorem r_Q : r * δ.Q.map (gB A g) = aB (p := p) A (cyclotomicCharacterUnits₃ A g) ^ δ.c • (δ.Q * ρ.map (aB A)) := by
  apply left_cancel hA δ
  rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Matrix.map_mul, δ.PQ, g_smul_one hA, Matrix.mul_smul,
    Matrix.mul_smul, ← Matrix.mul_assoc, δ.PQ, Matrix.smul_mul, smul_smul]
  simp
theorem t_r : tB p A ^ δ.c • r = δ.Q * ρ.map (aB A) * δ.P.map (gB A g) := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, δ.datumQ_mul_datumP_eq_t_pow_smul_one (max A hA), Matrix.smul_mul, Matrix.one_mul]
end

theorem aB_mem_FB_zero (a : A) : aB A a ∈ FB p A 0 := ⟨algebraMap _ _ (aR p A a), by simp [rB]⟩

theorem gal_out (hA : Coef p A) (hR : T.CoefficientPeriodRingProperties p A) (δ : Dat lam o) : ∃ s₀ : ℤ, ∀ s ≥ s₀,
    ∀ δ' u w Q' e, Out hA δ δ' s u w Q' e → ∀ (g : Γ p) (r : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
      (ρ : GL (Fin n) A), ρ.val.map (aB A) * δ.P.map (gB A g) = δ.P * r →
      r * u.val.map (gB A g) = u.val * r →
      r.map (iota p A) * w.val.map (gD A g) = w.val * r.map (iota p A) →
      ∃ ρ' : GL (Fin n) A, ρ'.val.map (aB A) * δ'.P.map (gB A g) = δ'.P * r ∧
        ∀ i j, (p : A) ∣ (ρ'.val - ρ.val) i j := by
  have hM := max A hA
  have hD := drs A hA
  let S := ab2 hA hR
  obtain ⟨c3, h3⟩ := eig (n := n) hA δ.c
  obtain ⟨c4, h4⟩ := S.tdiv δ.c
  obtain ⟨bP, hP⟩ := S.exists_matrix_filtration_level δ.P
  obtain ⟨bQ, hQ⟩ := S.exists_matrix_filtration_level δ.Q
  refine ⟨Max.max (c3 - bP) (Max.max (c3 - bQ) (Max.max (c3 + c4 - bP - bQ) 0)),
    fun s hs δ' u w Q' e O g r ρ h hu hw => ?_⟩
  rw [← ιH_eq hD] at hw
  have hρ : S.HasEntriesInFiltration 0 (ρ.val.map (aB A)) := fun i j => aB_mem_FB_zero _
  have gM : ∀ a (X : Matrix (Fin n) (Fin n) _), S.HasEntriesInFiltration a X → S.HasEntriesInFiltration a (X.map (gB A g)) := fun a X hX i j => map_mem_FB_of_mem_FB _ (hX i j)
  have hr : S.HasEntriesInFiltration (bQ + 0 + bP - c4) r := fun i j => h4 _ _ (by
    have := S.mul (S.mul hQ hρ) (gM _ _ hP) i j
    rwa [← t_r hA δ h] at this)
  obtain ⟨L1, l1⟩ := O.L1
  obtain ⟨L2, l2⟩ := O.L2
  obtain ⟨τ, hτ⟩ := hD.iota_t.symm
  rw [← ιH_eq hD] at hτ
  obtain ⟨v, hv⟩ := (associated_gD_xiD (coord A hA) hM hD g).symm
  let χ : (BmaxPlusWithCoefficients p A)ˣ := Units.map (aB A).toMonoidHom (cyclotomicCharacterUnits₃ A g)
  have hχ : aB A (cyclotomicCharacterUnits₃ A g) = χ.val := rfl
  have rQ := r_Q hA δ h
  have ιX : (δ'.P * r * Q'.map (gB A g)).map (ιH hD) = xiD p A ^ δ.c •
      ((τ⁻¹.val ^ δ.c * v.val ^ δ.c) • (L1 * (ρ.val.map (aB A)).map (ιH hD) * L2.map (gD A g))) := by
    apply smul_cancel (mul_mem (pow_mem hD.nzd δ.c)
      ((τ.isUnit.pow δ.c).mul ((χ.isUnit.map (ιH hD)).pow δ.c)).mem_nonZeroDivisors)
    have e1 := congrArg (·.map (gD A g)) l2
    simp only [Matrix.map_mul, map_smul_one, map_pow, ← hv, ← map_gι hD] at e1
    have e2 := congrArg (·.map (ιH hD)) rQ
    simp only [Matrix.map_mul, map_smul_one, map_pow, hχ] at e2
    have e3 : (δ.Q.map (gB A g)).map (ιH hD) * (δ.P.map (gB A g)).map (ιH hD) =
        (xiD p A ^ δ.c * (τ.val ^ δ.c * ιH hD χ ^ δ.c)) • 1 := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, δ.datumQ_mul_datumP_eq_t_pow_smul_one hM, g_smul_one hA, map_smul_one,
        Matrix.map_one _ (map_zero _) (map_one _), map_mul, map_pow, map_pow, ← hτ, hχ]
      congr 1; ring
    have e4 : w.val.map (gD A g) * w⁻¹.val.map (gD A g) = 1 := by
      rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    have e5 : δ'.P.map (ιH hD) * w.val * (r.map (ιH hD) * (δ.Q.map (gB A g)).map (ιH hD)) *
        ((δ.P.map (gB A g)).map (ιH hD) * w⁻¹.val.map (gD A g) * (Q'.map (gB A g)).map (ιH hD)) =
        (xiD p A ^ δ.c * (τ.val ^ δ.c * ιH hD χ ^ δ.c)) • (δ'.P * r * Q'.map (gB A g)).map (ιH hD) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc ((δ.Q.map (gB A g)).map _), e3, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.map_mul]
      rw [← Matrix.mul_assoc w.val, ← hw, Matrix.mul_assoc, ← Matrix.mul_assoc (w.val.map _), e4,
        Matrix.one_mul]
    rw [← e5, e1, e2, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, l1]
    simp only [Matrix.smul_mul, smul_smul]
    congr 1
    have : τ.val ^ δ.c * τ⁻¹.val ^ δ.c = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    linear_combination -(xiD p A ^ δ.c * xiD p A ^ δ.c * ιH hD χ ^ δ.c * v.val ^ δ.c) * this
  obtain ⟨a, ha⟩ := h3 (δ'.P * r * Q'.map (gB A g)) _ ((cyclotomicCharacterUnits₃ A g).val ^ δ.c • ρ.val) (by
      have e1 := congrArg (·.map (gB A g)) O.φQ
      simp only [Matrix.map_mul, map_smul_one, map_pow, map_natCast, O.A0, Units.val_mul] at e1
      rw [Matrix.map_mul, Matrix.map_mul, δ'.phi, matrix_map_galois_map_frobenius_comm, ← Matrix.mul_smul, ← e1, O.A0, Units.val_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc r, hu, ← Matrix.mul_assoc δ.A0.val, ← r_A0 hA δ h]
      simp only [Matrix.mul_assoc]) ιX (by
    have : δ'.P * r * Q'.map (gB A g) - tB p A ^ δ.c • ((cyclotomicCharacterUnits₃ A g).val ^ δ.c • ρ.val).map (aB A) =
        (δ'.P - δ.P) * (δ.Q * ((cyclotomicCharacterUnits₃ A g).val ^ δ.c • ρ.val).map (aB A)) +
        ρ.val.map (aB A) * (δ.P.map (gB A g) * (Q' - δ.Q).map (gB A g)) +
        (δ'.P - δ.P) * (r * (Q' - δ.Q).map (gB A g)) := by
      have e1 : tB p A ^ δ.c • ((cyclotomicCharacterUnits₃ A g).val ^ δ.c • ρ.val).map (aB A) =
          δ.P * (r * δ.Q.map (gB A g)) := by
        rw [rQ, Matrix.mul_smul, ← Matrix.mul_assoc, δ.PQ, map_smul_one, map_pow, smul_comm]; simp
      rw [e1, ← Matrix.mul_assoc (ρ.val.map _), h, map_smul_one, map_pow, Matrix.mul_smul, ← rQ,
        Matrix.map_sub _ (map_sub _)]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [this]
    have z1 : S.HasEntriesInFiltration s (δ'.P - δ.P) := O.P
    have z2 := gM s _ O.Q
    exact S.add (S.add (S.mono (S.mul z1 (S.mul hQ (b := 0) fun i j => aB_mem_FB_zero _)) (by omega))
      (S.mono (S.mul hρ (S.mul (gM _ _ hP) z2)) (by omega))) (S.mono (S.mul z1 (S.mul hr z2)) (by omega)))
  let Y := ρ.val + (p : A) • ((cyclotomicCharacterUnits₃ A g)⁻¹.val ^ δ.c • a)
  have hY : (cyclotomicCharacterUnits₃ A g).val ^ δ.c • ρ.val + (p : A) • a = (cyclotomicCharacterUnits₃ A g).val ^ δ.c • Y := by
    simp only [Y, smul_add, smul_smul]
    rw [mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  obtain ⟨Y', hY'⟩ := unit_near hA.2 (Y := Y) ρ.isUnit fun i j => by simp [Y]
  refine ⟨Y' * e⁻¹, ?_, fun i j => ?_⟩
  · have e1 := congrArg (·.map (gB A g))
      (mul_comm_of_smul (pow_mem hM.t_nzd δ.c) (X := δ'.P) (Y := Q' * e⁻¹.val.map (aB A)) (by
        rw [← Matrix.mul_assoc, O.PQ, Matrix.smul_mul, ← Matrix.map_mul, Units.mul_inv,
          Matrix.map_one _ (map_zero _) (map_one _)]))
    simp only [Matrix.map_mul, matrix_map_coefficient_map_galois, g_smul_one hA] at e1
    have e2 := congrArg (· * e⁻¹.val.map (aB A) * δ'.P.map (gB A g)) ha
    simp only [hY, map_smul_one, map_pow, Matrix.smul_mul, smul_smul] at e2
    rw [Matrix.mul_assoc (δ'.P * r), Matrix.mul_assoc (δ'.P * r), e1, Matrix.mul_smul, Matrix.mul_one,
      mul_comm] at e2
    rw [Units.val_mul, hY', Matrix.map_mul]
    exact (smul_cancel (mul_mem (pow_mem hM.t_nzd _) (χ.isUnit.pow _).mem_nonZeroDivisors) e2).symm
  · have : (Y' * e⁻¹).val - ρ.val = (p : A) • ((cyclotomicCharacterUnits₃ A g)⁻¹.val ^ δ.c • a) -
        Y'.val * e⁻¹.val * (e.val - 1) := by
      rw [Matrix.mul_sub, Units.inv_mul_cancel_right, hY', Units.val_mul, hY']
      simp only [Y, Matrix.mul_one]; abel
    rw [this, Matrix.sub_apply, Matrix.mul_apply]
    exact dvd_sub (Dvd.intro _ rfl) (Finset.dvd_sum fun k _ => (O.e1 k j).mul_left _)
end
end BreuilKisin.DeformedFamilies
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Ab Ideal

namespace BreuilKisin.DeformedFamilies
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem exists_eq_one_add_smul_mul_of_near (hA : Coef p A) (δ : Dat lam o) : ∃ s : ℤ, ∀ δ' : Dat lam o, δ'.A0 = δ.A0 →
    δ'.γ = δ.γ → (∀ i j, (δ'.P - δ.P) i j ∈ FB p A s) →
    ∃ c : Matrix (Fin n) (Fin n) A, δ'.P = (1 + (p : A) • c).map (aB A) * δ.P := by
  have hM := max A hA
  have hD := drs A hA
  obtain ⟨c3, h3⟩ := eig (n := n) hA δ.c
  choose b hb using fun x : Fin n × Fin n => exists_mem_FB (δ.Q x.1 x.2)
  obtain ⟨b0, hb0⟩ := (Set.finite_range b).bddBelow
  refine ⟨c3 - b0, fun δ' h1 h2 h => ?_⟩
  obtain ⟨u, hu⟩ := hD.iota_t.symm
  obtain ⟨a, ha⟩ := h3 (δ'.P * δ.Q) (u.val ^ δ.c • (δ'.M.val * δ.M⁻¹.val)) 1 (by
      rw [Matrix.map_mul, δ'.phi, h1, Matrix.mul_assoc, δ.mul_map_frobenius_eq_p_pow_smul hM, Matrix.mul_smul]) (by
      rw [Matrix.map_mul, δ'.lat' hD, h2, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Del lam o), δ.mul_map_deRham_eq_t_pow_smul_for_lattice hD, Matrix.mul_smul, smul_smul, ← mul_pow, hu, ιH_eq])
    (fun i j => by
      rw [Matrix.map_one _ (map_zero _) (map_one _), ← δ.PQ, ← Matrix.sub_mul, Matrix.mul_apply]
      exact sum_mem fun l _ => FB_le_FB_of_le (by have := hb0 ⟨(l, j), rfl⟩; omega)
        (mul_mem_scaledAmaxLattice (h i l) (hb (l, j))))
  refine ⟨a, smul_cancel (pow_mem hM.t_nzd δ.c) ?_⟩
  rw [← Matrix.smul_mul, ← ha, Matrix.mul_assoc, δ.datumQ_mul_datumP_eq_t_pow_smul_one hM, Matrix.mul_smul, Matrix.mul_one]

theorem baseChange_coefficient {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') (a : A) :
    (mx x).B (aB A a) = aB A' (x a) := by simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mx]

theorem act_over {δ : Dat lam o} {H r ρ} (h : Act δ H r ρ) {A' : Type} [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') {o' : OE E →ₐ[ℤ_[p]] A'} {δ' : Dat lam o'} (e : Over x δ δ') :
    Act δ' H (fun g => Matrix.GeneralLinearGroup.map (mx x).B (r g)) (psh x.toRingHom ρ) := fun g hg => by
  have := congrArg (·.map (mx x).B) (h g hg)
  simp only [Matrix.map_mul] at this
  rw [e.1]
  refine Eq.trans ?_ this
  congr 1
  · ext i j; exact (baseChange_coefficient x _).symm
  · ext i j; exact (coeffMap_galois_comm x g _).symm

theorem r_one (hA : Coef p A) {δ : Dat lam o} {H N r ρ} (h : Act δ H r ρ) (hN : GalOn δ N ρ)
    (le : N ≤ H) {g} (hg : g ∈ N) : r g = 1 :=
  Units.ext (left_cancel hA δ (by rw [← h g (le hg), hN.inv g hg]; simp))

theorem cocycle_mul_of_Act (hA : Coef p A) {δ : Dat lam o} {H r ρ} (h : Act δ H r ρ) (hρ : Hom H ρ) {a b}
    (ha : a ∈ H) (hb : b ∈ H) : (r (a * b)).val = (r a).val * (r b).val.map (gB A a) := by
  apply left_cancel hA δ
  rw [← h _ (mul_mem ha hb), ← Matrix.mul_assoc, ← h a ha, Matrix.mul_assoc, ← Matrix.map_mul, ← h b hb,
    Matrix.map_mul, matrix_map_coefficient_map_galois, hρ a ha b hb, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
  congr 2; ext i j; exact σB_mul a b _

theorem hom_of (hA : Coef p A) {δ : Dat lam o} {H r ρ} (h : Act δ H r ρ)
    (hr : ∀ a ∈ H, ∀ b ∈ H, (r (a * b)).val = (r a).val * (r b).val.map (gB A a)) : Hom H ρ :=
  fun a ha b hb => Units.ext (δ.galois_matrix_unique₂ (coord A hA) (max A hA) (a * b) (by
    rw [h _ (mul_mem ha hb), hr a ha b hb, ← Matrix.mul_assoc, ← h a ha, Matrix.mul_assoc,
      ← Matrix.map_mul, ← h b hb, Matrix.map_mul, matrix_map_coefficient_map_galois, Units.val_mul, Matrix.map_mul,
      Matrix.mul_assoc]
    congr 2; ext i j; exact (σB_mul a b _).symm))

theorem hom_psh {A' : Type} [CommRing A'] (f : A →+* A') {H} {ρ : Γ p → GL (Fin n) A} (h : Hom H ρ) :
    ∀ a ∈ H, ∀ b ∈ H, psh f ρ (a * b) = psh f ρ a * psh f ρ b := fun a ha b hb => by
  simp only [psh, h a ha b hb, map_mul]

variable (p) in
def Fam' : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n : ℕ) (H : Subgroup (Γ p)) ρ
  (x : Pt E n H ρ), IsOpen (H : Set (Γ p)) → ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A]
    (o : OE E →ₐ[ℤ_[p]] A), Coef p A → ∃ κ m : ℕ, ∀ η₁ η₂, Eqv x o η₁ η₂ → (∀ i j, IsPowMultipleOfAmax p A m (η₁ i j)) →
    (∀ i j, IsSmallInDeRham p A κ m (η₂ i j)) → ∃ (δ' : Dat x.lam o) (ρ' : Γ p → GL (Fin n) A),
      IsDatumDeformation₂ x η₁ η₂ δ' ∧ Act δ' H (fun g => Matrix.GeneralLinearGroup.map (mx o).B (x.r g)) ρ' ∧
      Hom H ρ' ∧ GalOn δ' x.N ρ' ∧ (∀ g ∈ H, ∀ i j, (p : A) ∣ (ρ' g).val i j - o ((ρ g).val i j)) ∧
      ∀ y : A →ₐ[ℤ_[p]] OE E, y.comp o = AlgHom.id _ _ → η₁.map (mx y).B = 0 → η₂.map (xD y) = 0 →
        ∃ c : Matrix (Fin n) (Fin n) (OE E), δ'.P.map (mx y).B = (1 + (p : OE E) • c).map (aB _) * x.δ.P

theorem fam' (hR : T.PeriodRingPropertiesAll p) : Fam' p := by
  classical
  intro E _ n H ρ x hH A _ _ o hA
  have hO : Coef p (OE E) := (nat.fin E inferInstance).1
  have L5 := l5 coord max drs fs nat (deRham_component_decomposition (p := p))
  obtain ⟨δ, ov, hg⟩ := (L5 _ E n x.lam _ x.δ hO).map A o o hA rfl
  have gN := hg _ _ x.gal
  have act := act_over x.act o ov
  have hom := hom_psh o.toRingHom x.hom
  obtain ⟨s1, h1⟩ := gal_out hA (hR A hA) δ
  obtain ⟨s2, h2⟩ := exists_eq_one_add_smul_mul_of_near hO x.δ
  obtain ⟨m, hm⟩ := deform hA (hR A hA) δ (Max.max s1 s2)
  refine ⟨δ.c + 1, m, fun η₁ η₂ eq a1 a2 => ?_⟩
  have r1 : ∀ g ∈ x.N, x.r g = 1 := fun g hg => r_one hO x.act x.gal x.le hg
  have f1 : ∀ g ∈ x.N, η₁.map (gB A g) = η₁ := fun g hg => by
    simpa [r1 g hg] using eq.e1 g (x.le hg)
  have f2 : ∀ g ∈ x.N, η₂.map (gD A g) = η₂ := fun g hg => by
    have := eq.e2 g (x.le hg)
    rw [r1 g hg, rD', ← ιH_eq (drs _ hO)] at this
    simpa using this
  obtain ⟨δ', u, w, Q', e, hu, hw, O⟩ := hm η₁ η₂ a1 a2 (fun i j => by
    obtain ⟨U, u1, u2⟩ := exists_open_and (smoothM _ _ δ.sm) ⟨x.N, x.gal.op, f1⟩
    refine ⟨U, u1, fun g hg => ?_⟩
    have : ((1 + η₁) * δ.A0.val).map (gB A g) = (1 + η₁) * δ.A0.val := by
      rw [Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
        (u2 g hg).1, (u2 g hg).2]
    exact congrFun (congrFun this i) j)
  have ex : ∀ g, ∃ ρ' : GL (Fin n) A, g ∈ H → ρ'.val.map (aB A) * δ'.P.map (gB A g) =
      δ'.P * (x.r g).val.map (mx o).B ∧ ∀ i j, (p : A) ∣ (ρ'.val - (psh o.toRingHom ρ g).val) i j :=
    fun g => by
    by_cases hg : g ∈ H
    · obtain ⟨ρ', h'⟩ := h1 _ (le_max_left _ _) δ' u w Q' e O g _ _ (act g hg) (by
        change (x.r g).val.map (mx o).B * _ = _ * (x.r g).val.map (mx o).B
        rw [hu, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_add,
          Matrix.add_mul, eq.e1 g hg, Matrix.mul_one, Matrix.one_mul]) (by
        have : (Matrix.GeneralLinearGroup.map (mx o).B (x.r g)).val.map (iota p A) =
            (rD' (x.r g)).map (xD o) := Matrix.ext fun i j => nat.iota_x _ _ o hO hA _
        rw [this, hw, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.mul_add, Matrix.add_mul, eq.e2 g hg, Matrix.mul_one, Matrix.one_mul])
      exact ⟨ρ', fun _ => h'⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose ρ' hρ' using ex
  have act' : Act δ' H (fun g => Matrix.GeneralLinearGroup.map (mx o).B (x.r g)) ρ' :=
    fun g hg => (hρ' g hg).1
  have hom' : Hom H ρ' := hom_of hA act' fun a ha b hb => cocycle_mul_of_Act hA act hom ha hb
  have inv' : ∀ g ∈ x.N, (ρ' g).val.map (aB A) * δ'.P.map (gB A g) = δ'.P := fun g hg => by
    simpa [r1 g hg] using act' g (x.le hg)
  have fγ : ∀ g ∈ x.N, δ'.γ.val.map (gD A g) = δ'.γ.val := fun g hg => by
    rw [O.γ, Units.val_mul, hw, Matrix.map_mul, Matrix.map_add _ (map_add _),
      Matrix.map_one _ (map_zero _) (map_one _), f2 g hg, gN.fixγ g hg]
  refine ⟨δ', ρ', ⟨by rw [O.A0, Units.val_mul, hu, ov.2.1], by rw [O.γ, Units.val_mul, hw, ov.2.2]⟩,
    act', hom', ⟨x.gal.op, fun a ha b hb => hom' a (x.le ha) b (x.le hb), fun g hg i j => ?_,
      fun k => ?_, inv', fγ, x.gal.fixE⟩, fun g hg => (hρ' g hg).2, fun y hy y1 y2 => ?_⟩
  · simpa using dvd_add ((hρ' g (x.le hg)).2 i j) (gN.one g hg i j)
  · obtain ⟨U, u0, hU⟩ := δ'.gal_ex (coord A hA) (max A hA) (drs A hA) (fs A hA) deRham_component_decomposition
      (fun i j => ⟨x.N, x.gal.op, fun g hg => congrFun (congrFun (fγ g hg) i) j⟩) k
    refine ⟨U, u0, fun g hg hg' => ?_⟩
    obtain ⟨r, h1, h2⟩ := (hU g hg).2
    rwa [δ'.galois_matrix_unique₂ (coord A hA) (max A hA) g ((inv' g hg').trans h2.symm)]
  · obtain ⟨δy, oy, -⟩ := (L5 _ E n x.lam _ δ' hA).map _ y _ hO hy
    have kB : ∀ X : Matrix (Fin n) (Fin n) _, (X.map (mx o).B).map (mx y).B = X := fun X =>
      Matrix.ext fun i j => by simp only [Matrix.map_apply, mx_B_mx_B_eq_comp, hy, coeffMap_id_apply]
    have kD : ∀ X : Matrix (Fin n) (Fin n) _, (X.map (xD o)).map (xD y) = X := fun X =>
      Matrix.ext fun i j => by simp only [Matrix.map_apply, xD_xD_eq_comp, hy, xD_id_apply]
    rw [← oy.1]
    refine h2 δy (Units.ext ?_) (Units.ext ?_) fun i j => ?_
    · rw [oy.2.1, O.A0, Units.val_mul, hu, ov.2.1, Matrix.map_mul, kB, Matrix.map_add _ (map_add _), y1,
        Matrix.map_one _ (map_zero _) (map_one _), add_zero, Matrix.one_mul]
    · rw [oy.2.2, O.γ, Units.val_mul, hw, ov.2.2, Matrix.map_mul, kD, Matrix.map_add _ (map_add _), y2,
        Matrix.map_one _ (map_zero _) (map_one _), add_zero, Matrix.one_mul]
    · rw [oy.1, ← kB x.δ.P, ← ov.1, ← Matrix.map_sub _ (map_sub _)]
      exact map_mem_FB_of_mem_FB _ (FB_le_FB_of_le (le_max_right _ _) (O.P i j))
end
end BreuilKisin.DeformedFamilies
end
section

open scoped TensorProduct Matrix
open PadicHodge Ideal

namespace BreuilKisin.DeformedFamilies
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p}

theorem thick_ext {C : Type} [CommRing C] [Algebra ℤ_[p] C] {o : OE E →ₐ[ℤ_[p]] C}
    {y : C →ₐ[ℤ_[p]] OE E} (h : Thick o y) {m : ℕ} (c : Fin m → C) (hc : ∀ i, y (c i) = 0) (N : ℕ) :
    ∃ (C' : Type) (_ : CommRing C') (_ : Algebra ℤ_[p] C') (i : C →ₐ[ℤ_[p]] C') (y' : C' →ₐ[ℤ_[p]] OE E)
      (d : Fin m → C'), FF p C' ∧ y'.comp i = y ∧ (∀ k, (p : C') ^ N * d k = i (c k)) ∧
      (∀ z, y' z = 0 → IsNilpotent z) ∧ ∀ (C₁ : Type) [CommRing C₁] (q : C →+* C₁), IsUnit (p : C₁) →
        ∃ q' : C' →+* C₁, q'.comp i.toRingHom = q := by
  let L := Localization.Away (p : C)
  have hp : IsUnit (p : L) := by simpa using IsLocalization.Away.algebraMap_isUnit (S := L) (p : C)
  obtain ⟨u, hu⟩ := hp
  let d : Fin m → L := fun k => algebraMap C L (c k) * u⁻¹.val ^ N
  let S := Algebra.adjoin C (Set.range d)
  have fin : Module.Finite C S := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range d) (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨M, hM⟩ := h.nil _ (hc k)
    refine IsIntegral.of_pow M.succ_pos ?_
    simp only [d, mul_pow, ← map_pow, pow_succ, hM, zero_mul, map_zero]
    exact isIntegral_zero)
  have := h.ff.1
  have fin' : Module.Finite ℤ_[p] S := Module.Finite.trans C S
  have tf : Module.IsTorsionFree ℤ_[p] S := Module.IsTorsionFree.of_smul_eq_zero fun r z e => by
    refine or_iff_not_imp_left.2 fun hr => Subtype.ext ?_
    have e' : algebraMap ℤ_[p] L r * z.1 = 0 := by
      rw [← Algebra.smul_def]; exact congrArg Subtype.val e
    rw [PadicInt.unitCoeff_spec hr, map_mul, map_pow, map_natCast, ← hu] at e'
    exact (IsUnit.mul_right_eq_zero (((PadicInt.unitCoeff hr).isUnit.map _).mul (u.isUnit.pow _))).1 e'
  have hq : IsUnit (((OE E).val.toRingHom.comp y.toRingHom) (p : C)) := by
    rw [map_natCast]; exact Ne.isUnit (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  let Y : L →+* Qp p := IsLocalization.Away.lift (p : C) hq
  have hY : ∀ a, Y (algebraMap C L a) = y a := fun a => IsLocalization.Away.lift_eq _ hq a
  have hS : ∀ z ∈ S, Y z ∈ OE E := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem z hz => obtain ⟨k, rfl⟩ := hz; simp [d, hY, hc]
    | algebraMap r => rw [hY]; exact (y r).2
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  let y' : S →ₐ[ℤ_[p]] OE E :=
    { toRingHom := (Y.comp S.val.toRingHom).codRestrict (OE E) fun z => hS _ z.2
      commutes' := fun a => Subtype.ext ((hY (algebraMap _ _ a)).trans
        (congrArg Subtype.val (y.commutes a))) }
  refine ⟨S, inferInstance, inferInstance, IsScalarTower.toAlgHom ℤ_[p] C S, y',
    fun k => ⟨d k, Algebra.subset_adjoin ⟨k, rfl⟩⟩, ⟨fin', inferInstance⟩,
    AlgHom.ext fun a => Subtype.ext (hY a), fun k => Subtype.ext ?_, fun z hz => ?_,
    fun C₁ _ q hp => ?_⟩
  · change ((p : S) ^ N).1 * d k = algebraMap C L (c k)
    simp only [d, SubmonoidClass.coe_pow, SubringClass.coe_natCast, ← hu]
    rw [mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  · obtain ⟨⟨a, _, k, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers (p : C)) z.1
    have h0 : Y z.1 = 0 := congrArg Subtype.val hz
    have h1 : y a = 0 := Subtype.ext (by rw [← hY, ← e, map_mul, h0, zero_mul]; rfl)
    obtain ⟨M, hM⟩ := (h.nil a h1).map (algebraMap C L)
    refine ⟨M, Subtype.ext ?_⟩
    simp only [← e, map_pow, map_natCast, ← hu, mul_pow] at hM
    exact (IsUnit.mul_left_eq_zero ((u.isUnit.pow _).pow _)).1 hM
  · have hq : IsUnit (q (p : C)) := by rwa [map_natCast]
    exact ⟨(IsLocalization.Away.lift (S := L) (p : C) hq).comp S.val.toRingHom,
      RingHom.ext fun a => IsLocalization.Away.lift_eq (S := L) _ hq a⟩

theorem bdd_comp {A A₁ B B' : Type} [CommRing A] [CommRing A₁] [CommRing B] [CommRing B']
    {o : OE E →+* B} {F : A →+* B} (h : Bdd o F) (φ : B →+* B') (j : A₁ →+* A) :
    Bdd (φ.comp o) (φ.comp (F.comp j)) := by
  obtain ⟨k, b, hb⟩ := h
  refine ⟨k, fun i => φ (b i), fun a => ?_⟩
  obtain ⟨c, hc⟩ := hb (j a)
  exact ⟨c, by simp [hc]⟩
theorem bdd_fin {C : Type} [CommRing C] [Algebra ℤ_[p] C] (h : FF p C) (o : OE E →ₐ[ℤ_[p]] C) :
    Bdd o.toRingHom (RingHom.id C) := by
  have := h.1
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := C)
  refine ⟨k, s, fun a => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 (hs ▸ Submodule.mem_top (x := a))
  exact ⟨fun i => algebraMap _ _ (c i), by simp [← hc, Algebra.smul_def]⟩

variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] {m : ℕ}
abbrev aD' (A : Type) [CommRing A] [Algebra ℤ_[p] A] : A →+* BdRPlusWithCoefficients p A := (coeffAinfToBdRPlus p A).comp (aR p A)
theorem xD_aD_eq (x : A →ₐ[ℤ_[p]] A') (a : A) : xD x (aD' A a) = aD' A' (x a) := by
  simp [xD_rD_eq_rD_mx, Mor.morphism_map_coeff, mx]
theorem gD_aD_eq_self (g : Γ p) (a : A) : gD A g (aD' A a) = aD' A a := by
  simp [gD_rD_eq_rD_galois, Mor.morphism_map_coeff, mσ]
def lB (o : OE E →ₐ[ℤ_[p]] A) (s : Fin m → A) (w : Fin m → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) :
    Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A) := ∑ i, aB (p := p) A (s i) • (w i).map (mx o).B
def lD (o : OE E →ₐ[ℤ_[p]] A) (s : Fin m → A) (w : Fin m → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E))) :
    Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A) := ∑ i, aD' (p := p) A (s i) • (w i).map (xD o)
theorem lB_map (o : OE E →ₐ[ℤ_[p]] A) (s : Fin m → A) (w) (x : A →ₐ[ℤ_[p]] A') :
    (lB (n := n) o s w).map (mx x).B = lB (x.comp o) (fun i => x (s i)) w := by
  ext a b
  simp only [lB, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    baseChange_coefficient, mx_B_mx_B_eq_comp]
theorem lD_map_algHom (o : OE E →ₐ[ℤ_[p]] A) (s : Fin m → A) (w) (x : A →ₐ[ℤ_[p]] A') :
    (lD (n := n) o s w).map (xD x) = lD (x.comp o) (fun i => x (s i)) w := by
  ext a b
  simp only [lD, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    xD_aD_eq, xD_xD_eq_comp]
theorem lB_smul (o : OE E →ₐ[ℤ_[p]] A) (s : Fin m → A) (w) (k : ℕ) :
    (p : BmaxPlusWithCoefficients p A) ^ k • lB (n := n) o s w = lB o (fun i => p ^ k * s i) w := by
  simp only [lB, Finset.smul_sum, smul_smul, map_mul, map_pow, map_natCast]
theorem p_pow_smul_lD (o : OE E →ₐ[ℤ_[p]] A) (s : Fin m → A) (w) (k : ℕ) :
    (p : BdRPlusWithCoefficients p A) ^ k • lD (n := n) o s w = lD o (fun i => p ^ k * s i) w := by
  simp only [lD, Finset.smul_sum, smul_smul, map_mul, map_pow, map_natCast]

theorem small (κ M : ℕ) (w₁ : Fin m → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))
    (w₂ : Fin m → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E))) (hA : Coef p A) (o : OE E →ₐ[ℤ_[p]] A) :
    ∃ k : ℕ, ∀ s : Fin m → A, (∀ i j, IsPowMultipleOfAmax p A M (lB o (fun i => p ^ k * s i) w₁ i j)) ∧
      ∀ i j, IsSmallInDeRham p A κ M (lD o (fun i => p ^ k * s i) w₂ i j) := by
  have hD := drs A hA
  choose b hb using fun x : Fin m × Fin n × Fin n => exists_mem_FB ((mx o).B (w₁ x.1 x.2.1 x.2.2))
  choose b' hb' using fun x : Fin m × Fin n × Fin n =>
    (ab (max A hA) hD (fs A hA)).bdd κ (xD o (w₂ x.1 x.2.1 x.2.2))
  obtain ⟨b0, h0⟩ := (Set.finite_range b).bddBelow
  obtain ⟨b1, h1⟩ := (Set.finite_range b').bddBelow
  refine ⟨(M - min b0 b1).toNat, fun s => ⟨fun i j => (mem_FB_natCast_iff_SmB _ _).1 ?_, fun i j => (mem_GD_natCast_iff_SmD hD _ _ _).1 ?_⟩⟩
  · rw [lB, Matrix.sum_apply]
    refine sum_mem fun l _ => ?_
    have := mul_mem_scaledAmaxLattice (aB_mem_FB_zero (s l)) ((pU_zpow_mul_mem_FB_add_iff _ (M - min b0 b1).toNat _).2 (hb (l, i, j)))
    rw [zpow_natCast, Units.val_pow_eq_pow_val, unit_p_val_bmaxPlus] at this
    have e := h0 ⟨(l, i, j), rfl⟩
    convert FB_le_FB_of_le (a := M) (by omega) this using 1
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_pow, map_natCast]; ring
  · rw [lD, Matrix.sum_apply]
    refine sum_mem fun l _ => ?_
    have := mul_mem_deRhamLattice hD (show aD' A (s l) ∈ PrimeXiPowerSubgroup hD κ 0 from ⟨aR p A (s l), 0, by simp⟩)
      ((pV_zpow_mul_mem_GD_add_iff hD κ _ (M - min b0 b1).toNat _).2 (hb' (l, i, j)))
    rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_pV_eq_natCast] at this
    have e := h1 ⟨(l, i, j), rfl⟩
    convert GD_le_GD_of_le_of_le hD (a := M) le_rfl (by omega) this using 1
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_pow, map_natCast]; ring

theorem eqv_l [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {ρ} (x : Pt E n H ρ)
    {w₁ : Fin m → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    {w₂ : Fin m → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E))}
    (h : ∀ i, Eqv x (AlgHom.id _ _) (w₁ i) (w₂ i)) (o : OE E →ₐ[ℤ_[p]] A) (s : Fin m → A) :
    Eqv x o (lB o s w₁) (lD o s w₂) where
  e1 g hg := by
    have : (lB o s w₁).map (gB A g) = lB o s fun i => (w₁ i).map (gB _ g) := by
      ext a b
      simp only [lB, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
        map_mul, galois_coefficient, coeffMap_galois_comm]
    rw [this, lB, lB, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := (h i).e1 g hg
    rw [show (x.r g).val.map (mx (AlgHom.id ℤ_[p] (OE E))).B = (x.r g).val from
      Matrix.ext fun _ _ => coeffMap_id_apply _] at e
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, e]
  e2 g hg := by
    have : (lD o s w₂).map (gD A g) = lD o s fun i => (w₂ i).map (gD _ g) := by
      ext a b
      simp only [lD, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
        map_mul, gD_aD_eq_self, xD_gD_comm]
    rw [this, lD, lD, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := (h i).e2 g hg
    rw [show (rD' (x.r g)).map (xD (AlgHom.id ℤ_[p] (OE E))) = rD' (x.r g) from
      Matrix.ext fun _ _ => xD_id_apply _] at e
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, e]
end
end BreuilKisin.DeformedFamilies
end
section

open scoped TensorProduct Matrix
open PadicHodge Ideal

namespace BreuilKisin.DeformedFamilies
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p}

theorem like_conj {H : Subgroup (Γ p)} {x y y' : LRep p n} (h : Like H x y) (X : GL (Fin n) (Qp p))
    (e : ∀ g, y' g = X * y g * X⁻¹) : IsRepL H y' ∧ Like H x y' := by
  have k := fun (H' : Subgroup (Γ p)) (o : IsOpen (H' : Set (Γ p))) =>
    (local_admissibility_laws p).res n H' H' y y' X 1 o (fun g hg => by simpa using hg) fun g _ => by simpa using e g
  have d := (k H h.1.1.1).2.2.1 h.1
  refine ⟨d.1, d, fun γ M hM => ?_, fun H' le c => (k H' c.1.1).1 (h.2.2 H' le c)⟩
  exact (((k H h.1.1.1).2.2.2.1 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ h.1)).2 γ M).1 (by simpa using h.2.1 γ M hM)

theorem dvd_conj {A : Type} [CommRing A] (s : A) (U : GL (Fin n) A) (X Y : Matrix (Fin n) (Fin n) A)
    (h : ∀ i j, s ∣ (X - Y) i j) (hY : ∀ i j, s ∣ (Y * U.val - U.val * Y) i j) (i j) :
    s ∣ (U⁻¹.val * X * U.val - Y) i j := by
  have : U⁻¹.val * X * U.val - Y = U⁻¹.val * ((X - Y) * U.val + (Y * U.val - U.val * Y)) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel, Units.inv_mul_cancel_left,
      Matrix.mul_assoc]
  rw [this, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => (dvd_add ?_ (hY k j)).mul_left _
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => (h k l).mul_right _

variable [FiniteDimensional ℚ_[p] E]
theorem compare {H : Subgroup (Γ p)} {C : Type} [CommRing C] [Algebra ℤ_[p] C]
    {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] C} (hC : Coef p C) (y : C →ₐ[ℤ_[p]] OE E)
    (δ₀ : Dat lam (AlgHom.id ℤ_[p] (OE E))) (δ δ' : Dat lam o) (h1 : δ'.A0 = δ.A0) (h2 : δ'.γ = δ.γ)
    {r ρ ρ'} (a : Act δ H r ρ) (a' : Act δ' H r ρ') (c₀ : Matrix (Fin n) (Fin n) (OE E))
    (e : δ.P.map (mx y).B = δ₀.P) (e' : δ'.P.map (mx y).B = c₀.map (aB _) * δ₀.P) :
    ∃ (c : Matrix (Fin n) (Fin n) C) (k : ℕ), c.map y = (p : OE E) ^ k • c₀ ∧
      ∀ g ∈ H, (ρ' g).val * c = c * (ρ g).val := by
  have hO : Coef p (OE E) := (nat.fin E inferInstance).1
  obtain ⟨c, -, k, -, hc⟩ := δ.uq (coord C hC) (max C hC) (drs C hC) (fs C hC) δ' h1 h2
  refine ⟨c, k, ?_, fun g hg => δ.galois_matrix_unique₂ (coord C hC) (max C hC) g ?_⟩
  · apply Matrix.map_injective (f := aB (p := p) (OE E)) ((max _ hO).inj.comp (coord _ hO).inj)
    refine right_cancel (pow_mem (max _ hO).t_nzd _) δ₀.PQ ?_
    have := congrArg (·.map (mx y).B) hc
    simp only [Matrix.map_mul, map_smul_one, map_pow, map_natCast, e, e'] at this ⊢
    rw [Matrix.smul_mul, this]
    congr 1; ext i j; exact (baseChange_coefficient y _).symm
  · have := congrArg (·.map (gB C g)) hc
    simp only [Matrix.map_mul, map_smul_one, map_pow, map_natCast, matrix_map_coefficient_map_galois] at this
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← this, Matrix.mul_smul, a' g hg,
      Matrix.mul_assoc, a g hg, ← Matrix.smul_mul, hc, Matrix.mul_assoc]

theorem act_map {H : Subgroup (Γ p)} {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A']
    [Algebra ℤ_[p] A'] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A} {δ : Dat lam o}
    {r : Γ p → GL (Fin n) (BmaxPlusWithCoefficients p (OE E))} {ρ}
    (h : Act δ H (fun g => Matrix.GeneralLinearGroup.map (mx o).B (r g)) ρ) (x : A →ₐ[ℤ_[p]] A')
    {o' : OE E →ₐ[ℤ_[p]] A'} (ho : x.comp o = o') {δ' : Dat lam o'} (e : Over x δ δ') :
    Act δ' H (fun g => Matrix.GeneralLinearGroup.map (mx o').B (r g)) (psh x.toRingHom ρ) := by
  intro g hg
  refine (act_over h x e g hg).trans ?_
  congr 1; ext i j
  exact (mx_B_mx_B_eq_comp o x _).trans (by rw [ho]; rfl)
end
end BreuilKisin.DeformedFamilies

namespace BreuilKisin
open DeformedFamilies
variable {p : ℕ} [Fact p.Prime]
theorem loc (hR : T.PeriodRingPropertiesAll p) (hFn : T.Fn p) (hT : T.TateAlgebraProperties₃ p) (hP : T.FPt p) (hArt : T.ThickeningDeformationLifts p) : T.Loc p := by
  intro E n h H N₀ C _ _ o y ρ hE hH hN le th hom cts a1 a2
  obtain ⟨x, δ', m, a, c, w₁, w₂, η₁, η₂, dfm, eP, act, hc, eqv, l1, l2⟩ :=
    hArt E n h H N₀ C o y ρ hH hN le th hom cts a1 a2
  change _ = lB o c w₁ at l1
  change _ = lD o c w₂ at l2
  have L5 := l5 coord max drs fs nat (deRham_component_decomposition (p := p))
  have hC := (hFn C th.ff).1
  obtain ⟨hA1, -, -, uq1, ev1⟩ := hT E m hE
  obtain ⟨hA, sep, ex, -, -⟩ := hT E (m + n * n) hE
  obtain ⟨κ, M, hF⟩ := fam' hR E n H _ x hH _ (integersToTateAlgebra E m) hA1
  obtain ⟨k, hk⟩ := small κ M w₁ w₂ hA1 (integersToTateAlgebra E m)
  obtain ⟨δ1, ρ1, isFirstOrderDeformation_dual, act1, hom1, gal1, cong1, last⟩ :=
    hF _ _ (eqv_l x eqv _ _) (hk (sT E m)).1 (hk (sT E m)).2
  obtain ⟨C', _, _, i, y', d, ff, hi, hd, nil, ext⟩ := thick_ext th c hc (a + k)
  have hC' := (hFn C' ff).1
  obtain ⟨f, hf, fs'⟩ := ev1 C' (i.comp o) d hC'
  have yd : ∀ l, y' (d l) = 0 := fun l => by
    have := congrArg y' (hd l)
    rw [map_mul, map_pow, map_natCast, ← AlgHom.comp_apply y' i, hi, hc] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ fun e => (Fact.out : p.Prime).ne_zero
      (by exact_mod_cast congrArg Subtype.val e))
  obtain ⟨δf, ovf, -⟩ := (L5 _ E n _ _ δ1 hA1).map C' f _ hC' hf
  obtain ⟨δi, ovi, -⟩ := (L5 _ E n _ _ δ' hC).map C' i _ hC' rfl
  have sd : (fun l => (p : C') ^ a * f (p ^ k * sT E m l)) = fun l => i (c l) := funext fun l => by
    rw [map_mul, map_pow, map_natCast, fs', ← mul_assoc, ← pow_add, hd]
  have y0 : (y'.comp f).comp (integersToTateAlgebra E m) = AlgHom.id _ _ := by
    rw [AlgHom.comp_assoc, hf, ← AlgHom.comp_assoc, hi, th.sec]
  have z0 : (fun l => (y'.comp f) (p ^ k * sT E m l)) = fun _ => 0 := funext fun l => by
    rw [map_mul, AlgHom.comp_apply y' f (sT E m l), fs', yd, mul_zero]
  obtain ⟨c₀, hc₀⟩ := last (y'.comp f) y0 (by rw [lB_map, z0]; simp [lB]) (by rw [lD_map_algHom, z0]; simp [lD])
  obtain ⟨cc, k', hcc, tw⟩ := compare hC' y' x.δ δi δf (Units.ext (by
      have e : (lB (integersToTateAlgebra E m) (fun l => p ^ k * sT E m l) w₁).map (mx f).B = η₁.map (mx i).B := by
        apply smul_cancel (isUnit_p_bmaxPlus.pow a).mem_nonZeroDivisors
        rw [lB_map, lB_smul, sd, hf, ← lB_map, ← l1, map_smul_one, map_pow, map_natCast]
      rw [ovf.2.1, ovi.2.1, isFirstOrderDeformation_dual.A0, dfm.A0]
      simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), e, Matrix.map_one _ (map_zero _) (map_one _)]
      congr 1; ext i j; simp only [Matrix.map_apply, mx_B_mx_B_eq_comp, hf])) (Units.ext (by
      have e : (lD (integersToTateAlgebra E m) (fun l => p ^ k * sT E m l) w₂).map (xD f) = η₂.map (xD i) := by
        apply smul_cancel ((drs C' hC').p_unit.pow a).mem_nonZeroDivisors
        rw [lD_map_algHom, p_pow_smul_lD, sd, hf, ← lD_map_algHom, ← l2, map_smul_one, map_pow, map_natCast]
      rw [ovf.2.2, ovi.2.2, isFirstOrderDeformation_dual.γ, dfm.γ]
      simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), e, Matrix.map_one _ (map_zero _) (map_one _)]
      congr 1; ext i j; simp only [Matrix.map_apply, xD_xD_eq_comp, hf]))
    (act_map act i rfl ovi) (act_map act1 f hf ovf) (1 + (p : OE E) • c₀) (by
      rw [ovi.1, ← eP]; ext i j; simp only [Matrix.map_apply, mx_B_mx_B_eq_comp, hi]) (by
      rw [ovf.1, ← hc₀]; ext i j; simp only [Matrix.map_apply, mx_B_mx_B_eq_comp])
  obtain ⟨j, hj, js⟩ := ev1 _ (integersToTateAlgebra E (m + n * n)) (fun l => sT E _ (Fin.castAdd (n * n) l)) hA
  let Z : Matrix (Fin n) (Fin n) (Tate E (m + n * n)) := c₀.map (integersToTateAlgebra E _) +
    Matrix.of fun a b => sT E _ (Fin.natAdd m (finProdFinEquiv (a, b)))
  obtain ⟨U, hU⟩ := unit_near hA.2 (Y := 1 + (p : Tate E (m + n * n)) • Z) isUnit_one fun i j => by simp
  refine ⟨Tate E (m + n * n), inferInstance, inferInstance, integersToTateAlgebra E _,
    fun g => U⁻¹ * psh j.toRingHom ρ1 g * U, hA, fun a ha b hb => ?_, fun l => ?_, fun g hg => ?_,
    fun a ha => ?_, fun B C₁ _ _ φ oB q hp sj nl e => ?_⟩
  · simp only [hom_psh j.toRingHom hom1 a ha b hb, mul_assoc, mul_inv_cancel_left]
  · obtain ⟨V, v1, v2⟩ := gal1.cont l
    refine ⟨V ⊓ x.N, v1.inter x.gal.op, fun g hg _ => dvd_conj _ U _ 1 (fun a b => ?_) (by simp)⟩
    convert map_dvd j (v2 g hg.1 hg.2 a b) using 1
    · simp
    · by_cases e : a = b <;> simp [e]
  · refine dvd_conj _ U _ ((ρ g).val.map fun z => integersToTateAlgebra E _ (y z)) (fun a b => ?_) fun a b => ?_
    · convert map_dvd j (cong1 g hg a b) using 1
      · simp
      · rw [map_sub, ← AlgHom.comp_apply j (integersToTateAlgebra E m), hj]; rfl
    · rw [hU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, add_sub_add_left_eq_sub,
        Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      exact Dvd.intro _ rfl
  · obtain ⟨E', le', x', hE', hx, h0, -⟩ := sep a ha
    have hx' : (x'.comp j).comp (integersToTateAlgebra E m) = inc le' := by rw [AlgHom.comp_assoc, hj, hx]
    obtain ⟨δx, ovx, gx⟩ := (L5 _ E n _ _ δ1 hA1).map _ (x'.comp j) _ (nat.fin E' hE').1 hx'
    refine ⟨E', le', x', hE', hx, h0, like_conj (hP E E' le' n H _ x δx _ hH hE'
      (act_map act1 _ hx' ovx) (hom_psh _ hom1) (gx _ _ gal1)).2
      (Matrix.GeneralLinearGroup.map ((OE E').val.toRingHom.comp x'.toRingHom) U⁻¹) fun g => ?_⟩
    simp only [toL, psh, map_mul, map_inv, inv_inv]
    rfl
  · have hp1 : IsUnit (p : C₁) := by simpa using hp.map φ
    obtain ⟨q', hq⟩ := ext C₁ q hp1
    obtain ⟨v, hv⟩ := hp1
    have hq' : ∀ z, q' (i z) = q z := RingHom.congr_fun hq
    have e' : ∀ z, φ (oB z) = q (o z) := RingHom.congr_fun e
    choose lf hlf using sj
    let t : Fin (m + n * n) → C₁ := Fin.addCases (fun l => q' (d l)) fun l =>
      v⁻¹.val ^ (k' + 1) * q' (cc (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 -
        i (o (y' (cc (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2))))
    have yo : ∀ z, y' (i (o z)) = z := fun z => by
      rw [← AlgHom.comp_apply y' i, hi, ← AlgHom.comp_apply y o, th.sec]; rfl
    obtain ⟨F, F1, F2, F3⟩ := ex B oB (fun l => lf (t l)) hp fun l => by
      obtain ⟨M, hM⟩ : IsNilpotent (t l) := by
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · simpa [t] using (nil _ (yd l)).map q'
        · simp only [t, Fin.addCases_right]
          exact (Commute.all _ _).isNilpotent_mul_left ((nil _ (by rw [map_sub, yo, sub_self])).map q')
      exact IsNilpotent.of_pow (nl _ (by rw [map_pow, hlf, hM]))
    have F1' : ∀ z, F (integersToTateAlgebra E _ z) = oB z := RingHom.congr_fun F1
    have key : φ.comp (F.comp j.toRingHom) = q'.comp ((RingHom.id C').comp f.toRingHom) := by
      have e2 : φ.comp oB = q'.comp (i.comp o).toRingHom := RingHom.ext fun z => (e' z).trans (hq' _).symm
      refine uq1 C₁ (φ.comp oB) _ _ ⟨v, hv⟩ (RingHom.ext fun z => ?_) (RingHom.ext fun z => ?_)
        (bdd_comp F3 φ _) (e2 ▸ bdd_comp (bdd_fin ff (i.comp o)) q' _) fun l => ?_
      · exact congrArg φ ((congrArg F (AlgHom.congr_fun hj z)).trans (F1' z))
      · exact (congrArg q' (AlgHom.congr_fun hf z)).trans (RingHom.congr_fun e2 z).symm
      · change φ (F (j _)) = q' (f _)
        rw [js, F2, hlf, fs']; simp [t]
    refine ⟨F, F1, F3, fun g hg => ?_⟩
    have eU : v.val ^ k' • (Matrix.GeneralLinearGroup.map (φ.comp F) U).val = cc.map q' := by
      change _ • U.val.map _ = _
      ext a b
      have h1 := congrArg (fun z => q' (i (o z))) (congrFun (congrFun hcc a) b)
      have h2 : v.val ^ (k' + 1) * v⁻¹.val ^ (k' + 1) = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
      have h3 : q (o ((1 : Matrix (Fin n) (Fin n) (OE E)) a b)) = φ (F ((1 : Matrix (Fin n) (Fin n) (Tate E (m + n * n))) a b)) := by
        rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
      simp only [hU, Z, Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, smul_eq_mul, map_add,
        map_mul, map_pow, map_natCast, RingHom.comp_apply, Matrix.of_apply, F1', F2, hlf, e', t,
        Fin.addCases_right, Equiv.symm_apply_apply, map_sub, hq', h3, ← hv] at h1 ⊢
      linear_combination -h1 + (q' (cc a b) - q (o (y' (cc a b)))) * h2
    have t1 := congrArg (·.map q') (tw g hg)
    simp only [Matrix.map_mul, ← eU, Matrix.mul_smul, Matrix.smul_mul] at t1
    have t2 := smul_cancel (v.isUnit.pow k').mem_nonZeroDivisors t1
    simp only [psh, map_mul, map_inv]
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    refine Units.ext (Eq.trans ?_ (t2.trans ?_))
    · rw [Units.val_mul]; congr 1; ext a b; exact RingHom.congr_fun key _
    · rw [Units.val_mul]; congr 1; ext a b; exact hq' _
end BreuilKisin
end
