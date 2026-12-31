import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.QuadraticFunctions

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace B
variable {g : ℕ} {Ω Ω' : Mat ℂ g}

theorem add_key (hF : Facts g) (hR : RieRow) (hP : SupRow) (s : Sieg Ω) (s' : Sieg Ω') {a ρ ρ' : ℂ} (e : nul Ω' = a • nul Ω)
    {x y u w : Vr g} (hx : Xv Ω' x = ρ • Xv Ω u) (hy : Xv Ω' y = ρ' • Xv Ω w) (i j) :
    a ^ 2 * (X0 Ω' i (x + y) * X0 Ω' j (x - y)) = ρ ^ 2 * ρ' ^ 2 * (X0 Ω i (u + w) * X0 Ω j (u - w)) := by
  obtain ⟨δ, h1⟩ := (hP g Ω s 0).1 i
  obtain ⟨ε, h2⟩ := (hP g Ω s 0).1 j
  rw [thetaVector_zero] at h1 h2
  obtain ⟨κ, μ, R⟩ := rieCh hF hR ![i, j, i + δ + δ, j + ε + ε] ⟨i + j + δ + ε, by simp; abel⟩
  have hh : ∀ x y : Vr g, hd ![x + y, x - y, 0, 0] = ![x, x, y, y] := fun x y => by
    funext k; fin_cases k <;> simp [hd] <;> module
  have R1 := R Ω s ![u + w, u - w, 0, 0]
  have R2 := R Ω' s' ![x + y, x - y, 0, 0]
  have hx' : ∀ β, X0 Ω' β x = ρ * X0 Ω β u := congrFun hx
  have hy' : ∀ β, X0 Ω' β y = ρ' * X0 Ω β w := congrFun hy
  rw [hh] at R1 R2
  simp only [Fin.prod_univ_four, cons_val, X0_zero, e, hx', hy', Pi.smul_apply, smul_eq_mul] at R1 R2
  apply mul_right_cancel₀ (mul_ne_zero h1 h2)
  have := congrArg (ρ ^ 2 * ρ' ^ 2 * ·) R1
  simp only [Finset.mul_sum] at this
  have t := R2.trans ((Finset.sum_congr rfl fun h _ => by ring).trans this.symm)
  linear_combination t

theorem prop_iff {σ : Type} {v w : σ → ℂ} (h : ∃ i, w i ≠ 0) : (∃ a : ℂ, v = a • w) ↔ ∀ i j, v i * w j = v j * w i := by
  obtain ⟨o, ho⟩ := h
  refine ⟨?_, fun H => ⟨v o / w o, funext fun i => ?_⟩⟩
  · rintro ⟨a, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ho, H]

theorem sc_ne (hF : Facts g) (s : Sieg Ω) {x} {ρ : ℂ} {v} (h : Xv Ω x = ρ • v) : ρ ≠ 0 := fun z => by
  obtain ⟨β, hβ⟩ := exists_thetaChar_ne_zero hF s x
  exact hβ ((congrFun h β).trans (by simp [z]))

theorem tor_lin (hF : Facts g) (hR : RieRow) (hP : SupRow) (hT : TorusRow) (s : Sieg Ω) (s' : Sieg Ω') {a : ℂ} (e : nul Ω' = a • nul Ω) :
    ∃ U : Mx g ℤ, ∀ x, ∃ ρ : ℂ, Xv Ω' x = ρ • Xv Ω (qr (zq U) *ᵥ x) := by
  have a0 : a ≠ 0 := sc_ne hF s' (thetaVector_zero.trans e)
  refine lin_graph (fun x y => ∃ ρ : ℂ, Xv Ω' x = ρ • Xv Ω y) ?_ (fun x => ?_) ?_ ?_ fun l => ?_
  · have : ∀ p : Vr g × Vr g, (∃ ρ : ℂ, Xv Ω' p.1 = ρ • Xv Ω p.2) ↔ _ := fun p => prop_iff (exists_thetaChar_ne_zero hF s _)
    simp only [this, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
      (((continuous_thetaChar s' i).comp continuous_fst).mul ((continuous_thetaChar s j).comp continuous_snd))
      (((continuous_thetaChar s' j).comp continuous_fst).mul ((continuous_thetaChar s i).comp continuous_snd))
  · have t := (hT g Ω' s').2.2 (RingEquiv.refl ℂ) Ω a s rfl e
    refine ((hT g Ω s).2.1 _ ⟨Function.ne_iff.2 (exists_thetaChar_ne_zero hF s' x), fun f hf => ?_⟩).2
    obtain ⟨f', h', rfl⟩ := t ▸ hf
    exact (congrArg _ (MvPolynomial.map_id f')).trans (h'.2 x)
  · rintro x y ⟨ρ, h⟩ y'
    rw [← (hP g Ω s y').2 y]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r⁻¹ * ρ, by rw [mul_smul, ← h, hr, inv_smul_smul₀ (sc_ne hF s' hr)]⟩
    · rintro ⟨r, hr⟩
      exact ⟨ρ * r⁻¹, by rw [mul_smul, hr, inv_smul_smul₀ (sc_ne hF s hr), h]⟩
  · rintro x u y w ⟨ρ, hx⟩ ⟨ρ', hy⟩
    obtain ⟨j, hj⟩ := exists_thetaChar_ne_zero hF s' (x - y)
    refine ⟨ρ ^ 2 * ρ' ^ 2 * X0 Ω j (u - w) / (a ^ 2 * X0 Ω' j (x - y)), funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ a0) hj)]
    simp only [Xv]
    linear_combination add_key hF hR hP s s' e hx hy i j
  · obtain ⟨r, hr⟩ := ((hP g Ω' s' (zr (4 • l))).2 0).2 ⟨l, sub_zero _⟩
    exact ⟨r * a, by rw [hr, thetaVector_zero, thetaVector_zero, e, mul_smul]⟩

theorem tor_scal (hF : Facts g) (hR : RieRow) (hP : SupRow) (s : Sieg Ω) (s' : Sieg Ω') {a : ℂ} (e : nul Ω' = a • nul Ω)
    {U : Mx g ℤ} (h : ∀ x, ∃ ρ : ℂ, Xv Ω' x = ρ • Xv Ω (qr (zq U) *ᵥ x)) : IsSymplecticMatrix U ∧ ∀ β x, X0 Ω' β x = a * X0 Ω β (qr (zq U) *ᵥ x) := by
  have a0 : a ≠ 0 := sc_ne hF s' (thetaVector_zero.trans e)
  set k := qr (zq U) with hk
  have h' : ∀ x, ∃ ρ : ℂ, Xv Ω' x = (a * ρ) • Xv Ω (k *ᵥ x) := fun x =>
    (h x).imp' (a⁻¹ * ·) fun ρ h => by rwa [mul_inv_cancel_left₀ a0]
  choose ρ hρ using h'
  have r : ∀ β x, X0 Ω' β x = a * ρ x * X0 Ω β (k *ᵥ x) := fun β x => congrFun (hρ x) β
  let D : Vr g →ₗ[ℝ] Vr g →ₗ[ℝ] ℝ := toLinearMap₂' ℝ ((1 / 2 : ℝ) • (StandardAlternatingMatrix₂ ℝ g - kᵀ * StandardAlternatingMatrix₂ ℝ g * k))
  have hD : ∀ x y, D x y = RealAlternatingForm x y / 2 - RealAlternatingForm (k *ᵥ x) (k *ᵥ y) / 2 := fun x y => by
    simp only [D, toLinearMap₂'_apply', RealAlternatingForm, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, ← mulVec_mulVec, smul_eq_mul]
    rw [dotProduct_mulVec x kᵀ, vecMul_transpose]; ring
  refine (quad_one ρ D (continuous_iff_continuousAt.2 fun x => ?_) (fun x => right_ne_zero_of_mul (sc_ne hF s' (hρ x))) ?_
    (fun x y => ?_) (fun x y => ?_) fun x l => ?_).elim fun d o => ?_
  rotate_right
  · refine ⟨?_, fun β x => by rw [r, o, mul_one]⟩
    have : kᵀ * StandardAlternatingMatrix₂ ℝ g * k = StandardAlternatingMatrix₂ ℝ g := by
      have : D = 0 := LinearMap.ext₂ d
      exact (sub_eq_zero.1 ((smul_eq_zero.1 ((LinearEquiv.map_eq_zero_iff _).1 this)).resolve_left (by norm_num))).symm
    have m : (StandardAlternatingMatrix₂ ℤ g).map (Int.castRingHom ℝ) = StandardAlternatingMatrix₂ ℝ g := by
      ext i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [StandardAlternatingMatrix₂, one_apply, -Fin.natAdd_eq_addNat]
    refine map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_
    simp only [Matrix.map_mul, transpose_map, m, ← AH.ratToReal_intToRat_eq_map_intCast]
    exact this
  · obtain ⟨β, hβ⟩ := exists_thetaChar_ne_zero hF s (k *ᵥ x)
    have c : Continuous fun x => a * X0 Ω β (k *ᵥ x) := continuous_const.mul ((continuous_thetaChar s β).comp (by fun_prop))
    refine ((continuous_thetaChar s' β).continuousAt.div c.continuousAt (mul_ne_zero a0 hβ)).congr ?_
    filter_upwards [c.continuousAt.eventually_ne (mul_ne_zero a0 hβ)] with y hy
    rw [Pi.div_apply, div_eq_iff hy, r]; ring
  · obtain ⟨β, hβ⟩ := exists_thetaChar_ne_zero hF s 0
    have := r β 0
    rw [mulVec_zero, X0_zero, e, Pi.smul_apply, smul_eq_mul, ← X0_zero] at this
    exact mul_left_cancel₀ (mul_ne_zero a0 hβ) (by linear_combination -this)
  · obtain ⟨i, hi⟩ := exists_thetaChar_ne_zero hF s (k *ᵥ x + k *ᵥ y)
    obtain ⟨j, hj⟩ := exists_thetaChar_ne_zero hF s (k *ᵥ x - k *ᵥ y)
    have := add_key hF hR hP s s' e (hρ x) (hρ y) i j
    rw [r, r, mulVec_add, mulVec_sub] at this
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 a0) (mul_ne_zero hi hj)) (by linear_combination this)
  · rw [hD, hD, symplecticForm_antisymm₃ x, symplecticForm_antisymm₃ (k *ᵥ x)]; ring
  · obtain ⟨β, hβ⟩ := exists_thetaChar_ne_zero hF s (k *ᵥ x)
    have := r β (x + zr (4 • l))
    have z : k *ᵥ zr (4 • l) = zr (4 • U *ᵥ l) := by rw [hk, AH.intCast_mulVec_intVector, mulVec_smul]
    rw [mulVec_add, z, per4 hF s, per4 hF s', r, ← z, ← sub_add_cancel (RealAlternatingForm x _ / 2) (RealAlternatingForm (k *ᵥ x) (k *ᵥ zr (4 • l)) / 2), ← hD, expTwoPiI_add₂] at this
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero a0 hβ) (exp_two_pi_I_ne_zero (RealAlternatingForm (k *ᵥ x) (k *ᵥ zr (4 • l)) / 2))) (by linear_combination -this)

theorem line_der {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (v : Fin g → ℂ) :
    HasDerivAt (fun t : ℝ => f ((t : ℂ) • v)) (∑ i, pd i f 0 * v i) 0 := by
  have a : HasDerivAt (fun t : ℂ => f (t • v)) (fderiv ℂ f 0 v) ((0 : ℝ) : ℂ) := by
    have := (hf _).hasFDerivAt.comp_hasDerivAt ((0 : ℝ) : ℂ) ((hasDerivAt_id _).smul_const v)
    simpa [Function.comp_def] using this
  convert a.comp_ofReal using 1
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp [pd, mul_comm]

theorem tor_hol (hF : AH.Facts2 g) (s : Sieg Ω) (s' : Sieg Ω') {a : ℂ} (a0 : a ≠ 0) {U : Mx g ℤ}
    (h : ∀ β x, X0 Ω' β x = a * X0 Ω β (qr (zq U) *ᵥ x)) : ∃ A : Mat ℂ g, NormalizedPeriodMatrix Ω * U.map ((↑) : ℤ → ℂ) = A * NormalizedPeriodMatrix Ω' := by
  obtain ⟨y, df, f0, dt⟩ := hF.serve Ω s
  set f := fun j => AH.hth Ω (ch (y j)) with hf
  set f' := fun j => AH.hth Ω' (ch (y j)) with hf'
  have df' : ∀ j, Differentiable ℂ (f' j) := fun j => AH.holomorphicTheta_differentiable s' _
  have X : ∀ x, ∃ c : ℂ, ∀ j, f' j (NormalizedPeriodMatrix Ω' *ᵥ rc x) = c * f j ((NormalizedPeriodMatrix Ω * U.map ((↑) : ℤ → ℂ)) *ᵥ rc x) := fun x => by
    have z : rc (qr (zq U) *ᵥ x) = U.map ((↑) : ℤ → ℂ) *ᵥ rc x := by funext i; simp [rc, qr, zq, mulVec, dotProduct]
    refine ⟨?_ * (a * ?_), fun j => ?_⟩
    rotate_right
    have e1 := (AH.sec_eq s (1, ch (y j))).2 (qr (zq U) *ᵥ x)
    have e2 := (AH.sec_eq s' (1, ch (y j))).2 x
    simp only [AH.sec, one_smul, one_mul] at e1 e2
    rw [← mulVec_mulVec, ← z, mul_assoc, mul_assoc]
    exact (eq_inv_mul_iff_mul_eq₀ (exp_ne_zero _)).2 (e2.symm.trans ((h _ x).trans (congrArg _ e1)))
  have v0 : ∀ j, f' j 0 = a * f j 0 := fun j => by
    have := h (y j) 0
    rw [mulVec_zero, X0_zero, X0_zero] at this
    simpa [hf, hf', AH.hth, nul, thetaConstantWithChar] using this
  refine ⟨(AH.ThetaFrameMatrixD f)⁻¹ * AH.ThetaFrameMatrixD f', ?_⟩
  rw [Matrix.mul_assoc, ← nonsing_inv_mul_cancel_left _ (NormalizedPeriodMatrix Ω * U.map ((↑) : ℤ → ℂ)) dt.isUnit]
  congr 1
  generalize NormalizedPeriodMatrix Ω * U.map ((↑) : ℤ → ℂ) = Q at X ⊢
  ext j m
  have z : ∀ (P : Matrix (Fin g) (Fin (g + g)) ℂ) (t : ℝ), P *ᵥ rc (Pi.single m t) = (t : ℂ) • fun i => P i m := fun P t => by
    funext i; simp [rc, mulVec, dotProduct, Pi.single_apply, apply_ite, mul_comm]
  have d1 := (line_der (df' (some j)) fun i => NormalizedPeriodMatrix Ω' i m).fun_mul (line_der (df none) fun i => Q i m)
  have d2 := (line_der (df' none) fun i => NormalizedPeriodMatrix Ω' i m).fun_mul (line_der (df (some j)) fun i => Q i m)
  have := d1.unique (d2.congr_of_eventuallyEq (.of_forall fun t => by
    obtain ⟨c, hc⟩ := X (Pi.single m t)
    simp only [z] at hc
    simp only [hc]; ring))
  simp only [ofReal_zero, zero_smul, v0] at this
  simp only [mul_apply, AH.ThetaFrameMatrixD, of_apply, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, v0]
  field_simp
  linear_combination -this
end B
open B

theorem torStmt_of (hS : Stk) (hR : RieRow) (hP : SupRow) (hT : TorusRow) : TorStmt := by
  intro g Ω Ω' a s s' e
  have hF := (hS.facts g).toFacts
  obtain ⟨U, h⟩ := tor_lin hF hR hP hT s s' e
  obtain ⟨h1, h2⟩ := tor_scal hF hR hP s s' e h
  obtain ⟨A, hA⟩ := tor_hol (hS.facts g) s s' (sc_ne hF s' (thetaVector_zero.trans e)) h2
  exact ⟨U, A, h1, hA, h2⟩

end MumfordTateTateForms.LG.LevelRing
