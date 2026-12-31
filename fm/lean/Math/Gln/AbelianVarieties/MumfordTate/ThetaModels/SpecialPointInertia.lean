import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaSectionProperties
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AdditionLaw.InertiaNeighbourhoods
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.Transport

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

open Abc.ThetaFunction Abc.ComplexTorus Bridge Filter

variable {Ω : Mat ℂ g}

theorem thetaCoordinate_append (h : Sieg Ω) (β : ThetaIndexType g) (x) : X0 Ω (Fin.append β.1 β.2) x = T Ω β (sp x) := by
  have e : sp (ch (Fin.append β.1 β.2)) = realCharacteristic β := by
    ext i <;> simp only [sp, ch, realCharacteristic, Fin.append_left, Fin.append_right] <;> rfl
  have e' : ∀ b, realSymplectic (sp b) (sp x) = RealAlternatingForm b x := fun b => (realSymplecticForm_eq_dotProduct_sub b x).symm
  rw [X0, tr, theta_eq_realTheta_split h, T, levelTranslate, ← e, e']
  congr 1
  rw [ee, expPiI]
  congr 1
  push_cast
  ring

theorem exists_thetaCoordinate_eq_mul_theta (h : Sieg Ω) (x) :
    ∃ e ≠ 0, ∀ β : ThetaIndexType g, X0 Ω (Fin.append β.1 β.2) x = e * Bridge.th Ω β (NormalizedPeriodMatrix Ω *ᵥ rc x) :=
  ⟨_, exp_ne_zero _, fun β => by rw [thetaCoordinate_append h, T_eq h, periodMatrix_eq_blockPeriodMatrix, periodMatrix_mulVec_ofReal_eq_periodPoint]; rfl⟩

theorem exists_theta_add_eight_period_eq_mul (h : Sieg Ω) (z) (l : Fin (g + g) → ℤ) :
    ∃ c ≠ 0, ∀ β, Bridge.th Ω β (z + NormalizedPeriodMatrix Ω *ᵥ zc (8 • l)) = c * Bridge.th Ω β z := by
  obtain ⟨x, rfl⟩ := h.mulVec_bijective.2 z
  obtain ⟨e, e0, he⟩ := exists_thetaCoordinate_eq_mul_theta h x
  obtain ⟨e', e1, he'⟩ := exists_thetaCoordinate_eq_mul_theta h (x + zr (8 • l))
  have u0 : ee (RealAlternatingForm (zr (8 • l)) x / 2) ≠ 0 := exp_ne_zero _
  refine ⟨e / (ee (RealAlternatingForm (zr (8 • l)) x / 2) * e'), div_ne_zero e0 (mul_ne_zero u0 e1), fun β => ?_⟩
  have := congrFun ((quasiperiodic_twist_and_thetaCoordinate (facts g) h fun b => (b, 0)).2 (Fin.append β.1 β.2) l) x
  have q : rc (x + zr (8 • l)) = rc x + zc (8 • l) := by ext; simp [rc, zr, zc]
  rw [tr, he, he', q, mulVec_add] at this
  rw [div_mul_eq_mul_div, ← this]
  field_simp

theorem thetaCoordinate_rationalPoint_algebraic (P : Pt g) (h : Sieg (per (cx P.k))) {N : ℕ} (hN : N ≠ 0) (m β) :
    P.c * X0 (per (cx P.k)) β (rr N m) ∈ Qb := by
  have n0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have e1 : rr N m + ch β = rr (4 * N) fun i => 4 * m i + N * (β i : ℕ) := by
    ext i; simp only [rr, ch, Pi.add_apply]; push_cast; field_simp
  have e2 : RealAlternatingForm (ch β) (rr N m) / 2 = ((∑ i, ∑ j, ((β i : ℕ) : ℚ) / 4 * (StandardAlternatingMatrix₂ ℚ g i j * (m j / N))) / 2 : ℚ) := by
    rw [RealAlternatingForm, ← symplecticForm_map (algebraMap ℚ ℝ)]
    simp [dotProduct, mulVec, Finset.mul_sum, ch, rr]
  rw [X0, tr, e1, e2, mul_left_comm]
  exact mem_algebraicClosure_iff'.2
    ((sm_ee _).mul (P.size _ _ (mul_ne_zero four_ne_zero hN))).1.tower_top

theorem theta_ratio_torsionPoint_algebraic (P : Pt g) (h : Sieg (per (cx P.k))) {N : ℕ} (hN : N ≠ 0) (m β β') :
    Bridge.th (per (cx P.k)) β (NormalizedPeriodMatrix (per (cx P.k)) *ᵥ rq N m)
      / Bridge.th (per (cx P.k)) β' (NormalizedPeriodMatrix (per (cx P.k)) *ᵥ rq N m) ∈ Qb := by
  obtain ⟨e, e0, he⟩ := exists_thetaCoordinate_eq_mul_theta h (rr N m)
  have := div_mem (thetaCoordinate_rationalPoint_algebraic P h hN m (Fin.append β.1 β.2)) (thetaCoordinate_rationalPoint_algebraic P h hN m (Fin.append β'.1 β'.2))
  rw [mul_div_mul_left _ _ P.c_ne, he, he, mul_div_mul_left _ _ e0] at this
  rw [rq_eq]
  exact this

theorem exists_algebraic_coeff_sum_fiber {B : Type} [Fintype B] (f : B → B) (κ : B → ℂ) (h : ∀ b, κ b ∈ Qb) :
    ∃ κ' : B → ℂ, (∀ b, κ' b ∈ Qb) ∧ ∀ G : B → ℂ, ∑ x, κ' x * G x = ∑ b, κ b * G (f b) := by
  classical
  exact ⟨_, fun x => sum_mem fun b _ => by split_ifs; exacts [h b, zero_mem _], fib f κ⟩

theorem exists_additionLaw_of_algebraic_thetaNull_ratio (h : Sieg Ω) (alg : ∀ β β', Bridge.th Ω β 0 / Bridge.th Ω β' 0 ∈ Qb) :
    ∃ (Θ : AddLaw g (ThetaIndexType g)) (c : ℂ), c ≠ 0 ∧ ∀ β z, Bridge.th Ω β z = c * Θ.θ β z := by
  classical
  obtain ⟨o, c0⟩ := th_nz h 0
  have z0 := fun β => alg β o
  have one : Bridge.th Ω o 0 / Bridge.th Ω o 0 = 1 := div_self c0
  generalize hc : Bridge.th Ω o 0 = c at c0 z0
  choose p q κ k1 k2 k3 k4 using exists_riemann_theta_relation h
  choose ν ι n1 n2 using exists_theta_pow_four_eq_sum_thetaNull_mul h
  choose ng u u1 _ u2 using even h
  choose B b1 b2 using fun i j => exists_algebraic_coeff_sum_fiber
    (fun b : ThetaIndexType g × ThetaIndexType g × ThetaIndexType g × ThetaIndexType g => (b.1, b.2.1, b.2.2.1, ng b.2.2.2))
    (fun b => κ i j b * u b.2.2.2 / (Bridge.th Ω (p i j) 0 / c * (Bridge.th Ω (q i j) 0 / c)))
    fun b => div_mem (mul_mem (k1 i j b) (u1 _)) (mul_mem (z0 _) (z0 _))
  refine ⟨{
    θ := fun β z => Bridge.th Ω β z / c
    an := fun β => (function_is_analytic h β).div_const
    o := o
    one := by rw [hc, div_self c0]
    alg := z0
    B := B
    B_alg := b1
    fe := fun i j z w => ?_
    Nu := fun β r => ∑ b, if ι β b 0 = r then ν β b * (Bridge.th Ω (ι β b 1) 0 / c *
      (Bridge.th Ω (ι β b 2) 0 / c) * (Bridge.th Ω (ι β b 3) 0 / c)) else 0
    Nu_alg := fun β r => sum_mem fun b _ => by
      split_ifs
      exacts [mul_mem (n1 β b) (mul_mem (mul_mem (z0 _) (z0 _)) (z0 _)), zero_mem _]
    null := fun β z => ?_
    imm := fun v d k => theta_map_immersion h (z := 0) (c := d) fun β => ?_ }, c, c0,
    fun β z => (mul_div_cancel₀ _ c0).symm⟩
  · have a := k2 i j
    have b := k3 i j
    rw [b2]
    calc _ = Bridge.th Ω i (z + w) * Bridge.th Ω j (z - w) * (Bridge.th Ω (p i j) 0 * Bridge.th Ω (q i j) 0)
          / (c ^ 2 * (Bridge.th Ω (p i j) 0 * Bridge.th Ω (q i j) 0)) := by field_simp
      _ = _ := by
        rw [k4]
        simp only [Finset.sum_div, Fintype.sum_prod_type (α₁ := ThetaIndexType g), zero_add, zero_sub, u2]
        iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
        field_simp
  · refine Eq.trans ?_ (fib (fun b => ι β b 0) _ fun r => Bridge.th Ω r (z + z) / c).symm
    rw [div_pow, n2, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  · have := k β
    simp only [div_eq_mul_inv] at this
    rw [fderiv_mul_const (function_is_analytic h β 0 trivial).differentiableAt, ← mul_assoc,
      ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm] at this
    exact mul_right_cancel₀ (inv_ne_zero c0) this

theorem endomorphism_pow_mulVec_torsionPoint {α : Mat ℤ (g + g)} {a : Mat ℂ g} (ha : a * NormalizedPeriodMatrix Ω = NormalizedPeriodMatrix Ω * α.map (↑)) (k N : ℕ) (m) :
    a ^ k *ᵥ NormalizedPeriodMatrix Ω *ᵥ rq N m = NormalizedPeriodMatrix Ω *ᵥ rq N (α ^ k *ᵥ m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ih, mulVec_mulVec, ha, ← mulVec_mulVec m]
    refine (mulVec_mulVec _ _ _).symm.trans ?_
    congr 1
    ext i
    generalize α ^ k *ᵥ m = v
    simp [rq, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem continuous_periodMatrix_mulVec : Continuous fun x : Fin (g + g) → ℝ => NormalizedPeriodMatrix Ω *ᵥ rc x :=
  continuous_const.matrix_mulVec (continuous_pi fun i => continuous_ofReal.comp (continuous_apply i))

theorem dense_torsionPoints (h : Sieg Ω) : Dense {z | ∃ N m, N ≠ 0 ∧ z = NormalizedPeriodMatrix Ω *ᵥ rq N m} := by
  have d : DenseRange fun (q : Fin (g + g) → ℚ) i => (q i : ℝ) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine Dense.mono ?_ (h.mulVec_bijective.2.denseRange.comp d continuous_periodMatrix_mulVec)
  rintro _ ⟨q, rfl⟩
  obtain ⟨⟨b, hb⟩, k⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose m hm using k
  have b0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨b.natAbs * b.natAbs, fun i => b * m i, by simpa using b0, ?_⟩
  show NormalizedPeriodMatrix Ω *ᵥ _ = _
  congr 1
  ext i
  have e : (m i : ℂ) = b * q i := by
    have : (m i : ℚ) = b * q i := by simpa using hm i
    exact_mod_cast this
  have e' : ((b.natAbs * b.natAbs : ℕ) : ℂ) = b * b := by
    rw [← Int.cast_natCast, Int.natAbs_mul_self, Int.cast_mul]
  have : (b : ℂ) ≠ 0 := Int.cast_ne_zero.2 b0
  simp only [rc, rq, e', Int.cast_mul, e, ofReal_ratCast]
  field_simp

theorem exists_algebraic_relation_theta_ratio_endomorphism (h : Sieg Ω) {α : Mat ℤ (g + g)} {a : Mat ℂ g} (ha : a * NormalizedPeriodMatrix Ω = NormalizedPeriodMatrix Ω * α.map (↑))
    (k : ℕ) (o i : ThetaIndexType g) (t : Fin g → ThetaIndexType g) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧
      ∀ z, Bridge.th Ω o z ≠ 0 → Bridge.th Ω o (a ^ k *ᵥ z) ≠ 0 → MvPolynomial.eval (fun s => s.elim
        (Bridge.th Ω i (a ^ k *ᵥ z) / Bridge.th Ω o (a ^ k *ᵥ z)) fun j => Bridge.th Ω (t j) z / Bridge.th Ω o z) Q = 0 := by
  have an : ∀ β z, AnalyticAt ℂ (fun z => Bridge.th Ω β (a ^ k *ᵥ z)) z := fun β z =>
    (function_is_analytic h β _ trivial).comp ((LinearMap.toContinuousLinearMap (a ^ k).mulVecLin).analyticAt z)
  obtain ⟨Q, q0, q1⟩ := Quotient.exists_relation_of_periodic (E := Fin g → ℂ) (by simp)
    (F := fun z (s : Option (Fin g)) => s.elim
      (Bridge.th Ω i (a ^ k *ᵥ z) / Bridge.th Ω o (a ^ k *ᵥ z)) fun j => Bridge.th Ω (t j) z / Bridge.th Ω o z)
    (by
      rintro (_ | j)
      exacts [Quotient.isLocalQuotient_div (an _) (an _), Quotient.isLocalQuotient_div
        (fun a => function_is_analytic h _ a trivial) fun a => function_is_analytic h _ a trivial])
    ((isCompact_Icc (a := fun _ => 0) (b := fun _ => 8)).image (continuous_periodMatrix_mulVec (Ω := Ω))) fun z => by
      obtain ⟨x, rfl⟩ := h.mulVec_bijective.2 z
      refine ⟨NormalizedPeriodMatrix Ω *ᵥ zc (8 • fun i => -⌊x i / 8⌋), ⟨fun i => x i - 8 * ⌊x i / 8⌋, ⟨fun i => ?_,
        fun i => ?_⟩, ?_⟩, fun y => ?_⟩
      · have := Int.floor_le (x i / 8); simp only; linarith
      · have := Int.lt_floor_add_one (x i / 8); simp only; linarith
      · simp only [← mulVec_add]; congr 1; ext i; simp [rc, zc, sub_eq_add_neg]
      · generalize (fun i => -⌊x i / 8⌋) = l
        have r1 : ∀ m : Fin (g + g) → ℤ, zc m = rq 1 m := fun m => by ext; simp [zc, rq]
        obtain ⟨c, c0, hc⟩ := exists_theta_add_eight_period_eq_mul h y l
        obtain ⟨d, d0, hd⟩ := exists_theta_add_eight_period_eq_mul h (a ^ k *ᵥ y) (α ^ k *ᵥ l)
        rw [← mulVec_smul, r1, ← endomorphism_pow_mulVec_torsionPoint ha, ← r1, ← mulVec_add] at hd
        simp only [hc, hd, mul_div_mul_left _ _ c0, mul_div_mul_left _ _ d0]
  refine ⟨Q, q0, fun z hz hz' => q1 z (continuousAt_pi.2 ?_)⟩
  rintro (_ | j)
  exacts [(an _ z).continuousAt.div (an _ z).continuousAt hz',
    (function_is_analytic h _ z trivial).continuousAt.div (function_is_analytic h _ z trivial).continuousAt hz]

theorem cloc_key (P : Pt g) {α : Mat ℤ (g + g)} {a : Mat ℂ g}
    (ha : a * NormalizedPeriodMatrix (per (cx P.k)) = NormalizedPeriodMatrix (per (cx P.k)) * α.map (↑)) (χ : Polynomial ℂ)
    (hχ : ∀ k, χ.coeff k ∈ Qb) (h0 : Polynomial.aeval a χ = 0) :
    ∀ᶠ π in PlaceFilter, ∀ γ : ℂ ≃ₐ[P.K] ℂ, Inert π.ι γ.toRingEquiv → ∀ N : ℕ, N ≠ 0 → ∃ U : Mat ℤ (g + g),
      U.map (Int.cast : ℤ → ZMod N) = P.X.r N γ ∧ ∀ (m : ℕ) (c : Qb), (c : ℂ) = χ.eval (m : ℂ) →
        ‖π.ι c‖ = 1 → ∀ x l : Fin (g + g) → ℤ,
          α *ᵥ (U *ᵥ x - x) = m • (U *ᵥ x - x) + (8 * N) • l → ∀ i, (N : ℤ) ∣ (U *ᵥ x - x) i := by
  have h : Sieg (per (cx P.k)) := InU.sieg ⟨_, P.sp, .refl _⟩
  have z : rq 1 (0 : Fin (g + g) → ℤ) = 0 := by ext; simp [rq]
  obtain ⟨Θ, c, c0, hc⟩ := exists_additionLaw_of_algebraic_thetaNull_ratio h fun β β' => by
    simpa [z] using theta_ratio_torsionPoint_algebraic P h one_ne_zero 0 β β'
  have hy : ∀ β z, Θ.y β z = Bridge.th (per (cx P.k)) β z / Bridge.th (per (cx P.k)) Θ.o z := fun β z => by
    rw [hc, hc, mul_div_mul_left _ _ c0]; rfl
  filter_upwards [Θ.exists_neighbourhood_sub_of_inertia, Θ.theta_eq_mul_origin_of_isNearOrigin a χ hχ h0 (dense_torsionPoints h)
    (by rintro _ ⟨N, m, n0, rfl⟩ i k; rw [hy, endomorphism_pow_mulVec_torsionPoint ha]; exact theta_ratio_torsionPoint_algebraic P h n0 _ _ _)
    fun k i t => (exists_algebraic_relation_theta_ratio_endomorphism h ha k Θ.o i t).imp fun Q q => ⟨q.1, fun z hz => by
      simp only [hy]
      exact q.2 z (hc _ _ ▸ mul_ne_zero c0 (left_ne_zero_of_mul hz))
        (hc _ _ ▸ mul_ne_zero c0 (right_ne_zero_of_mul hz))⟩] with π h1 h2 γ hγ N n0
  obtain ⟨U, u1, u2⟩ := P.conj_X0 (facts g) γ n0
  refine ⟨U, u1, fun m d d1 d2 x l hl => ?_⟩
  obtain ⟨e, e0, he⟩ := exists_thetaCoordinate_eq_mul_theta h (rr N x)
  obtain ⟨e', -, he'⟩ := exists_thetaCoordinate_eq_mul_theta h (rr N (U *ᵥ x))
  simp only [hc] at he he'
  obtain ⟨r, r0, r1, q⟩ := h1 _ hγ (NormalizedPeriodMatrix (per (cx P.k)) *ᵥ rc (rr N x))
    (NormalizedPeriodMatrix (per (cx P.k)) *ᵥ rc (rr N (U *ᵥ x))) (P.c * (e * c)) (P.c * (e' * c))
    (fun β => by simpa only [he, mul_assoc] using thetaCoordinate_rationalPoint_algebraic P h n0 x (Fin.append β.1 β.2))
    (fun β => by
      have := u2 (Fin.append β.1 β.2) x
      simp only [Pi.smul_apply, smul_eq_mul, he, he'] at this
      simp only [mul_assoc]
      exact this)
    ((th_nz h _).imp fun β k => mul_ne_zero (mul_ne_zero P.c_ne (mul_ne_zero e0 c0))
      (right_ne_zero_of_mul (hc _ _ ▸ k)))
  have e1 : rc (rr N (U *ᵥ x)) - rc (rr N x) = rq N (U *ᵥ x - x) := by
    ext; simp [rc, rr, rq, sub_div]
  rw [← mulVec_sub, e1] at q
  generalize U *ᵥ x - x = v at hl q ⊢
  have d0 : d ≠ 0 := fun k => by simp [k] at d2
  have nc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0
  have f := h2 _ r m r1 q (fun k => by
    obtain ⟨l', hl'⟩ : ∃ l' : Fin (g + g) → ℤ, α ^ k *ᵥ v = m ^ k • v + (8 * N) • l' := by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨l', ih⟩ := ih
        refine ⟨m ^ k • l + α *ᵥ l', ?_⟩
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul, mulVec_smul, hl, pow_succ]
        module
    obtain ⟨s, s0, hs⟩ := exists_theta_add_eight_period_eq_mul h (m ^ k • NormalizedPeriodMatrix (per (cx P.k)) *ᵥ rq N v) l'
    have e2 : rq N (m ^ k • v + (8 * N) • l') = m ^ k • rq N v + zc (8 • l') := by
      ext i; simp [rq, zc]; field_simp
    refine ⟨s, s0, fun i => mul_left_cancel₀ c0 ?_⟩
    rw [endomorphism_pow_mulVec_torsionPoint ha, hl', e2, mulVec_add, mulVec_smul, ← hc, hs, hc, mul_left_comm])
    (d1 ▸ fun k => d0 (Subtype.ext k)) ⟨d⁻¹, d1 ▸ rfl, by rw [map_inv₀, norm_inv, d2, inv_one]⟩
  have := (split_mem_realLattice_iff (x := rr N v - 0)).1 (th_inj h (x := sp (rr N v)) (y := sp 0)
    (c := Θ.θ Θ.o (NormalizedPeriodMatrix (per (cx P.k)) *ᵥ rq N v)) fun β => by
      have z0 : rc (0 : Fin (g + g) → ℝ) = 0 := by ext; simp [rc]
      rw [← periodMatrix_mulVec_ofReal_eq_periodPoint, ← periodMatrix_mulVec_ofReal_eq_periodPoint, z0, mulVec_zero, hc, hc, mul_left_comm, ← f, rq_eq]; rfl)
  intro i
  obtain ⟨t, ht⟩ := this i
  have nr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0
  rw [sub_zero, rr, div_eq_iff nr] at ht
  exact ⟨t, by rw [mul_comm]; exact_mod_cast ht⟩

theorem Pt.loc (P : Pt g) {α : Mat ℤ (g + g)} {a : Mat ℂ g}
    (ha : a * NormalizedPeriodMatrix (per (cx P.k)) = NormalizedPeriodMatrix (per (cx P.k)) * α.map (↑))
    (comm : ∀ N : ℕ, N ≠ 0 → ∀ γ, P.X.r N γ * α.map (↑) = α.map (↑) * P.X.r N γ) : ∃ m₀ : ℕ,
    (∀ (p : ℕ) [Fact p.Prime], m₀ < p → ∀ (ι : Qb →+* PadicAlgCl p) (γ : ℂ ≃ₐ[P.K] ℂ),
      Inert ι γ.toRingEquiv → ∀ (m : ℕ) (c : Qb), (c : ℂ) = a.charpoly.eval (m : ℂ) → ‖ι c‖ = 1 →
        ∀ (ν : ℕ) (v : Fin (g + g) → ZMod (p ^ ν)), α.map (↑) *ᵥ v = m • v →
          P.X.r (p ^ ν) γ *ᵥ v = v) ∧
    ∀ (q : ℕ) [Fact q.Prime], m₀ < q → ∀ (ι : Qb →+* PadicAlgCl q) (γ : ℂ ≃ₐ[P.K] ℂ),
      Inert ι γ.toRingEquiv → ∀ N : ℕ, N.Coprime q → P.X.r N γ = 1 := by
  have h : Sieg (per (cx P.k)) := InU.sieg ⟨_, P.sp, .refl _⟩
  have a0 : Polynomial.aeval a α.charpoly = 0 := by
    have e : ∀ f : Polynomial ℤ, Polynomial.aeval a f * NormalizedPeriodMatrix (per (cx P.k))
        = NormalizedPeriodMatrix (per (cx P.k)) * (Int.castRingHom ℂ).mapMatrix (Polynomial.aeval α f) := fun f => by
      induction f using Polynomial.induction_on with
      | C c =>
        rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, map_zsmul, map_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
      | add p q hp hq => simp only [map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
      | monomial k c ih =>
        rw [pow_succ, ← mul_assoc]
        generalize Polynomial.C c * Polynomial.X ^ k = f at ih
        rw [map_mul, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X, Matrix.mul_assoc, ha,
          ← Matrix.mul_assoc, ← ih, Matrix.mul_assoc]
        rfl
    refine Matrix.ext_iff_mulVec.2 fun z => ?_
    obtain ⟨x, rfl⟩ := h.mulVec_bijective.2 z
    rw [mulVec_mulVec, e, aeval_self_charpoly, map_zero, Matrix.mul_zero, zero_mulVec, zero_mulVec]
  obtain ⟨m₀, hm⟩ := eventually_atTop.1 (eventually_comap.1 ((cloc_key P ha _
    (charpoly_coeff_mem α.charpoly_monic a0) a.aeval_self_charpoly).and
    (cloc_key P (α := 0) (a := 0) (by
      rw [Matrix.zero_mul, Matrix.map_zero _ Int.cast_zero]; exact (Matrix.mul_zero _).symm) Polynomial.X (fun k => by
      rw [Polynomial.coeff_X]; split_ifs; exacts [one_mem _, zero_mem _]) (by simp))))
  have c8 : ∀ p : ℕ, p.Prime → 2 < p → Nat.Coprime 8 p := fun p hp h2 =>
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes Nat.prime_two hp).2 h2.ne)
  have cast : ∀ (N : ℕ) (M : Mat ℤ (g + g)) (x : Fin (g + g) → ℤ) i, (((M *ᵥ x) i : ℤ) : ZMod N)
      = (M.map (Int.cast : ℤ → ZMod N) *ᵥ fun j => (x j : ZMod N)) i := fun N M x i => by
    simp [mulVec, dotProduct]
  refine ⟨m₀ + 2, fun p hp hl ι γ hγ m c c1 c2 ν v hv => ?_, fun p hp hl ι γ hγ N hN => ?_⟩
  · have n0 : p ^ ν ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    obtain ⟨U, u1, u2⟩ := (hm p (by omega) ⟨p, ι⟩ rfl).1 γ hγ _ n0
    choose x hx using fun i => ZMod.intCast_surjective (v i)
    have e1 : (fun i => (((U *ᵥ x - x) i : ℤ) : ZMod (p ^ ν))) = P.X.r (p ^ ν) γ *ᵥ v - v := by
      ext i
      simp only [Pi.sub_apply, Int.cast_sub, cast, u1, hx]
    have e2 : α.map (↑) *ᵥ (P.X.r (p ^ ν) γ *ᵥ v - v) = m • (P.X.r (p ^ ν) γ *ᵥ v - v) := by
      rw [mulVec_sub, mulVec_mulVec, ← comm _ n0, ← mulVec_mulVec, hv, mulVec_smul, smul_sub]
    have e3 : U *ᵥ (8 • x) - 8 • x = 8 • (U *ᵥ x - x) := by rw [mulVec_smul, smul_sub]
    have u3 := u2 m c c1 c2 (8 • x)
    rw [e3] at u3
    generalize U *ᵥ x - x = d at e1 u3
    choose l hl' using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd ((α *ᵥ d) i - m * d i) (p ^ ν)).1
      (by
        rw [Int.cast_sub, cast, e1, e2, ← e1]
        simp)
    have := u3 l (by
      ext i
      clear hm u2
      simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_mul]
      linear_combination ((8 : ℕ) : ℤ) * hl' i)
    rw [← sub_eq_zero, ← e1]
    ext i
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (IsCoprime.dvd_of_dvd_mul_left
      (Nat.isCoprime_iff_coprime.2 ((c8 p hp.out (by omega)).pow_right ν).symm) ?_)
    simpa using this i
  · have n0 : N ≠ 0 := fun k => hp.out.ne_one (by simpa [k] using hN)
    obtain ⟨U, u1, u2⟩ := (hm p (by omega) ⟨p, ι⟩ rfl).2 γ hγ _ n0
    clear hm
    rw [← u1]
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (u2 (8 * N) ((8 * N : ℕ) : Qb)
      (by rw [Polynomial.eval_X]; exact map_natCast Qb.val _) (by
      show ‖ι _‖ = 1
      rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.2 ((c8 p hp.out (by omega)).mul_left hN).symm)
      (Pi.single j 1) (-(U *ᵥ Pi.single j 1 - Pi.single j 1)) (by rw [smul_neg, add_neg_cancel,
        zero_mulVec]) i)
    simpa [sub_eq_zero, Pi.single_apply, Matrix.one_apply] using this

end MumfordTateTateForms
