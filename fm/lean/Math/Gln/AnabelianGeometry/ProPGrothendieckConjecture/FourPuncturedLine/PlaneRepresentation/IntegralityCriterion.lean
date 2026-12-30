import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneRepresentation.InertiaFixedRoot

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open ProPGrothendieck.AbsoluteGenusZero.N AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Polynomial
theorem tt_as (p : ℕ) [hp : Fact p.Prime] : ∃ t : PadicAlgCl p, t ^ p - t = 1 ∧ ‖t‖ ≤ 1 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (X ^ p - (X + C 1) : (PadicAlgCl p)[X]) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C, degree_X_pow]; exact_mod_cast hp.1.one_lt), degree_X_pow]
    exact_mod_cast hp.1.ne_zero)
  simp only [IsRoot.def, eval_sub, eval_pow, eval_add, eval_X, eval_C] at ht
  replace ht : t ^ p - t = 1 := by linear_combination ht
  refine ⟨t, ht, le_of_not_gt fun h => ?_⟩
  have h1 := IsUltrametricDist.norm_add_le_max 1 t
  rw [← ht, sub_add_cancel, ht, norm_pow, norm_one, max_eq_right h.le] at h1
  exact absurd (lt_self_pow₀ h hp.1.one_lt) h1.not_gt
theorem tt_crit {K : Type} [Field K] {z w : K} {β : ℕ} (x0 : z * w ≠ 0) (h : β * (z + w) = β * (1 + z * w) + 1 - z * w) (z1 : z ≠ 1) (w1 : w ≠ 1) :
    (∀ i, z - ![0, z * w, 1] i ≠ 0) ∧ ∑ i, (![(β : ℤ), 1, -1] i : ℤ) / (z - ![0, z * w, 1] i) = 0 := by
  have z0 := left_ne_zero_of_mul x0
  have a : z - z * w ≠ 0 := by rw [← mul_one_sub]; exact mul_ne_zero z0 (sub_ne_zero.2 w1.symm)
  have b := sub_ne_zero.2 z1
  have c := sub_ne_zero.2 w1.symm
  refine ⟨fun i => by fin_cases i <;> simp [z0, a, b], ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val, sub_zero, Int.cast_natCast, Int.cast_one, Int.cast_neg, ← mul_one_sub]
  field_simp
  linear_combination h
theorem tt_holds : TT := by
  rintro p hp _ β p2 ⟨x0, x1, z, w, rfl, hβ, z1, w1, nn⟩
  let c : Fin 3 → ℚ_[p] := ![0, z * w, 1]
  let e : Fin 3 → ℤ := ![β, 1, -1]
  obtain ⟨hz, sz⟩ : (∀ i, z - c i ≠ 0) ∧ ∑ i, e i / (z - c i) = 0 := tt_crit x0 hβ z1 w1
  obtain ⟨hw, sw⟩ : (∀ i, w - c i ≠ 0) ∧ ∑ i, e i / (w - c i) = 0 := by
    simpa only [mul_comm w z] using tt_crit (β := β) (mul_comm z w ▸ x0) (by linear_combination hβ) w1 z1
  have zw : z ≠ w := by rintro rfl; exact nn rfl
  obtain ⟨A, hAd⟩ : ∃ A, ∑ i, e i / (z - c i) ^ 2 = A := ⟨_, rfl⟩
  have hA : A ≠ 0 := hAd ▸ sum_div_sq_ne_zero_of_simple_zeros (N := 1) ⟨c, fun i j => by fin_cases i <;> fin_cases j <;> simp [c, -mul_eq_zero, -zero_eq_mul, x0, x0.symm, x1, x1.symm]⟩ e
    ⟨![z, w], fun i j => by fin_cases i <;> fin_cases j <;> simp [zw, zw.symm]⟩ (fun h => by simpa [e] using congrFun h 1)
    (Fin.forall_fin_two.2 ⟨⟨fun ⟨i, h⟩ => hz i (sub_eq_zero.2 h.symm), sz⟩, fun ⟨i, h⟩ => hw i (sub_eq_zero.2 h.symm), sw⟩)
  obtain ⟨i₀, -, hκ⟩ := Finset.exists_min_image Finset.univ (fun i => ‖z - c i‖) Finset.univ_nonempty
  have hκ0 := hz i₀
  generalize z - c i₀ = κ at hκ hκ0
  obtain ⟨ε, hε, ε1, ε2⟩ : ∃ ε > 0, ε ≤ ‖κ‖ ∧ ε ≤ ‖A * κ ^ 3‖ := ⟨_, lt_min (norm_pos_iff.2 hκ0) (norm_pos_iff.2 (mul_ne_zero hA (pow_ne_zero _ hκ0))), min_le_left _ _, min_le_right _ _⟩
  set φ := algebraMap ℚ_[p] (PadicAlgCl p) with hφ
  have nφ : ∀ a, ‖φ a‖ = ‖a‖ := norm_algebraMap' _
  have hpn : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast φ, nφ]
    exact Padic.norm_p_lt_one
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have z0 := left_ne_zero_of_mul x0
  have w0 := right_ne_zero_of_mul x0
  have z2 := sub_ne_zero.2 z1
  have w2 := sub_ne_zero.2 w1
  have q0 : w ^ β * (w - z * w) * (z - 1) ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ w0) (hw 1)) z2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = z ^ β * (z - z * w) * (w - 1) / (w ^ β * (w - z * w) * (z - 1)) := ⟨_, rfl⟩
  have nQ := Padic.norm_eq_zpow_neg_valuation (x := Q) (hQ ▸ div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ z0) (hz 1)) w2) q0)
  generalize -Q.valuation = D at nQ
  have D0 : D ≠ 0 := by
    rintro rfl
    rw [hQ, norm_div, zpow_zero, div_eq_one_iff_eq (norm_ne_zero_iff.2 q0)] at nQ
    exact nn nQ
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hpn).eventually_lt_const
    (mul_pos (pow_pos hε 2) (norm_pos_iff.2 hA)), eventually_ge_atTop D.natAbs] with m hm hD
  rintro F _ _ ζ u y d i n P ⟨-, tr, hζ, hc, du, dy, iu, c₀, k, E1, E2⟩ hn hP
  set ι := algebraMap (PadicAlgCl p) F with hι
  simp only [Algebra.smul_def, ← hι, map_pow] at dy iu E1 E2
  have hn0 : 0 < p ^ (m + 1) := pow_pos hp.1.pos _
  have uc : ∀ a, u - ι a ≠ 0 := fun a h => tr (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap a)
  have u0 : u ≠ 0 := by simpa using uc 0
  have u1 : u - 1 ≠ 0 := by simpa using uc 1
  have rl : ((z * w) ^ c₀) ^ 2 = (z * w) ^ β * (z * w) * ((z * w) ^ k) ^ p ^ (m + 1) := (ι.comp φ).injective (by
    have := congrArg i E1
    simp only [map_mul i, map_pow, map_sub, map_one, iu, (hc _).2] at this
    simpa only [map_pow, map_mul, RingHom.comp_apply] using tt_rel u0 u1 (uc _) E1 this E2)
  have hζF : IsPrimitiveRoot (ι ζ) (p ^ (m + 1)) := hζ.map_of_injective ι.injective
  obtain ⟨l, hl⟩ : ∃ l, l = ζ ^ p ^ m - 1 := ⟨_, rfl⟩
  have hl0 : l ≠ 0 := hl ▸ sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt (pow_pos hp.1.pos _).ne' (Nat.pow_lt_pow_right hp.1.one_lt m.lt_succ_self))
  have hl1 : (1 + l) ^ p = 1 := by rw [hl, add_sub_cancel, ← pow_mul, ← pow_succ, hζ.pow_eq_one]
  have hln := norm_lt_one_of_one_add_pow_prime_eq_one hl1
  have hlF : ι l ≠ 0 := (map_ne_zero ι).2 hl0
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (φ (2 * p ^ (m + 1) / A) * l) two_pos
  have hρA : ρ ^ 2 * φ A = 2 * (p ^ (m + 1) * l) := by
    rw [hρ, mul_right_comm, ← map_mul, div_mul_cancel₀ _ hA, map_mul, map_pow, map_natCast, map_ofNat, mul_assoc]
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    exact mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero _ hp0) hl0) (by rw [← hρA]; ring)
  have hρF : ι ρ ≠ 0 := (map_ne_zero ι).2 hρ0
  have hρε : ‖ρ‖ < ε := by
    refine lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ hm) (norm_nonneg A))
    rw [← nφ, ← norm_pow, ← norm_mul, hρA, show 2 * ((p : PadicAlgCl p) ^ (m + 1) * l) = p ^ m * ((2 * p : ℕ) * l) by push_cast; ring,
      norm_mul, norm_pow, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _) hln.le)
  have hf0 : ∏ t, (z - c t) ^ e t ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (hz t)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (φ ((∏ t, (z - c t) ^ e t) / (z * w) ^ c₀)) hn0
  have α0 : α ≠ 0 := fun h => (map_ne_zero φ).2 (div_ne_zero hf0 (pow_ne_zero _ x0)) (by rw [← hα, h, zero_pow hn0.ne'])
  have hα0 : ι α ≠ 0 := (map_ne_zero ι).2 α0
  obtain ⟨t, ht, ht1⟩ := tt_as p
  have da : ∀ (a : ℕ) b, d b = b → (d ^ a) b = b := fun a b h => by simpa using tt_iter d (map_one _) (by rwa [one_mul]) a
  have hdw : ∀ a : ℕ, (d ^ a) ((y / ι α - 1) / ι l) = (ι ζ ^ a * (y / ι α) - 1) / ι l := fun a => by
    rw [map_div₀, map_sub, map_one, map_div₀, tt_iter d (hc _).1 dy, da _ _ (hc _).1, da _ _ (hc _).1, mul_div_assoc]
  have dr : d ((u - ι (φ z)) / ι ρ) = (u - ι (φ z)) / ι ρ := by rw [map_div₀, map_sub, du, (hc _).1, (hc _).1]
  have tr' : Transcendental (PadicAlgCl p) ((u - ι (φ z)) / ι ρ) := fun h => tr (by
    have := (h.mul (isAlgebraic_algebraMap ρ)).add (isAlgebraic_algebraMap (φ z))
    rwa [div_mul_cancel₀ _ hρF, sub_add_cancel] at this)
  have main : ∀ U, P ((u - ι (φ z)) / ι ρ) U → (∃ a : ℕ, (d ^ a) ((y / ι α - 1) / ι l) ∈ U) ∧ ((y / ι α - 1) / ι l ∈ U →
      U.valuation (((y / ι α - 1) / ι l) ^ p - (y / ι α - 1) / ι l - ((u - ι (φ z)) / ι ρ) ^ 2) < 1) := fun U hU => by
    rw [hP] at hU
    have hx : (u - ι (φ z)) / ι ρ ∈ U := (U.valuation_le_one_iff _).1 (by simpa using ((hU 0).2 (by simp)).le)
    have hU' := fun c => (hU c).1
    obtain ⟨G, hG, hGx, hGe⟩ := exists_disc_expansion_prod_zpow U hU' hx (b := fun i => φ (z - c i)) (e := e) (κ := φ κ) (fun i => by rw [nφ, nφ]; exact hκ i (Finset.mem_univ _))
      (by simpa only [map_sum, map_div₀, map_intCast, map_zero] using congrArg φ sz) (by simpa only [map_sum, map_div₀, map_intCast, map_pow] using congrArg φ hAd) hρA
      (hρε.trans_le (by rwa [nφ])) (hρε.trans_le (by rwa [← map_pow, ← map_mul, nφ]))
    have h1 : (y / ι α) ^ p ^ (m + 1) = 1 - p ^ (m + 1) * ι l * G := by
      rw [div_pow, ← map_pow, hα, ← map_natCast ι, ← map_pow, ← map_mul, ← hGe, map_div₀, map_div₀, div_div_eq_mul_div, map_prod φ]
      simp only [map_zpow₀, map_pow, ← hι, mul_div_cancel₀ _ hρF, map_sub, sub_add_sub_cancel']
      congr 1
      rw [mul_comm, eq_div_of_mul_eq u1 E1]
      simp [Fin.prod_univ_three, c, e, div_eq_mul_inv]
    obtain ⟨⟨a, ha⟩, h2⟩ := kummer_to_artinSchreier_valuation U hp.1 (by rw [← map_natCast ι]; exact (map_ne_zero ι).2 hp0) hlF (valuation_algebraMap_lt_one₂ U hU' hln)
      (by simpa using congrArg ι hl1) hG ((hU' t).2 ht1) (by simpa using congrArg ι ht) hζF h1
    refine ⟨⟨a, by rwa [hdw]⟩, fun hw => ?_⟩
    have := Valuation.map_add_lt _ (h2 hw) hGx
    rwa [sub_add_sub_cancel] at this
  obtain ⟨σ, mσ, s, ms, a, g1, g2, g3, g4⟩ := tt_gal p2 hζ α0 hα (hl ▸ hρ) fun f => by
    have eQ : (α ^ 2 * φ ((z * w) ^ k)) ^ p ^ (m + 1) = φ Q := by
      rw [mul_pow, pow_right_comm, hα, ← map_pow, ← map_pow, ← map_mul, div_pow, rl, hQ]
      congr 1
      have z3 := sub_ne_zero.2 z1.symm
      simp only [Fin.prod_univ_three, c, e, Matrix.cons_val, sub_zero, zpow_natCast, zpow_one, zpow_neg, ← mul_one_sub, ← one_sub_mul, mul_pow z w β]
      field_simp
      ring
    obtain ⟨j, hj⟩ := kummer_norm_eq_zpow_of_inertia_fixes p2 hζ (mul_ne_zero (pow_ne_zero 2 α0) ((map_ne_zero φ).2 (pow_ne_zero k x0))) eQ fun τ o h => by
      rw [map_mul, map_pow, f τ o h, τ.commutes]
    rw [← nφ, ← eQ, norm_pow, hj, ← zpow_natCast, ← zpow_mul] at nQ
    have := zpow_right_injective₀ (by exact_mod_cast hp.1.pos) (by exact_mod_cast hp.1.ne_one) nQ
    have h2 := Int.natAbs_le_of_dvd_ne_zero (Dvd.intro_left j this) D0
    have := Nat.lt_pow_self (n := m + 1) hp.1.one_lt
    rw [Int.natAbs_natCast] at h2
    omega
  refine ⟨_, (y / ι α - 1) / ι l, tr', dr, ⟨l, hln, ?_⟩, ?_, fun U h => (main U h).2, σ, s, a, g1, g2, fun b h => ⟨(mem_padicInertiaSubgroup_iff σ).1 mσ b h, (mem_padicInertiaSubgroup_iff s).1 ms b h⟩, g3, ?_⟩
  · rw [hdw, Algebra.smul_def, ← hι, show ι ζ ^ p ^ m = 1 + ι l by rw [hl, map_sub, map_pow, map_one]; ring]
    field_simp
    ring
  · obtain ⟨R, r1, r2⟩ := MarkedExtensions₂.M.exists_gaussPoint tr' (NormedField.valuation (K := PadicAlgCl p)).valuationSubring
    obtain ⟨b, hb⟩ := (main R ((hP _ _).2 fun b => ⟨r1 b, r2 b⟩)).1
    refine ⟨R.comap (d ^ b : RingAut F), (hP _ _).2 fun v => ⟨?_, fun h => ?_⟩, hb⟩
    · show (d ^ b) _ ∈ R ↔ _
      rw [da _ _ (hc _).1]
      exact r1 v
    · have := r2 v h
      have o := da b ((u - ι (φ z)) / ι ρ - ι v) (by rw [map_sub, dr, (hc _).1])
      rw [NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉] at this ⊢
      exact ⟨this.1, show (d ^ b) _ ∈ R from o.symm ▸ this.2.1, show (d ^ b) _ ∈ R by rw [map_inv₀, o]; exact this.2.2⟩
  rintro j _ rfl
  obtain ⟨t1, t2, t3⟩ := g4 j _ rfl
  have cj : ∀ (γ N : RingAut F) (b : F), (γ * N * γ⁻¹) (γ b) = γ (N b) := fun γ N b => congrArg (fun v => γ (N v)) (γ.symm_apply_apply b)
  have N1 : (n σ ^ 2) u = u := by rw [sq, RingAut.mul_apply, (hn σ).1, (hn σ).1]
  have N2 : (n σ ^ 2) y = y := by rw [sq, RingAut.mul_apply, (hn σ).2.1, (hn σ).2.1]
  have N3 : ∀ b, (n σ ^ 2) (ι b) = ι ((σ ^ 2) b) := fun b => by rw [sq, RingAut.mul_apply, (hn σ).2.2, (hn σ).2.2, sq, AlgEquiv.mul_apply]
  obtain ⟨e1, e2, e3⟩ : (![1, n s * i] j * n σ ^ 2 * (![1, n s * i] j)⁻¹) u = u ∧ (![1, n s * i] j * n σ ^ 2 * (![1, n s * i] j)⁻¹) y = y ∧
      ∀ b, (![1, n s * i] j * n σ ^ 2 * (![1, n s * i] j)⁻¹) (ι b) = ι ((![1, s] j * σ ^ 2 * (![1, s] j)⁻¹) b) := by
    clear t1 t2 t3
    revert j
    refine Fin.forall_fin_two.2 ⟨by simpa using ⟨N1, N2, N3⟩, ?_⟩
    have X0 : ι (φ (z * w)) ≠ 0 := by simpa only [_root_.map_ne_zero] using x0
    have γ3 : ∀ b, (n s * i) (ι b) = ι (s b) := fun b => by rw [RingAut.mul_apply, (hc _).2, (hn s).2.2]
    have γ1 : (n s * i) (ι (φ (z * w)) * u⁻¹) = u := by
      rw [RingAut.mul_apply, map_mul i, map_inv₀, iu, (hc _).2, mul_inv, mul_inv_cancel_left₀ X0, inv_inv, (hn s).1]
    have γ2 : (n s * i) (ι (φ (z * w)) ^ k * y)⁻¹ = y := by
      rw [RingAut.mul_apply, map_inv₀ i, map_mul i, map_pow, (hc _).2, ← eq_inv_of_mul_eq_one_right E2, (hn s).2.1]
    refine ⟨?_, ?_, fun b => ?_⟩
    · have := cj (n s * i) (n σ ^ 2) (ι (φ (z * w)) * u⁻¹)
      rwa [map_mul (n σ ^ 2), map_inv₀ (n σ ^ 2), N1, N3, AlgEquiv.commutes, γ1] at this
    · have := cj (n s * i) (n σ ^ 2) (ι (φ (z * w)) ^ k * y)⁻¹
      rwa [map_inv₀ (n σ ^ 2), map_mul (n σ ^ 2), map_pow (n σ ^ 2), N2, N3, AlgEquiv.commutes, γ2] at this
    · have := cj (n s * i) (n σ ^ 2) (ι (s⁻¹ b))
      rwa [N3, γ3, γ3, show s (s⁻¹ b) = b from s.apply_symm_apply b] at this
  generalize ![1, n s * i] j * n σ ^ 2 * (![1, n s * i] j)⁻¹ = N at e1 e2 e3
  generalize ![1, s] j * σ ^ 2 * (![1, s] j)⁻¹ = τ at t1 t2 t3 e3
  refine ⟨by rw [RingAut.mul_apply, map_div₀ N, map_sub N, e1, e3, e3, t2, τ.commutes, da _ _ dr], ?_⟩
  rw [RingAut.mul_apply, map_div₀ N, map_sub N, map_div₀ N, map_one, e2, e3, e3, t3, show τ l = l by rw [hl, map_sub, map_pow, t1, map_one],
    map_div₀, map_sub, map_one, map_div₀, tt_iter d (hc _).1 dy, da _ _ (hc _).1, da _ _ (hc _).1, map_mul, map_pow, mul_div_mul_left _ _ (pow_ne_zero _ (hζF.ne_zero hn0.ne'))]
end ProPGrothendieck.FourPuncturedLine.A
