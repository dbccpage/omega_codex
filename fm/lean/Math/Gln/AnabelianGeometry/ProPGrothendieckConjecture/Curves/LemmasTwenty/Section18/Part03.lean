import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.R
open IntermediateField Polynomial ProPGrothendieck.CurveTowers.R
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)}
theorem exists_aut_moving_artinSchreier_root (ca : NonPowerTermRamifies) {τ : Qb p ≃ₐ[K] Qb p} {ω : Qb p} {d E : ℕ} {ϖ : Qb p} (ba : Ba K E ϖ) {Z : Subgroup (Qb p ≃ₐ[K] Qb p)} (z : Z.Normal) (tz : τ ∈ Z) {F₁ F₂ : IntermediateField K (Qb p)} {c : ℕ} {l N s : ℝ} {A L Y : Qb p}
    (df : FiniteDimensional K F₁) (le : F₁ ≤ F₂) (fr : Module.finrank K F₂ = Module.finrank K F₁ * d) (st : ∀ a ∈ F₂, τ a ∈ F₂ ∧ (τ a = a ↔ a ∈ F₁)) (pr : IsPrimitiveRoot ω d) (f : τ ω = ω) (nd : ¬ p ∣ d) (cd : p ^ c < d)
    (a : A ∈ F₂) (e : τ L = ω * L) (n0 : 0 < N) (g4 : N < 1 / 4) (va : ValuationAtLeast₂ A (-N)) (vb : ∀ j k, k ≤ c → j * p ^ k ≡ 1 [MOD d] → ValuationAtLeast₂ (clB τ ω d j (A - L)) 0)
    (vl : HasValuationEq L s) (l0 : 0 < l) (sl : s < -(N / p + l)) (pw : ∀ y ∈ F₂, ¬ ValuationAtLeast₂ (L / y ^ p ^ (c + 1) - 1) l) (y : Y ^ p - Y = A) :
    ∃ σ ∈ Z, (∀ a ∈ F₂, σ a = a) ∧ ‖σ Y - Y‖ = 1 := by
  have p1 := cl_p (p := p)
  have s0 : s < 0 := sl.trans (neg_lt_zero.2 (by positivity))
  obtain ⟨U, hU⟩ := IsAlgClosed.exists_root (X ^ p - (X + C (τ A - A))) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C]; simpa using hp.out.one_lt)]; simpa using hp.out.ne_zero)
  replace hU : U ^ p - U = τ A - A := by
    simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_C] at hU; linear_combination hU
  have B := fun j => chapter18_lemma1 j pr nd f (m := 1) (x := L) (by simpa)
  have b1 : ValuationAtLeast₂ (clB τ ω d 1 A - L) 0 := by simpa [B, Nat.ModEq.refl] using vb 1 0 c.zero_le (by simpa using Nat.ModEq.refl 1)
  obtain ⟨g, g1, g2⟩ := ca p K E ϖ F₁ F₂ τ d c l N ω A (clB τ ω d 1 A - L) U (clB τ ω d · A) ba df le fr st pr nd cd a
    (fun j => mul_inv_cancel_left₀ (cl_ne (hasValuationEq_natCast_zero_of_not_dvd nd)) _) l0 n0 g4 va (fun j k k1 k2 h => by
      have : ¬ 1 ≡ j [MOD d] := fun o => by
        have i := Nat.one_lt_pow (n := k) (by omega) hp.out.one_lt
        have := (Nat.pow_le_pow_right hp.out.pos k2).trans_lt cd
        exact i.ne' (Nat.ModEq.eq_of_lt_of_lt (by simpa using (o.mul_right (p ^ k)).trans h) this (i.trans this))
      simpa [B, this] using vb j k k2 h) b1 (by rwa [sub_sub_cancel]) (fun h => (cl_le h (cl_near vl b1 s0)).not_gt sl) hU
  have k : p * -(N / p) = -N := by field
  have k' : -(N / p) ≤ 0 := neg_nonpos.2 (by positivity)
  have y1 := cl_as (k ▸ va) k' y
  have y2 := cl_sub (valuation_ge_map_automorphism τ y1) y1
  have h1 := cl_df ba.2.2.1 τ (valuation_ge_map_automorphism g y1) y1 (by linarith) (by rw [← map_pow, ← map_sub, y, g1 A a]; simp)
  have h2 := cl_df ba.2.2.1 g (cl_as (k ▸ cl_sub (valuation_ge_map_automorphism τ va) va) k' hU) y2 (by linarith) (by
    refine lt_of_eq_of_lt (congrArg _ ?_) (norm_lt_one_of_valuation_ge_pos (Vg_add_pow_pow_sub y2 y1 1) (by rw [pow_one]; linarith))
    simp only [hU, ← y, map_sub, map_pow, pow_one, sub_add_cancel]; ring)
  refine ⟨g⁻¹ * τ⁻¹ * g * τ, mul_mem (z.conj_mem' _ (inv_mem tz) g) tz, fun b o => g.symm_apply_eq.2 (τ.symm_apply_eq.2 (by rw [g1 b o]; exact g1 _ (st b o).1)), ?_⟩
  rw [← cl_iso (τ * g), ← g2]
  refine norm_eq_of_norm_sub_lt_norm₃ (g2 ▸ lt_of_eq_of_lt ((norm_neg _).symm.trans (congrArg _ ?_)) ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)))
  simp; ring
variable (F : IntermediateField K (Qb p)) (i : ℕ) {δ γ l : ℝ} (d0 : 0 < δ) {x w : Qb p}
def powersUpToPrincipalUnit : Submonoid (Qb p) where
  carrier := {x | ∃ y ∈ F, ValuationAtLeast₂ (x / y ^ p ^ i - 1) δ}
  one_mem' := ⟨1, one_mem F, by simpa using cl_z δ⟩
  mul_mem' := fun ⟨y, m, u⟩ ⟨z, n, v⟩ => ⟨y * z, mul_mem m n, by
    convert cl_add (cl_add u v) (cl_mono (cl_mul u v) (le_add_of_nonneg_left d0.le)) using 1
    ring⟩
variable {F i d0}
theorem inv_mem_powersUpToPrincipalUnit (h : x ∈ powersUpToPrincipalUnit F i d0) : x⁻¹ ∈ powersUpToPrincipalUnit F i d0 := by
  obtain ⟨y, m, u⟩ := h
  have v := cl_near (cl_e0.2 norm_one) u d0
  refine ⟨y⁻¹, inv_mem m, ?_⟩
  convert cl_mul (cl_neg u) (cl_inv v).le using 1
  · rw [neg_sub, sub_mul, mul_inv_cancel₀ (cl_ne v)]; ring
  · ring
theorem mem_powersUpToPrincipalUnit_of_vg_sub_one (h : ValuationAtLeast₂ (x - 1) δ) : x ∈ powersUpToPrincipalUnit F i d0 := ⟨1, one_mem F, by simpa⟩
theorem pow_prime_pow_mem_powersUpToPrincipalUnit (h : x ∈ F) (o : x ≠ 0) {n : ℕ} (l : i ≤ n) : x ^ p ^ n ∈ powersUpToPrincipalUnit F i d0 :=
  ⟨x ^ p ^ (n - i), pow_mem h _, by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel l, div_self (pow_ne_zero _ o), sub_self]; exact cl_z δ⟩
theorem mem_powersUpToPrincipalUnit_of_mem_clO {o : p ≠ 2} {d1 : δ ≤ 1} (h : x ∈ clO F i o d0 d1) (u : HasValuationEq x 0) : x ∈ powersUpToPrincipalUnit F i d0 := by
  obtain ⟨y, m, q⟩ := h.2
  have v := cl_near u (neg_sub x _ ▸ cl_neg q) d0
  exact ⟨y, m, by rw [div_sub_one (cl_ne v), div_eq_mul_inv]; simpa using cl_mul q (cl_inv v).le⟩
theorem vg_eval_of_vg_coeff {f : (Qb p)[X]} (h : ∀ m, ValuationAtLeast₂ (f.coeff m) 0) (k : ∀ m : ℕ, m * l < γ → ValuationAtLeast₂ (f.coeff m) γ) (v : ValuationAtLeast₂ w l) (l0 : 0 ≤ l) : ValuationAtLeast₂ (f.eval w) γ := by
  rw [eval_eq_sum_range]
  refine cl_sum fun m _ => (lt_or_ge (m * l) γ).elim (fun o => cl_mono (cl_mul (k m o) (cl_pow v m)) (le_add_of_nonneg_right (by positivity))) fun o => cl_mono (cl_mul (h m) (cl_pow v m)) (by linarith)
theorem ty_two_eq (ω : Qb p) (m : ℕ) : NegativePowerCoeff ω 2 m = (-1) ^ m * (m + 1) / ω ^ (2 + m) := by
  rw [NegativePowerCoeff, Ring.choose_neg, show ((2 : ℕ) : ℤ) + m - 1 = (m + 1 : ℕ) by push_cast; ring, Ring.choose_natCast, Nat.choose_succ_self_right, Units.smul_def, Int.coe_negOnePow_natCast]
  simp [div_eq_mul_inv]
variable {E b n d A : ℕ} {ϖ β ω : Qb p} {Ψ : (Qb p)[X]} {R : Set (Qb p)}
theorem ve_and_div_mem_powersUpToPrincipalUnit_at_root (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b n d β X Ψ R) (mq : HasInverseSquareLead K ϖ β ω Ψ A i l γ) (ib : i ≤ b) (l0 : 0 < l) (dg : δ ≤ γ) (gl : γ + l ≤ 1) (wR : w ∈ R) (wF : w ∈ F) (vw : HasValuationEq w l) :
    ϖ ^ A / (ω + w) ^ 2 ∈ powersUpToPrincipalUnit F i d0 ∧ ∀ D ∈ F, D ^ (p ^ b - 1) * (derivative X).eval w ^ p ^ b = -β * (derivative Ψ).eval w → HasValuationEq D (n / E / (p ^ b - 1)) ∧ D / (ω + w) ∈ powersUpToPrincipalUnit F i d0 := by
  obtain ⟨b0, co, -, -, p0, p1, -, v, -, -, -, -, rfl⟩ := mo
  obtain ⟨tω, ω0, ⟨c, c0, tc, h⟩, β₀, k0, vb⟩ := mq
  have g0 := d0.trans_le dg
  have d1 : δ ≤ 1 := by linarith
  have pO := fun m => cl_0.2 (co m).2.2.2
  have vω := hasValuationEq_zero_of_padicElementCondition tω ω0
  have vc := hasValuationEq_zero_of_padicElementCondition tc c0
  have v2 : HasValuationEq (2 : Qb p) 0 := hasValuationEq_natCast_zero_of_not_dvd (n := 2) fun o => ba.1 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 o)
  have vu : HasValuationEq (ω + w) 0 := cl_near vω (by rw [add_sub_cancel_left]; exact vw.le) l0
  let Φ := Ψ * C (ω * ω) + Ψ * C (2 * ω) * X + Ψ * X * X - C c
  have a1 := (Ve_mul vω vω).le
  have a2 := (Ve_mul v2 vω).le
  rw [add_zero] at a1 a2
  have f0 : ∀ m, ValuationAtLeast₂ (Φ.coeff m) 0 := fun m => by
    simpa only [Φ, coeff_add, coeff_sub, add_zero] using cl_sub (cl_add (cl_add (cl_cm pO (cl_cC a1) m) (cl_mono (cl_cm (cl_cm pO (cl_cC a2)) valuation_ge_coeff_X_zero m) (by simp))) (cl_mono (cl_cm (cl_cm pO valuation_ge_coeff_X_zero) valuation_ge_coeff_X_zero m) (by simp)))
      (cl_mono (cl_cC vc.le m) (by simp))
  have f1 : ∀ m : ℕ, m * l ≤ 1 → ValuationAtLeast₂ (Φ.coeff m) γ := fun m o => by
    have h1 := fun m o => add_zero γ ▸ cl_mul (h m o) a1
    have h2 := fun m o => add_zero γ ▸ cl_mul (h m o) a2
    rcases m with _ | _ | m
    · convert h1 0 o using 1
      simp only [Φ, coeff_add, coeff_sub, coeff_mul_X_zero, coeff_mul_C, coeff_C_zero, ty_two_eq, pow_add]; push_cast; field
    · convert cl_add (h1 1 o) (h2 0 (by simp)) using 1
      simp only [Φ, coeff_add, coeff_sub, coeff_mul_X, coeff_mul_X_zero, coeff_mul_C, coeff_C_succ, ty_two_eq, pow_add]; push_cast; field
    · push_cast at o
      convert cl_add (cl_add (h1 (m + 1 + 1) (by push_cast; exact o)) (h2 (m + 1) (by push_cast; linarith))) (h m (by linarith)) using 1
      simp only [Φ, coeff_add, coeff_sub, coeff_mul_X, coeff_mul_C, coeff_C_succ, ty_two_eq, pow_add]; push_cast; field
  have e0 := vg_eval_of_vg_coeff f0 (fun m o => f1 m (by linarith)) vw.le l0.le
  have e1 := vg_eval_of_vg_coeff (valuation_ge_coeff_derivative f0) (fun m o => by simpa [coeff_derivative] using cl_mul (f1 (m + 1) (by push_cast; linarith)) (cl_nat (m + 1))) vw.le l0.le
  have P : Ψ.eval w * (ω + w) ^ 2 / c ∈ powersUpToPrincipalUnit F i d0 := mem_powersUpToPrincipalUnit_of_vg_sub_one (by
    convert cl_mono (cl_mul e0 (cl_inv vc).le) (show δ ≤ _ by simpa) using 1
    simp [Φ]; field)
  have Q : (derivative Ψ).eval w * (ω + w) ^ 3 / (-2 * c) ∈ powersUpToPrincipalUnit F i d0 := mem_powersUpToPrincipalUnit_of_vg_sub_one (by
    convert cl_mono (cl_mul (cl_sub (cl_mul e0 v2.le) (cl_mul e1 vu.le)) (cl_inv (Ve_mul v2 vc)).le) (show δ ≤ _ by simpa) using 1
    simp [Φ]; field)
  have u0 := cl_ne (hasValuationEq_eval_zero_of_coeff_zero pO vw.le l0 (cl_e0.2 p0))
  have u1 := hasValuationEq_eval_zero_of_coeff_zero (valuation_ge_coeff_derivative pO) vw.le l0 (by simpa [coeff_derivative, cl_e0])
  have o1 := cl_ne u1
  have o2 := cl_ne v
  have o3 := cl_ne vu
  have o4 := cl_ne ba.2.2.2.2.1
  have o5 : β₀ ≠ 0 := by
    rintro rfl
    simpa [hp.out.ne_zero] using norm_lt_one_of_valuation_ge_pos vb g0
  have W := pow_prime_pow_mem_powersUpToPrincipalUnit (d0 := d0) wF (cl_ne vw) ib
  rw [show w ^ p ^ b = -β * Ψ.eval w by simpa [add_eq_zero_iff_eq_neg] using wR.1] at W
  refine ⟨?_, fun D m e => ?_⟩
  · convert mul_mem W (inv_mem_powersUpToPrincipalUnit (mul_mem (mul_mem (mem_powersUpToPrincipalUnit_of_vg_sub_one (cl_mono vb dg)) (pow_prime_pow_mem_powersUpToPrincipalUnit (x := β₀) (F.algebraMap_mem ⟨_, k0⟩) o5 le_rfl)) (mul_mem P
      (mem_powersUpToPrincipalUnit_of_mem_clO (neg_mem (mem_nearPowerRing_of_valuation_ge_sub ba d0 d1 tc (x := c) (by simpa using cl_z δ))) ((norm_neg c).trans vc))))) using 1
    field
  rw [derivative_X, eval_one, one_pow, mul_one] at e
  have q := Nat.one_lt_pow b0 hp.out.one_lt
  have q' : (p : ℝ) ^ b - 1 ≠ 0 := (sub_pos.2 (one_lt_pow₀ cl_p b0)).ne'
  have vD : HasValuationEq D (n / E / (p ^ b - 1)) := hasValuationEq_of_pow (Nat.sub_ne_zero_of_lt q) (by
    rw [e, Nat.cast_sub q.le]
    convert Ve_mul (show HasValuationEq (-β) _ from (norm_neg β).trans v) u1 using 1
    push_cast; rw [mul_div_cancel₀ _ q']; ring)
  have V := pow_prime_pow_mem_powersUpToPrincipalUnit (d0 := d0) m (cl_ne vD) ib
  rw [← mul_pow_sub_one q.ne_bot, e] at V
  refine ⟨vD, ?_⟩
  convert mul_mem (mul_mem V P) (inv_mem_powersUpToPrincipalUnit (mul_mem (mul_mem W Q) (mem_powersUpToPrincipalUnit_of_mem_clO (neg_mem (ofNat_mem (clO F i ba.1 d0 d1) 2)) ((norm_neg _).trans v2)))) using 1
  field
theorem cl_of (r1 : R1) (r2 : R2) (ca : NonPowerTermRamifies) (np : NP) : NonPowerAuxiliaryStatement := by
  intro p hp s ω₀ M j s1 sj pj m0
  by_cases o1 : ‖ω₀‖ = 1
  swap
  · refine ⟨0, fun A _ _ => .of_forall fun i => ⟨0, ?_⟩⟩
    intro K E ϖ Z b n d β Ψ R y γ ω c a t μ _ _ _ _ mq _ e
    exact (o1 (by rw [← e, norm_pow, cl_e0.1 (hasValuationEq_zero_of_padicElementCondition mq.1 mq.2.1), one_pow])).elim
  refine (coeff_unit_and_pow_dvd_of_residues s1 sj pj m0 o1).imp fun A₀ h A n a0 => ?_
  obtain ⟨m, h⟩ := h A n
  obtain ⟨f, A, nA, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd a0 p hp.out.ne_one
  filter_upwards [Filter.eventually_gt_atTop (f + m)] with i im
  obtain ⟨f', fm, κ, nκ, h⟩ := h i (by omega)
  obtain ⟨c', rfl⟩ : ∃ c', i = c' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by rcases j with _ | j <;> simp at pj ⊢⟩
  refine ⟨p ^ (c' + 1) * (κ + 1) + 1 + κ + (j + 3), ?_⟩
  rintro K E ϖ Z b n d β Ψ R y γ ω c a t _ ba zp mo rfl mq ⟨ib, cd, n4, b3, b1⟩ wy c1 ap w wR w' wR' ne Y hY
  obtain ⟨b1, b2⟩ := lt_min_iff.1 b1
  obtain ⟨-, V, -⟩ := r1 p K E ϖ Z b n d β X Ψ R ba zp mo
  obtain ⟨-, f1, df, f2, τ, tz, tw, ζ, pr, hr⟩ := r2 p K E ϖ Z b n d β X Ψ R ba zp mo w wR
  obtain ⟨D, DF, e, hD, B, cB, q⟩ := hr w' wR' ne
  have vp : HasValuationEq (ϖ ^ M) (M / E) := by
    convert cl_epow ba.2.2.2.2.1 M using 1
    ring
  have p1 := cl_p (p := p)
  have E0 := Nat.pos_of_ne_zero ba.2.1
  have n0 : (0 : ℝ) < M / E := by positivity
  generalize (M : ℝ) / E = N at n4 b2 b3 vp n0
  have m1 : (0 : ℝ) < n / E := by
    have : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simpa using mo.2.2.2.2.2.2.2.2.2.1)
    positivity
  have q2 := Nat.one_lt_pow mo.1 hp.out.one_lt
  have q3 : (2 : ℝ) ≤ p ^ b := by exact_mod_cast q2
  have q1 : 0 < (p : ℝ) ^ b - 1 := by linarith
  have l0 : 0 < (n : ℝ) / E / p ^ b := by positivity
  have nu : (n : ℝ) / E / (p ^ b - 1) ≤ 2 * (n / E / p ^ b) := by
    rw [← mul_div_assoc, div_le_div_iff₀ q1 (by positivity)]; nlinarith
  have np2 : N / p ≤ N / 2 := div_le_div_of_nonneg_left n0.le two_pos (by exact_mod_cast hp.out.two_le)
  have vw := (V w wR).1
  have w1 := cl_mono (V w' wR').1.le l0.le
  push_cast at b1 b2
  rw [mul_div_assoc] at b1 b2
  generalize (n : ℝ) / E / p ^ b = l at df mq ap b1 b2 l0 nu vw
  simp only [add_mul _ _ l] at b1 b2
  have u1 : 0 < p ^ (c' + 1) * (κ + 1) * l := by positivity
  have u2 : 0 ≤ κ * l := by positivity
  have u3 : 0 ≤ j * l := by positivity
  have g0 : 0 < γ := by linarith
  have g1 : γ ≤ 1 := by linarith
  have l1 : 0 < p ^ (c' + 1) * (κ + 1) * l + l := by linarith
  have dq := mo.2.2.2.2.2.2.2.2.2.2.1
  have nd : ¬ p ∣ d := fun o => hp.out.not_dvd_one ((Nat.dvd_sub_iff_right q2.le (dvd_pow_self p mo.1)).1 (dq ▸ o.mul_right _))
  have fζ : τ ζ = ζ := cl_K τ (ba.2.2.1 ζ ⟨b, mo.1, by rw [← mul_pow_sub_one q2.ne_bot, ← dq, pow_mul, pr.pow_eq_one, one_pow, mul_one]⟩)
  have d1 := (Nat.one_le_pow _ p hp.out.pos).trans_lt cd
  have : FiniteDimensional K (adjoin K R) := Module.finite_of_finrank_pos (f2 ▸ Nat.mul_pos (by omega) (by omega))
  have F := subset_adjoin K R
  have le := adjoin_simple_le_iff.2 (F wR)
  obtain ⟨⟨g, gF, hg⟩, -⟩ := ve_and_div_mem_powersUpToPrincipalUnit_at_root (d0 := g0) ba mo mq ib l0 le_rfl (by linarith) wR (F wR) vw
  obtain ⟨W, P⟩ := ve_and_div_mem_powersUpToPrincipalUnit_at_root (d0 := l1) ba mo mq ib l0 (by linarith) (by linarith) wR (F wR) vw
  obtain ⟨vD, P⟩ := P D DF hD
  have h1 : ∀ m, PadicElementCondition (t m) ∧ ValuationAtLeast₂ ((C (ϖ ^ M) * a).coeff m - t m) γ := fun m => ⟨(ap m).2.1, coeff_C_mul a ▸ (ap m).2.2.1⟩
  have h2 : ∀ m, ValuationAtLeast₂ ((C (ϖ ^ M) * a).coeff m) 0 := fun m => by simpa only [sub_add_cancel] using cl_add (cl_mono (h1 m).2 g0.le) (cl_te' (h1 m).1)
  have tj : ¬ p ∣ j + 1 ∧ t (j + 1) ≠ 0 := ⟨pj, fun z => by simpa [z, hp.out.ne_zero, c1, sj] using (ap (j + 1)).2.2.2 (by push_cast; linarith)⟩
  classical
  obtain ⟨k, hk⟩ : ∃ k, IsLeast {j | ¬ p ∣ j + 1 ∧ t (j + 1) ≠ 0} k := ⟨_, Nat.isLeast_find ⟨j, tj⟩⟩
  have kj : k * l ≤ j * l := mul_le_mul_of_nonneg_right (by exact_mod_cast hk.2 tj) l0.le
  have h3 := hasValuationEq_derivative_eval_leading_term g0 g1 h1 hk vw l0 (by linarith)
  have T1 := (div_le_iff₀ l0).1 (Nat.le_ceil (γ / l))
  have T2 := (lt_div_iff₀ l0).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_pos g0 l0).le))
  generalize ⌈γ / l⌉₊ = T at T1 T2
  have kT : κ ≤ T := by exact_mod_cast (lt_of_mul_lt_mul_right (show κ * l < T * l by linarith) l0.le).le
  replace h := h y T ω c _ t (cl_0.1 (cl_te' mq.1)) wy c1 fun m => ⟨cl_0.1 (h2 m), cl_0.1 (cl_te' (h1 m).1), norm_lt_one_of_valuation_ge_pos (h1 m).2 g0, fun o => (ap m).2.2.2 (by
    have : (m : ℝ) ≤ T + 1 := by exact_mod_cast o
    have := mul_le_mul_of_nonneg_right this l0.le
    linarith)⟩
  have hχ := coeff_mul_mem_subsemiring (S := nearRootOfUnityOrZero p g0.le g1) (coeff_pow_mem_subsemiring (coeff_derivative_mem_subsemiring (a := C (ϖ ^ M) * a) (O := nearRootOfUnityOrZero p g0.le g1) fun m => ⟨_, h1 m⟩) (p ^ f * A)) (coeff_pow_mem_subsemiring (f := C ω + X) (fun m => by
    rw [coeff_add, coeff_C, coeff_X]
    refine add_mem ?_ ?_ <;> split_ifs
    exacts [⟨ω, mq.1, by simpa using cl_z γ⟩, zero_mem _, one_mem _, zero_mem _]) (p ^ f * A + 2 * M * (p ^ (c' + 1) - 1)))
  choose t' t1 t2 using hχ
  replace h := np p K E ϖ _ _ d f f' A (c' + 1) κ T l _ γ ω w g⁻¹ _ t' ba df le (by rw [f1, f2]) (mt hp.out.dvd_mul.1 (not_or.2 ⟨nd, nA⟩)) mq.1 mq.2.1 (F wR) (inv_mem gF) l0 vw
    (by convert hg using 2; ring) (by linarith) T1 (fun m => cl_0.1 (by simpa only [sub_add_cancel] using cl_add (cl_mono (t2 m) g0.le) (cl_te' (t1 m))))
    (fun m o => ⟨t1 m, t2 m, fun z => (h m o _ rfl).2 (cl_e0.1 (cl_near (hasValuationEq_zero_of_padicElementCondition (t1 m) z) (t2 m) g0)).not_lt⟩) kT (fun z => (h κ kT _ rfl).1 rfl (by simpa only [z, sub_zero] using norm_lt_one_of_valuation_ge_pos (t2 κ) g0))
    nκ (by omega) (lt_add_of_pos_right _ l0) (by linarith)
  have va : ∀ m, ValuationAtLeast₂ (a.coeff m) (-N) := fun m => by
    have := cl_mul (cl_inv vp).le (h2 m)
    rwa [coeff_C_mul, inv_mul_cancel_left₀ (cl_ne vp), add_zero] at this
  have aF : ∀ m, a.coeff m ∈ adjoin K R := fun m => (adjoin K R).algebraMap_mem ⟨_, (ap m).1⟩
  have w0 := cl_mono vw.le l0.le
  have h5 := Ve_mul (cl_inv vp) (Ve_mul h3 vD)
  rw [derivative_C_mul, eval_mul, eval_C, mul_assoc, inv_mul_cancel_left₀ (cl_ne vp)] at h5
  have o2 := cl_ne vD
  have o3 : ω + w ≠ 0 := cl_ne (cl_near (hasValuationEq_zero_of_padicElementCondition mq.1 mq.2.1) (by rw [add_sub_cancel_left]; exact vw.le) l0)
  obtain ⟨σ, s1, s2, s3⟩ := exists_aut_moving_artinSchreier_root (c := c') ca ba zp.1 tz df.1 le (by rw [f1, f2]) (fun z m => ⟨cl_R mo τ z m, chapter18_lemma4 pr (by omega) le (by rw [f1, f2]) (cl_w tw) fζ e DF o2 z m, cl_w tw z⟩) pr fζ nd
    ((Nat.pow_lt_pow_succ hp.out.one_lt).trans cd) (sub_mem (eval_mem_subsemiring_of_coeff_mem aF (F wR')) (eval_mem_subsemiring_of_coeff_mem aF (F wR))) (by rw [map_mul, e, map_eval_eq_eval_map_of_map_eq_self (by rw [← derivative_map, cl_mp fun m => cl_K τ (ap m).1]), tw, mul_left_comm]) n0 (by linarith)
    (cl_sub (cl_ev va w1) (cl_ev va w0)) (fun j k kc => cl_tail (c := c' + 1) pr nd fζ e tw (fun m => cl_K τ (ap m).1) (fun m => cl_w tw _ (cB m).1) va (fun m => cl_0.2 (cB m).2) w0 w1 vD.le (by positivity) q (by linarith)
      (by rw [← mul_div_assoc, le_div_iff₀ q1]; linarith) d1 j k (kc.trans c'.le_succ)) h5 l1 (by linarith) (fun z zF o => by
      obtain ⟨z, zF, o⟩ := mul_mem (mul_mem (pow_mem (mul_mem (show _ ∈ powersUpToPrincipalUnit _ _ l1 from ⟨z, zF, o⟩) (inv_mem_powersUpToPrincipalUnit P)) (p ^ f * A)) (pow_mem W M))
        (pow_mem (pow_prime_pow_mem_powersUpToPrincipalUnit (add_mem ((adjoin K R).algebraMap_mem ⟨ω, ba.2.2.1 ω mq.1⟩) (F wR) : ω + w ∈ _) o3 le_rfl) (2 * M))
      refine h z zF ?_
      convert o using 3
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (c' + 1) hp.out.ne_zero)
      simp only [hr, Nat.succ_eq_add_one, Nat.add_sub_cancel, derivative_C_mul, eval_mul, eval_pow, eval_add, eval_C, eval_X]
      rw [inv_div, mul_assoc (eval w _), mul_div_cancel₀ _ o2, div_pow, eq_comm, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ o3))]
      generalize ω + w = u
      ring) hY
  exact ⟨σ, s1, fun z m => s2 z (F m), s3⟩
end ProPGrothendieck.CurveTowers.T.R
