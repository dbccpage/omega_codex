import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.L
open ProPGrothendieck.CurveTowers.V.L hiding HasLinearLead TwoTowerAuxiliaryStatement C2 HyperellipticCircleData Q0 Q1 D1 ForAllTwoTowerFamilies HyperellipticLevelParameterLemma D5 D8 HyperellipticCoreLemma
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist ProPGrothendieck.CurveTowers.R
open ProPGrothendieck.CurveTowers.T.R hiding NegativePowerCoeff HasInverseSquareLead DerivativeHasNegativePowerLead NonPowerAuxiliaryStatement C2 NonPowerTermRamifies
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_mul_eq_one_add_prime_pow_mul {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) (i : ℕ) : ∃ g s, n * g = 1 + p ^ i * s := by
  have n0 : n ≠ 0 := by rintro rfl; exact h (dvd_zero p)
  obtain ⟨s, e⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ n0.bot_lt)).1 (Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.2 h).symm.pow_right i)).symm
  exact ⟨_, s, (mul_pow_sub_one (Nat.totient_pos.2 (pow_pos hp.pos i)).ne' n).trans (by rw [← e, Nat.add_sub_cancel' (Nat.one_le_pow _ _ n0.bot_lt)])⟩
variable {p : ℕ} [hp : Fact p.Prime] {𝓃 : ℕ}
variable {K : IntermediateField ℚ_[p] (Qb p)} {F : IntermediateField K (Qb p)} {i : ℕ} {δ γ l : ℝ} {d0 : 0 < δ} {w : Qb p}

variable {E b n d A : ℕ} {ϖ β ω : Qb p} {Ψ : (Qb p)[X]} {R : Set (Qb p)}
theorem Ve_and_div_mem_powersUpToPrincipalUnit (pn : ¬ p ∣ 𝓃) (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b n d β X Ψ R) (mq : HasPowerLead K ϖ β ω Ψ 𝓃 A i l γ) (ib : i ≤ b) (l0 : 0 < l) (dg : δ ≤ γ) (gl : γ + l ≤ 1) (wR : w ∈ R) (wF : w ∈ F) (vw : HasValuationEq w l) :
    ϖ ^ A * (ω + w) ^ 𝓃 ∈ powersUpToPrincipalUnit F i d0 ∧ ∀ D ∈ F, D ^ (p ^ b - 1) * (derivative X).eval w ^ p ^ b = -β * (derivative Ψ).eval w → HasValuationEq D (n / E / (p ^ b - 1)) ∧ D / (ω + w) ∈ powersUpToPrincipalUnit F i d0 := by
  obtain ⟨b0, co, -, -, p0, p1, -, v, -, -, -, -, rfl⟩ := mo
  obtain ⟨tω, ω0, ⟨c, c0, tc, h⟩, β₀, k0, vb⟩ := mq
  have g0 := d0.trans_le dg
  have d1 : δ ≤ 1 := by linarith
  have pO := fun m => cl_0.2 (co m).2.2.2
  have vω := hasValuationEq_zero_of_padicElementCondition tω ω0
  have vc := hasValuationEq_zero_of_padicElementCondition tc c0
  have vu : HasValuationEq (ω + w) 0 := cl_near vω (by rw [add_sub_cancel_left]; exact vw.le) l0
  have vn := hasValuationEq_natCast_zero_of_not_dvd pn
  have n0 := cl_ne vn
  have vq : ∀ r, HasValuationEq ((ω + w) ^ r) 0 := fun r => cl_e0.2 (by rw [norm_pow, cl_e0.1 vu, one_pow])
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.cast_ne_zero.1 n0)
  let Φ := Ψ - C c * (C ω + X) ^ (r + 1)
  have f0 : ∀ m, ValuationAtLeast₂ (Φ.coeff m) 0 := fun m => cl_0.2 (by rw [coeff_sub, coeff_C_mul]; exact r2_sub (co m).2.2.2 (r2_mul (cl_e0.1 vc).le (norm_powerCoeff_le_one (cl_e0.1 vω) _ m)))
  have f1 : ∀ m : ℕ, m * l ≤ 1 → ValuationAtLeast₂ (Φ.coeff m) γ := fun m o => by simpa only [Φ, coeff_sub, coeff_C_mul, PowerCoeff] using h m o
  have o3 := cl_ne vu
  have e0 := vg_eval_of_vg_coeff f0 (fun m o => f1 m (by linarith)) vw.le l0.le
  have e1 := vg_eval_of_vg_coeff (valuation_ge_coeff_derivative f0) (fun m o => by simpa [coeff_derivative] using cl_mul (f1 (m + 1) (by push_cast; linarith)) (cl_nat (m + 1))) vw.le l0.le
  have P : Ψ.eval w / (ω + w) ^ (r + 1) / c ∈ powersUpToPrincipalUnit F i d0 := mem_powersUpToPrincipalUnit_of_vg_sub_one (by
    convert cl_mono (cl_mul e0 (cl_inv (Ve_mul (vq (r + 1)) vc)).le) (show δ ≤ _ by simpa) using 1
    simp [Φ]; field)
  have Q : (derivative Ψ).eval w / (ω + w) ^ r / ((r + 1 : ℕ) * c) ∈ powersUpToPrincipalUnit F i d0 := mem_powersUpToPrincipalUnit_of_vg_sub_one (by
    convert cl_mono (cl_mul e1 (cl_inv (Ve_mul (vq r) (Ve_mul vn vc))).le) (show δ ≤ _ by simpa) using 1
    simp [Φ, derivative_pow, -Nat.cast_add, -map_natCast]; field)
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
  convert mul_mem (mul_mem V P) (inv_mem_powersUpToPrincipalUnit (mul_mem (mul_mem W Q) (mem_powersUpToPrincipalUnit_of_mem_clO (natCast_mem (clO F i ba.1 d0 d1) _) vn))) using 1
  field
theorem cl_of (r1 : R1) (r2 : R2) (ca : T.R.NonPowerTermRamifies) (np : NP) : CurveTowerFirstAuxProperty := by
  intro p hp s ω₀ 𝓃 M j pn s1 sj pj m0
  by_cases o1 : ‖ω₀‖ = 1
  swap
  · refine ⟨0, fun A _ _ => .of_forall fun i => ⟨0, ?_⟩⟩
    intro K E ϖ Z b n d β Ψ R y γ ω c a t μ _ _ _ _ mq _ e
    exact (o1 (by rw [← e, norm_pow, cl_e0.1 (hasValuationEq_zero_of_padicElementCondition mq.1 mq.2.1), one_pow])).elim
  refine (coeff_derivative_pow_mul_unit_and_pow_dvd s1 sj pj (mul_ne_zero (fun o : 𝓃 = 0 => pn (o ▸ dvd_zero p)) m0) o1).imp fun A₀ h A n a0 => ?_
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
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero (c' + 1) hp.out.ne_zero)
  obtain ⟨g₁, s₁, e₁⟩ := exists_mul_eq_one_add_prime_pow_mul hp.out pn (c' + 1)
  replace e₁ : (2 + 2 * s₁ * r) * p ^ (c' + 1) = 𝓃 * (g₁ * (2 * r)) + 2 := by rw [← mul_assoc 𝓃, e₁, hr]; ring
  generalize g₁ * (2 * r) = a₁ at e₁
  have o3 : ω + w ≠ 0 := cl_ne (cl_near (hasValuationEq_zero_of_padicElementCondition mq.1 mq.2.1) (by rw [add_sub_cancel_left]; exact vw.le) l0)
  obtain ⟨g, gF, hg⟩ := mul_mem (pow_mem (Ve_and_div_mem_powersUpToPrincipalUnit (d0 := g0) pn ba mo mq ib l0 le_rfl (by linarith) wR (F wR) vw).1 a₁) (inv_mem_powersUpToPrincipalUnit (pow_prime_pow_mem_powersUpToPrincipalUnit (x := (ω + w) ^ (2 + 2 * s₁ * r)) (pow_mem (add_mem ((adjoin K R).algebraMap_mem ⟨ω, ba.2.2.1 ω mq.1⟩) (F wR)) _) (pow_ne_zero _ o3) le_rfl))
  obtain ⟨W, P⟩ := Ve_and_div_mem_powersUpToPrincipalUnit (d0 := l1) pn ba mo mq ib l0 (by linarith) (by linarith) wR (F wR) vw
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
    exacts [⟨ω, mq.1, by simpa using cl_z γ⟩, zero_mem _, one_mem _, zero_mem _]) (p ^ f * A + 𝓃 * M))
  choose t' t1 t2 using hχ
  replace h := np p K E ϖ _ _ d f f' (A * a₁) (c' + 1) κ T l _ γ ω w g⁻¹ _ t' ba df le (by rw [f1, f2]) (mt hp.out.dvd_mul.1 (not_or.2 ⟨nd, hp.out.not_dvd_mul nA fun o => ba.1 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((Nat.dvd_add_right (o.mul_left 𝓃)).1 (e₁ ▸ (dvd_pow_self p c'.succ_ne_zero).mul_left _)))⟩)) mq.1 mq.2.1 (F wR) (inv_mem gF) l0 vw
    (by convert hg using 2; rw [← pow_mul (ω + w), e₁, inv_pow, div_eq_mul_inv _ (g ^ _), pow_add (ω + w), mul_pow, ← pow_mul (ω + w), ← pow_mul ϖ, mul_assoc (p ^ f)]; generalize (g ^ _)⁻¹ = a; field_simp) (by linarith) T1 (fun m => cl_0.1 (by simpa only [sub_add_cancel] using cl_add (cl_mono (t2 m) g0.le) (cl_te' (t1 m))))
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
      obtain ⟨z, zF, o⟩ := mul_mem (pow_mem (mul_mem (show _ ∈ powersUpToPrincipalUnit _ _ l1 from ⟨z, zF, o⟩) (inv_mem_powersUpToPrincipalUnit P)) (p ^ f * A)) (pow_mem W M)
      refine h z zF ?_
      convert o using 3
      simp only [derivative_C_mul, eval_mul, eval_pow, eval_add, eval_C, eval_X]
      rw [inv_div, mul_assoc (eval w _), mul_div_cancel₀ _ o2]
      generalize ω + w = u
      ring) hY
  exact ⟨σ, s1, fun z m => s2 z (F m), s3⟩
end ProPGrothendieck.CurveTowers.X.L
