import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} {τ : Qb p ≃ₐ[K] Qb p} {ω w w' D β β₀ ϖ : Qb p} {d c E b n i M k : ℕ} {N ν γ : ℝ} {a A S Ψ : (Qb p)[X]} {R : Set (Qb p)} {t : ℕ → Qb p}
theorem cl_mp (h : ∀ m, τ (a.coeff m) = a.coeff m) : a.map (τ : Qb p →+* Qb p) = a := ext fun m => (coeff_map ..).trans (h m)
theorem map_eval_eq_eval_map_of_map_eq_self (h : a.map (τ : Qb p →+* Qb p) = a) (x : Qb p) : τ (a.eval x) = a.eval (τ x) := by
  conv_rhs => rw [← h, eval_map]
  exact (eval₂_at_apply (τ : Qb p →+* Qb p) x).symm
theorem cl_tail (pr : IsPrimitiveRoot ω d) (nd : ¬ p ∣ d) (f : τ ω = ω) (e : τ D = ω * D) (tw : τ w = w) (ta : ∀ m, τ (a.coeff m) = a.coeff m) (tA : ∀ m, τ (A.coeff m) = A.coeff m) (va : ∀ m, ValuationAtLeast₂ (a.coeff m) (-N))
    (vA : ∀ m, ValuationAtLeast₂ (A.coeff m) 0) (w0 : ValuationAtLeast₂ w 0) (w1 : ValuationAtLeast₂ w' 0) (vD : ValuationAtLeast₂ D ν) (n0 : 0 ≤ ν) (q : ValuationAtLeast₂ (w' - w - D - D ^ 2 * A.eval D) (1 / 4)) (n4 : N ≤ 1 / 4) (l : N * p ^ c ≤ d * ν) (d1 : 1 < d)
    (j k : ℕ) (kc : k ≤ c) (h : j * p ^ k ≡ 1 [MOD d]) : ValuationAtLeast₂ (clB τ ω d j (a.eval w' - a.eval w - (derivative a).eval w * D)) 0 := by
  let H := C w + X + X * X * A
  let G := a.comp H - C (a.eval w) - C ((derivative a).eval w) * X
  have vH : ∀ m, ValuationAtLeast₂ (H.coeff m) 0 := fun m => by
    simpa only [H, coeff_add, add_zero] using cl_add (cl_add (cl_cC w0 m) (valuation_ge_coeff_X_zero m)) (cl_mono (cl_cm (cl_cm valuation_ge_coeff_X_zero valuation_ge_coeff_X_zero) vA m) (by simp))
  have vG : ∀ m, ValuationAtLeast₂ (G.coeff m) (-N) := fun m => by
    simpa only [G, coeff_sub] using cl_sub (cl_sub (valuation_ge_coeff_comp va vH m) (cl_cC (cl_ev va w0) m)) (cl_mono (cl_cm (cl_cC (cl_ev (valuation_ge_coeff_derivative va) w0)) valuation_ge_coeff_X_zero m) (by simp))
  have g1 : G.coeff 1 = 0 := by
    have := coeff_derivative G 0
    rw [coeff_zero_eq_eval_zero] at this
    simpa [G, H, derivative_comp] using this.symm
  have tG : G.map (τ : Qb p →+* Qb p) = G := by
    have := map_eval_eq_eval_map_of_map_eq_self (τ := τ) (a := derivative a) (by rw [← derivative_map, cl_mp ta]) w
    simp [G, H, map_comp, cl_mp ta, cl_mp tA, map_eval_eq_eval_map_of_map_eq_self (cl_mp ta), this, tw]
  rw [show a.eval w' - a.eval w - (derivative a).eval w * D = G.eval D + (a.eval w' - a.eval (H.eval D)) by simp [G, eval_comp]; ring, map_add]
  refine cl_add (chapter18_lemma2 j pr nd f e (fun m => (coeff_map (τ : Qb p →+* Qb p) m).symm.trans (by rw [tG])) fun m o => ?_)
    (chapter18_lemma3 j pr nd (cl_mono (cl_lip va w1 (cl_ev vH (cl_mono vD n0)) (r := 1 / 4) (by convert q using 1; simp [H]; ring)) (by linarith)))
  obtain rfl | m1 := eq_or_ne m 1
  · simpa [g1] using cl_z 0
  have : d ≤ m * p ^ c := (not_lt.1 fun u => m1 (Nat.eq_one_of_mul_eq_one_right (((o.mul_right _).trans h).eq_of_lt_of_lt u d1))).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos kc))
  have : (d : ℝ) ≤ m * p ^ c := by exact_mod_cast this
  have u : (0 : ℝ) < p ^ c := pow_pos (one_pos.trans cl_p) c
  exact cl_mono (cl_mul (vG m) (cl_pow vD m)) (by nlinarith [le_of_mul_le_mul_right (l.trans ((mul_le_mul_of_nonneg_right this n0).trans_eq (mul_right_comm _ _ _))) u])
theorem cl_R (mo : IsModelPolynomialWithSmallRoots K E b n d β S Ψ R) (σ : Qb p ≃ₐ[K] Qb p) : ∀ z ∈ adjoin K R, σ z ∈ adjoin K R := by
  refine (adjoin_le_iff (T := (adjoin K R).comap σ.toAlgHom)).2 fun z m => subset_adjoin _ _ ?_
  obtain ⟨-, c, -, -, -, -, k, -, -, -, -, -, rfl⟩ := mo
  refine ⟨(map_eval_eq_eval_map_of_map_eq_self ?_ z).symm.trans (by rw [m.1, map_zero]), (cl_iso σ z).trans_lt m.2⟩
  simp [cl_mp fun i => cl_K σ (c i).1, cl_mp fun i => cl_K σ (c i).2.1, cl_K σ k]
theorem cl_w (tw : τ w = w) : ∀ z ∈ K⟮w⟯, τ z = z := fun _ m =>
  (mem_fixedField_iff _ _).1 ((adjoin_simple_le_iff (K := fixedField (MulAction.stabilizer (Qb p ≃ₐ[K] Qb p) w))).2 ((mem_fixedField_iff _ w).2 fun _ h => h) m) τ tw
variable {F : IntermediateField K (Qb p)} {ρ : ℝ} (ba : Ba K E ϖ) (g0 : 0 < γ) (g1 : γ ≤ 1)
theorem mem_nearPowerRing_of_valuation_ge_sub {x s : Qb p} (h : PadicElementCondition s) (v : ValuationAtLeast₂ (x - s) γ) : x ∈ clO F i ba.1 g0 g1 := ⟨by simpa using cl_add (cl_mono v g0.le) (cl_te' h), nearPower_of_valuation_ge_sub (cl_Pt ba.2.2.1 h γ) v⟩
theorem coeff_derivative_mem_subsemiring {S : Type} [SetLike S (Qb p)] [SubsemiringClass S (Qb p)] {O : S} (h : ∀ m, a.coeff m ∈ O) (m : ℕ) : (derivative a).coeff m ∈ O :=
  coeff_derivative a m ▸ mul_mem (h _) (add_mem (natCast_mem O m) (one_mem O))
theorem root_and_radical_nearPower (mo : IsModelPolynomialWithSmallRoots K E b n d β S Ψ R) (ps : ∀ m, ∃ s, PadicElementCondition s ∧ ValuationAtLeast₂ (Ψ.coeff m - s) γ) (k0 : β₀ ∈ K) (ci : c ≤ i) (ib : i ≤ b) (vb : ValuationAtLeast₂ (β / β₀ ^ p ^ i - 1) γ) (wR : w ∈ R) (wF : w ∈ F) (vw : ValuationAtLeast₂ w ρ) (r0 : 0 < ρ) :
    w ∈ clO F c ba.1 g0 g1 ∧ ∀ D ∈ F, D ^ (p ^ b - 1) * (derivative S).eval w ^ p ^ b = -β * (derivative Ψ).eval w → HasValuationEq D (n / E / (p ^ b - 1)) ∧ clP F c D (n / E / (p ^ b - 1) + γ) := by
  obtain ⟨b0, co, -, s1, p0, p1, -, v, -, -, -, -, rfl⟩ := mo
  have sF : ∀ m, S.coeff m ∈ F := fun m => F.algebraMap_mem ⟨_, (co m).1⟩
  have pO : ∀ m, Ψ.coeff m ∈ clO F c ba.1 g0 g1 := fun m => let ⟨_, x, y⟩ := ps m; mem_nearPowerRing_of_valuation_ge_sub ba g0 g1 x y
  have o := cl_ne v
  have B : clP F c β⁻¹ (-(n / E) + γ) := nearPower_of_valuation_ge_sub (nearPower_pow_prime_pow (x := β₀⁻¹) (inv_mem (F.algebraMap_mem ⟨_, k0⟩)) ci _) (by
    convert cl_neg (cl_mul (cl_inv v).le vb) using 1
    rw [inv_pow, div_eq_mul_inv, mul_sub, inv_mul_cancel_left₀ o]; ring)
  have k : ∀ y ∈ F, ∀ z r, y ^ p ^ b = -β * z → ValuationAtLeast₂ z r → clP F c z (r + γ) := fun y m z r e u => by
    convert nearPower_neg ba.1 (nearPower_mul g0.le (e ▸ cl_mul (cl_neg v.le) u) (cl_inv v).le (nearPower_pow_prime_pow m (ci.trans ib) _) B) using 1
    · rw [e]; field
    · ring
  have u := cl_ev (fun m => (pO m).1) (cl_mono vw r0.le)
  have W : w ∈ clO F c ba.1 g0 g1 := mem_nearPowerRing_of_eval_mem pO (cl_e0.2 p1) vw r0 ⟨u, by
    simpa using k _ (eval_mem_subsemiring_of_coeff_mem sF wF) _ 0 (by simpa [add_eq_zero_iff_eq_neg] using wR.1) u⟩
  refine ⟨W, fun D m e => ?_⟩
  have u1 := hasValuationEq_eval_zero_of_coeff_zero (valuation_ge_coeff_derivative fun m => (pO m).1) vw r0 (by simpa [coeff_derivative, cl_e0])
  have u2 := cl_epow (hasValuationEq_eval_zero_of_coeff_zero (valuation_ge_coeff_derivative fun m => cl_0.2 (co m).2.2.1) vw r0 (by simpa [coeff_derivative, cl_e0])) (p ^ b)
  have q := Nat.one_lt_pow b0 hp.out.one_lt
  have q' : (p : ℝ) ^ b - 1 ≠ 0 := (sub_pos.2 (one_lt_pow₀ cl_p b0)).ne'
  have vD : HasValuationEq D (n / E / (p ^ b - 1)) := hasValuationEq_of_pow (Nat.sub_ne_zero_of_lt q) (by
    rw [(eq_mul_inv_iff_mul_eq₀ (cl_ne u2)).2 e, Nat.cast_sub q.le]
    convert Ve_mul (Ve_mul (show HasValuationEq (-β) _ from (norm_neg β).trans v) u1) (cl_inv u2) using 1
    push_cast; rw [mul_div_cancel₀ _ q']; ring)
  have x := inv_mem_nearPowerRing_of_hasValuationEq_zero (eval_mem_subsemiring_of_coeff_mem (coeff_derivative_mem_subsemiring pO) W) u1
  have y := cl_mul vD.le u1.le
  have := nearPower_mul g0.le y x.1 (k _ (mul_mem m (eval_mem_subsemiring_of_coeff_mem (coeff_derivative_mem_subsemiring sF) wF)) _ _ (by rw [mul_pow, mul_left_comm, ← e, ← mul_assoc, mul_pow_sub_one (by omega)]) y) (by simpa using x.2)
  exact ⟨vD, by simpa [cl_ne u1] using this⟩
include g0 g1 in
theorem hasValuationEq_derivative_eval_leading_term (h : ∀ m, PadicElementCondition (t m) ∧ ValuationAtLeast₂ (a.coeff m - t m) γ) (le : IsLeast {j | ¬ p ∣ j + 1 ∧ t (j + 1) ≠ 0} k) (vw : HasValuationEq w ρ) (r0 : 0 < ρ) (l : k * ρ < γ) : HasValuationEq ((derivative a).eval w) (k * ρ) := by
  have va : ∀ m, ValuationAtLeast₂ (a.coeff m) 0 := fun m => by simpa using cl_add (cl_mono (h m).2 g0.le) (cl_te' (h m).1)
  have u : HasValuationEq ((derivative a).coeff k) 0 := by simpa [coeff_derivative] using Ve_mul (cl_near (hasValuationEq_zero_of_padicElementCondition (h _).1 le.1.2) (h _).2 g0) (hasValuationEq_natCast_zero_of_not_dvd le.1.1)
  refine cl_near (r := min γ (k * ρ + ρ)) (by simpa using Ve_mul u (cl_epow vw k)) ?_ (lt_min l (by linarith))
  rw [← eval_monomial, ← eval_sub, eval_eq_sum_range]
  refine cl_sum fun m _ => ?_
  rw [coeff_sub, coeff_monomial]
  split_ifs with e
  · simpa [e] using cl_z _
  rw [sub_zero]
  obtain o | o := lt_or_gt_of_ne e
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast o
    exact cl_mono (cl_mul (valuation_ge_coeff_derivative va m) (cl_pow vw.le m)) ((min_le_right _ _).trans (by nlinarith))
  refine cl_mono (cl_mul (r := γ) ?_ (cl_pow vw.le m)) ((min_le_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  rw [coeff_derivative, ← Nat.cast_add_one]
  by_cases z : t (m + 1) = 0
  · simpa [z] using cl_mul (h (m + 1)).2 (cl_nat (m + 1))
  obtain ⟨s, q⟩ : p ∣ m + 1 := by_contra fun q => o.not_ge (le.2 ⟨q, z⟩)
  rw [q, Nat.cast_mul]
  exact cl_mono (cl_mul (va _) (cl_mul hasValuationEq_prime_one.le (cl_nat s))) (by simpa)
theorem cl_of (r1 : R1) (r2 : R2) (ca : LoneTermRamifies) : RamificationAuxiliaryStatement := by
  intro p hp K E ϖ Z b n d β S Ψ R ba zp mo c i k M γ a t β₀ k0 ⟨ci, ib, cd, nm, bd⟩ ap le vb w wR w' wR' ne Y hY
  obtain ⟨n4, b1, b2, b3⟩ := bd _ rfl
  obtain ⟨-, V, -⟩ := r1 p K E ϖ Z b n d β S Ψ R ba zp mo
  obtain ⟨-, f1, df, f2, τ, tz, tw, ω, pr, h⟩ := r2 p K E ϖ Z b n d β S Ψ R ba zp mo w wR
  obtain ⟨D, DF, e, hD, A, cA, q⟩ := h w' wR' ne
  have vp : HasValuationEq (ϖ ^ (p ^ c * M)) (p ^ c * M / E) := by
    convert cl_epow ba.2.2.2.2.1 (p ^ c * M) using 1
    push_cast; ring
  generalize hN : (p : ℝ) ^ c * M / E = N at n4 b2 b3 vp
  have p1 := cl_p (p := p)
  have n0 : 0 ≤ N := by rw [← hN]; positivity
  have m0 : (0 : ℝ) < n / E := by
    have := Nat.pos_of_ne_zero ba.2.1
    have : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simpa using mo.2.2.2.2.2.2.2.2.2.1)
    positivity
  have q1 : 0 < (p : ℝ) ^ b - 1 := sub_pos.2 (one_lt_pow₀ p1 mo.1)
  have r0 : 0 < (n : ℝ) / E / p ^ b := by positivity
  rw [mul_div_assoc, add_mul] at b1 b2
  have r1 : 0 < p ^ c * ((n : ℝ) / E / p ^ b) := by positivity
  have r2 : 0 ≤ k * ((n : ℝ) / E / p ^ b) := by positivity
  have g0 : 0 < γ := by linarith
  have g1 : γ ≤ 1 := by linarith
  have dq := mo.2.2.2.2.2.2.2.2.2.2.1
  have q2 := Nat.one_lt_pow mo.1 hp.out.one_lt
  have nd : ¬ p ∣ d := fun o => hp.out.not_dvd_one ((Nat.dvd_sub_iff_right q2.le (dvd_pow_self p mo.1)).1 (dq ▸ o.mul_right _))
  have f : τ ω = ω := cl_K τ (ba.2.2.1 ω ⟨b, mo.1, by rw [← mul_pow_sub_one q2.ne_bot, ← dq, pow_mul, pr.pow_eq_one, one_pow, mul_one]⟩)
  have d1 := (Nat.one_le_pow c p hp.out.pos).trans_lt cd
  have : FiniteDimensional K (adjoin K R) := Module.finite_of_finrank_pos (f2 ▸ Nat.mul_pos (by omega) (by omega))
  have F := subset_adjoin K R
  have l := adjoin_simple_le_iff.2 (F wR)
  obtain ⟨W, P⟩ := root_and_radical_nearPower (c := c + 1) ba g0 g1 mo (fun m => (ap m).2.2.2) k0 ci ib vb wR (F wR) (V w wR).1.le r0
  obtain ⟨vD, P⟩ := P D DF hD
  have h1 : ∀ m, PadicElementCondition (t m) ∧ ValuationAtLeast₂ ((C (ϖ ^ (p ^ c * M)) * a).coeff m - t m) γ := fun m => ⟨(ap m).2.1, coeff_C_mul a ▸ (ap m).2.2.1⟩
  have h2 := fun m => mem_nearPowerRing_of_valuation_ge_sub (F := adjoin K R) (i := c + 1) ba g0 g1 (h1 m).1 (h1 m).2
  have h3 := hasValuationEq_derivative_eval_leading_term g0 g1 h1 le (V w wR).1 r0 (by linarith)
  have h4 := nearPower_mul (δ := γ - k * (n / E / p ^ b)) (by linarith) h3.le vD.le (by simpa using (eval_mem_subsemiring_of_coeff_mem (coeff_derivative_mem_subsemiring h2) W).2) (let ⟨y, u, v⟩ := P; ⟨y, u, cl_mono v (by linarith)⟩)
  have va : ∀ m, ValuationAtLeast₂ (a.coeff m) (-N) := fun m => by
    have := cl_mul (cl_inv vp).le (h2 m).1
    rwa [coeff_C_mul, inv_mul_cancel_left₀ (cl_ne vp), add_zero] at this
  have aF : ∀ m, a.coeff m ∈ adjoin K R := fun m => (adjoin K R).algebraMap_mem ⟨_, (ap m).1⟩
  have w1 := cl_mono (V w' wR').1.le r0.le
  have h5 := Ve_mul (cl_inv vp) (Ve_mul h3 vD)
  rw [derivative_C_mul, eval_mul, eval_C, mul_assoc] at h4 h5
  rw [inv_mul_cancel_left₀ (cl_ne vp)] at h5
  obtain ⟨σ, s1, s2, s3⟩ := cl_core (γ := γ - k * (n / E / p ^ b)) ca ba zp.1 tz df l (by rw [f1, f2]) (fun z m => ⟨cl_R mo τ z m, chapter18_lemma4 pr (by omega) l (by rw [f1, f2]) (cl_w tw) f e DF (cl_ne vD) z m, cl_w tw z⟩) pr f nd nm cd
    (sub_mem (eval_mem_subsemiring_of_coeff_mem aF (F wR')) (eval_mem_subsemiring_of_coeff_mem aF (F wR))) (by rw [map_mul, e, map_eval_eq_eval_map_of_map_eq_self (by rw [← derivative_map, cl_mp fun m => cl_K τ (ap m).1]), tw, mul_left_comm]) hN.symm (by linarith) (cl_sub (cl_ev va w1) (cl_ev va W.1))
    (cl_tail pr nd f e tw (fun m => cl_K τ (ap m).1) (fun m => cl_w tw _ (cA m).1) va (fun m => cl_0.2 (cA m).2) W.1 w1 vD.le (by positivity) q (by linarith) (by rw [← mul_div_assoc, le_div_iff₀ q1]; linarith) d1)
    h5 r0.le (by rw [mul_sub, mul_one_div] at b2; linarith) (by convert h4 using 1 <;> ring) (by linarith) hY
  exact ⟨σ, s1, fun z m => s2 z (F m), s3⟩
end ProPGrothendieck.CurveTowers.R
