import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.PatchDivisor
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.StoppingTimes

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.Entry Grand.𝔸 Filter Set Topology
open Grand.BallForms (gauss)
open Matrix hiding vec

variable {n : ℕ} {c : Chain n} {k : ℕ} {N : ℝ}

def Tempered (k : ℕ) (N : ℝ) (c : Chain n) : Prop := ∀ φ : Test (Fin n) ℝ, |c.G φ| ≤ N * φ.gauge k * c.z

variable (n) in
theorem exists_peetre (m : ℕ) (R : ℝ) : ∃ C > 0, ∀ {q : Matrix (Fin n) (Fin n) ℝ} {f : Euc (Fin n) → ℝ} {S : ℝ}, q.PosSemidef → √q.trace ≤ R →
    (∀ v, (1 + ‖v‖) ^ m * ‖f v‖ ≤ S) → ∀ x, |∫ v, f (x + v) ∂gauss q| ≤ C * S / (1 + ‖x‖) ^ m := by
  obtain ⟨C, pC, H⟩ := exists_abs_integral_le n m
  refine ⟨2 ^ (m - 1) * (1 + C * |R| ^ m), by positivity, fun {q f S} psd l h x => ?_⟩
  have pS : 0 ≤ S := le_trans (by positivity) (h 0)
  have I : Integrable (fun v => ‖v‖ ^ m) (gauss q) := (ProbabilityTheory.IsGaussian.memLp_id (gauss q) m (by simp)).integrable_norm_pow'
  have M := le_of_abs_le (H (f := fun v => ‖v‖ ^ m) psd zero_le_one (by simp))
  refine (norm_integral_le_of_norm_le (G := ℝ) (((integrable_const 1).add I).const_mul (S / (1 + ‖x‖) ^ m * 2 ^ (m - 1))) (.of_forall fun v => ?_)).trans ?_
  · have : 1 + ‖x‖ ≤ (1 + ‖x + v‖) * (1 + ‖v‖) := by nlinarith [norm_le_add_norm_add x v, mul_nonneg (norm_nonneg (x + v)) (norm_nonneg v)]
    have e := add_pow_le zero_le_one (norm_nonneg v) m
    rw [one_pow] at e
    grw [Pi.add_apply, mul_assoc, ← e, this, ← h (x + v), mul_pow]; exact le_of_eq (by field_simp)
  · grw [integral_const_mul, integral_add' (integrable_const 1) I, M, l.trans (le_abs_self R)]; exact le_of_eq (by simp; ring)

variable (n k N) in
theorem exists_early_le : ∃ m, ∀ L : ℕ, L ≠ 0 → ∃ C > 0, ∃ T, ∀ {c : Chain n}, 0 < c.z → Tempered k N c → ∀ φ : Test (Fin n) ℝ, φ.level ∣ L → φ 0 = 0 →
    ∀ s ≥ T, |c.mass 1 (-s * c.z) φ| ≤ C * φ.seminorm m / s ^ 2 := by
  classical
  obtain ⟨A, est⟩ := (eventually_estimates n k N).exists
  refine ⟨A * 2 + (n + n + 2), fun L nL => ?_⟩
  have : NeZero L := ⟨nL⟩
  obtain ⟨C, pC, peetre⟩ := exists_peetre n (A * 2 + (n + n + 2)) 1
  obtain ⟨C', pC', mean⟩ := exists_abs_integral_le n 1
  obtain ⟨R, two, size⟩ := exists_ge_ge (2 : ℝ) (Window.sym L).size
  obtain ⟨T, eT⟩ : ∃ T, R ^ A = T := ⟨_, rfl⟩
  have pT : 0 < T := by rw [← eT]; positivity
  obtain ⟨F, pF, gaussian⟩ : ∃ F > 0, ∀ y ≥ (0 : ℝ), exp (-π * y ^ 2) ≤ F / (1 + y) ^ (2 + (n + n + 2)) := by
    refine ⟨exp 2 * (2 + (n + n + 2)).factorial, by positivity, fun y p => ?_⟩
    grw [le_div_iff₀ (by positivity), ← div_le_iff₀ (by positivity), mul_div_assoc, pow_div_factorial_le_exp _ (by positivity), ← exp_add]
    gcongr; nlinarith [two_le_pi, sq_nonneg (y - 1), sq_nonneg y]
  refine ⟨2 * exp A * C' + F * C * (2 * T + 2) ^ 2 * (2 * (2 / 1 + 1) ^ (n + n)), by positivity, max (A : ℝ) (2 * T), fun {c} z temp φ lev at0 s ls => ?_⟩
  obtain ⟨lA, lT⟩ := max_le_iff.1 ls
  have ps : 0 < s := by linarith
  have E := est c c.z z temp
  obtain ⟨At⟩ : Nonempty (Atoms c (.sym L)) := inferInstance
  obtain ⟨B⟩ := At.nonempty_lift z
  have low {t} (m : finite (B.atom t) ∈ lattice (Fin n) (L : ℚ)⁻¹) (ne : t ≠ 0) {r} (l : R ≤ r) (le : ‖real (B.atom t)‖ ≤ r) (s) :
      exp (s - r ^ A) ≤ B.size (-s * c.z) t := by
    obtain ⟨a, rfl⟩ := B.surj m
    have ne := ne_zero_of_map ne
    grw [Blurred.size, B.norm_root ne, ← E.le_time At (two.trans l) (size.trans l) ne (B.real_eq a ▸ le), ← exp_add]
    exact le_of_eq (by congr 1; field_simp; ring)
  have sp (s) (l : (A : ℝ) ≤ s) : spread c (-s * c.z) ≤ 1 := (spread_mono c (by nlinarith)).trans E.early_spread
  obtain ⟨S, eS⟩ : ∃ S, φ.seminorm (A * 2 + (n + n + 2)) = S := ⟨_, rfl⟩
  have pS : 0 ≤ S := eS ▸ φ.seminorm_nonneg _
  let p (t) := (exp (-(-T * c.z) / c.z) • B.root t, real (B.atom t))
  have norm (t) : ‖p t‖ = max (B.size (-T * c.z) t) ‖real (B.atom t)‖ := by simp [p, norm_smul, Blurred.size]
  have zero : |B.share (-s * c.z) φ 0| ≤ 2 * exp A * C' * S / s ^ 2 := by
    rw [B.share_zero]
    refine (mean (blur_nonneg c _) pS fun v => ?_).trans ?_
    · simpa [at0] using convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := φ.slice 0) (C := S) (x := 0) (y := v)
        (fun _ _ => (φ.slice 0).differentiableAt) (fun u _ => by
          grw [← eS, ← φ.size_le_seminorm _ 0, ← Schwartz.le_size (j := 1) _ (by omega) u, norm_iteratedFDeriv_one]
          exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))) trivial trivial
    have := (spread_pos z (-A * c.z)).le
    grw [← spread, spread_eq c _ (-A * c.z), sp _ le_rfl, show (-s * c.z - -A * c.z) / c.z = A - s by field_simp; ring, exp_sub,
      ← pow_div_factorial_le_exp s ps.le 2]
    exact le_of_eq (by simp; field_simp)
  have other {t} (m : finite (B.atom t) ∈ lattice (Fin n) (L : ℚ)⁻¹) (ne : t ≠ 0) :
      |B.share (-s * c.z) φ t| ≤ F * C * (2 * T + 2) ^ 2 * S / s ^ 2 * ((1 + ‖p t - 0‖) ^ (n + n + 2))⁻¹ := by
    have h₁ : |smear c (-s * c.z) φ (B.atom t)| ≤ _ := le_of_eq_of_le (congrArg abs (integral_congr_ae (.of_forall fun v => congrArg φ
      (ext_parts (by simp) (by simp))))) (peetre (f := fun v => φ (vec v (finite (B.atom t)))) (blur_nonneg c _) (sp s lA)
        (fun v => (φ.le_seminorm _ (vec v _)).trans_eq eS) (real (B.atom t)))
    have h₂ := low m ne (r := R * (1 + ‖real (B.atom t)‖)) (by nlinarith [norm_nonneg (real (B.atom t))]) (by nlinarith [norm_nonneg (real (B.atom t))]) s
    have h₃ : B.size (-T * c.z) t ≤ B.size (-s * c.z) t := by unfold Blurred.size; gcongr; linarith
    have py := B.size_nonneg (-s * c.z) t
    have px := norm_nonneg (real (B.atom t))
    have h₄ : 1 + ‖p t - 0‖ ≤ (1 + B.size (-s * c.z) t) * (1 + ‖real (B.atom t)‖) := by
      grw [sub_zero, norm, h₃, max_le_add_of_nonneg py px]; nlinarith
    grw [Blurred.share, abs_mul, abs_exp, h₁, gaussian _ py, h₄]
    rw [mul_pow, eT] at h₂
    generalize B.size (-s * c.z) t = y at py h₂
    generalize ‖real (B.atom t)‖ = x at px h₂
    have o : 1 ≤ (1 + x) ^ A := one_le_pow₀ (by simpa)
    have : s ≤ (2 * T + 2) * ((1 + y) * (1 + x) ^ A) := by
      nlinarith [add_one_le_exp (s - T * (1 + x) ^ A), show 0 ≤ T * y * (1 + x) ^ A by positivity, show 0 ≤ T * (1 + x) ^ A by positivity]
    grw [this, pow_add (1 + y), pow_add (1 + x), pow_mul, mul_pow _ (1 + x)]; exact le_of_eq (by field_simp)
  refine le_of_tendsto (Tendsto.abs (B.hasSum _ φ)) ((eventually_ge_atTop {0}).mono fun u l => (Finset.abs_sum_le_sum_abs ..).trans ?_)
  have := sum_le_of_apart (s := {t ∈ u.erase 0 | finite (B.atom t) ∈ lattice (Fin n) (L : ℚ)⁻¹}) (p := p) (d := n + n) 0
    (by simp [B.le]) one_pos fun t h t' h' ne => by
      change 1 ≤ ‖p t - p t'‖
      rw [show p t - p t' = p (t - t') by simp [p, smul_sub], norm, le_max_iff, or_iff_not_imp_right]
      exact fun l => le_trans (by simp [eT]) (low (by simpa using sub_mem (Finset.mem_filter.1 h).2 (Finset.mem_filter.1 h').2)
        (sub_ne_zero.2 ne) le_rfl (by linarith) T)
  rw [← Finset.add_sum_erase u _ (Finset.singleton_subset_iff.1 l), ← Finset.sum_filter_of_ne (p := fun t => finite (B.atom t) ∈ lattice (Fin n) (L : ℚ)⁻¹)]
  · refine (add_le_add zero (Finset.sum_le_sum fun t m => other (Finset.mem_filter.1 m).2 (Finset.ne_of_mem_erase (Finset.mem_filter.1 m).1))).trans ?_
    grw [← Finset.mul_sum, this, eS]; exact le_of_eq (by ring)
  · intro t _
    contrapose
    exact fun m => abs_eq_zero.2 (mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v =>
      by_contra fun z => m (by simpa using (Test.hasLevel_iff.2 ⟨nL, lev⟩).support z))))

def Shaped (R : ℝ) (F : BallForms n n) : Prop := ∃ Q, Q * F.block = 1 ∧ ∀ i j, |F.block i j| ≤ R ∧ |Q i j| ≤ R

variable (n) in
theorem exists_shaped (R : ℝ) : ∃ C > 0, ∀ F : BallForms n n, Shaped R F → √F.q'.trace ≤ C ∧ ∀ v, ‖v‖ ≤ C * (√(F.quad v) + ‖F.pos v‖) := by
  let M := Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ
  let K : Set ((M × M) × (Fin n → ℝ)) := Metric.closedBall 0 |R| ×ˢ Metric.sphere 0 1 ∩
    {x | of x.1.2 * of x.1.1 = 1 ∧ (of x.1.1).toBlocks₁₁.PosSemidef}
  have c₁ : Continuous fun x : (M × M) × (Fin n → ℝ) => (of x.1.1).toBlocks₁₁ := continuous_matrix fun _ _ => by simp only [toBlocks₁₁, of_apply]; fun_prop
  have c₂ : Continuous fun x : (M × M) × (Fin n → ℝ) => (of x.1.1).toBlocks₂₁ := continuous_matrix fun _ _ => by simp only [toBlocks₂₁, of_apply]; fun_prop
  have cK : IsCompact K := ((isCompact_closedBall ..).prod (isCompact_sphere ..)).inter_right <|
    (isClosed_eq (.matrix_mul continuous_fst.snd continuous_fst.fst) continuous_const).and <| by
      simp only [posSemidef_iff_dotProduct_mulVec, ofPred_and, ofPred_forall, IsHermitian]
      exact (isClosed_eq (by fun_prop) c₁).inter (isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))
  obtain ⟨ε, pε, H⟩ := cK.exists_forall_le' (a := 0) (f := fun x => √(x.2 ⬝ᵥ (of x.1.1).toBlocks₁₁ *ᵥ x.2) +
    ‖WithLp.toLp 2 ((of x.1.1).toBlocks₂₁ *ᵥ x.2)‖) (by fun_prop) fun x ⟨⟨_, o⟩, e, psd⟩ => lt_of_le_of_ne' (by positivity) fun z => by
      rw [add_eq_zero_iff_of_nonneg (sqrt_nonneg _) (norm_nonneg _), sqrt_eq_zero (by exact psd.dotProduct_mulVec_nonneg _)] at z
      have z₁ := psd.dotProduct_mulVec_zero_iff.1 z.1
      have z₂ : (of x.1.1).toBlocks₂₁ *ᵥ x.2 = 0 := by simpa using z.2
      have := congrArg (fun A => (A *ᵥ Sum.elim x.2 0) ∘ .inl) e
      rw [← mulVec_mulVec, ← fromBlocks_toBlocks (of x.1.1), fromBlocks_mulVec] at this
      simp [z₁, z₂] at this
      simp [← this] at o
  refine ⟨max ε⁻¹ √(n * R), by positivity, fun F ⟨Q, e, l⟩ => ⟨le_max_of_le_right (sqrt_le_sqrt ?_), fun v => ?_⟩⟩
  · exact (Finset.sum_le_card_nsmul _ _ R fun i _ => le_of_abs_le (l (.inr i) (.inr i)).1).trans (by simp)
  obtain rfl | ne := eq_or_ne v 0
  · rw [norm_zero]; positivity
  have pv := norm_pos_iff.2 ne
  have : ε ≤ √((‖v‖⁻¹ • v) ⬝ᵥ F.q *ᵥ (‖v‖⁻¹ • v)) + ‖WithLp.toLp 2 (-F.g *ᵥ (‖v‖⁻¹ • v))‖ := H ((of.symm F.block, of.symm Q), ‖v‖⁻¹ • v)
    ⟨⟨mem_closedBall_zero_iff.2 (by
      simp only [norm_prod_le_iff, M, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
      exact ⟨fun i j => (l i j).1.trans (le_abs_self R), fun i j => (l i j).2.trans (le_abs_self R)⟩), by simp [norm_smul, ne]⟩, e, F.q_nonneg⟩
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, sqrt_mul (mul_self_nonneg _), sqrt_mul_self (inv_pos.2 pv).le,
    neg_mulVec, WithLp.toLp_smul, WithLp.toLp_neg, norm_smul, norm_neg, norm_inv, norm_norm, ← mul_add, le_inv_mul_iff₀' pv] at this
  grw [← le_max_left, le_inv_mul_iff₀ pε]; exact this

variable (n k N) in
theorem exists_time_le (R : ℝ) : ∃ T, ∀ {c : Chain n} {b : BlurredBall n n} {a}, c.IsSmoothedChain b → Tempered k N c →
    Shaped R (b.flow a).toBallForms → a ≤ T := by
  obtain ⟨C, pC, H⟩ := exists_shaped n R
  obtain ⟨C', -, lower⟩ := exists_le_G_round n
  obtain rfl | _ := eq_zero_or_neZero n
  · exact ⟨0, fun {c} => (c.dim_ne_zero rfl).elim⟩
  obtain ⟨w, hw, ew⟩ : ∃ w > 0, C * w = 5⁻¹ := ⟨5⁻¹ / C, by positivity, by field_simp⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (Euc (Fin n)) (mul_pos two_pos hw).le
  obtain ⟨s, l₁, l₂⟩ := ((tendsto_exp_atTop.eventually_ge_atTop (C / w)).and (tendsto_exp_atTop.eventually_ge_atTop w⁻¹)).exists
  refine ⟨s + C' + N * (gap (round _ w) 1 (vec u 0)).gauge k, fun {c b a} h temp sh => ?_⟩
  have z := h.z_pos
  have far {t} (ne : t ≠ 0) (m : b.fin t ∈ lattice (Fin n) 1) : 1 ≤ (toBlurred h).size ((a - s) * c.z) t ∨ 4 * w ≤ ‖real ((toBlurred h).atom t)‖ := by
    have o : 1 ≤ ‖fun i => (t i : ℝ)‖ := by
      obtain ⟨v, rfl⟩ := b.fin_mem_lattice.1 m
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
      exact le_trans (by simpa using (mod_cast Int.one_le_abs (by simpa using hi) : (1 : ℝ) ≤ |(v i : ℝ)|)) (norm_le_pi_norm _ i)
    have e : (toBlurred h).size ((a - s) * c.z) t = exp s * √((b.flow a).quad fun i => t i) := by
      rw [Blurred.size, norm_root, Chain.SmoothedBallAction.quad_flow, sqrt_mul (exp_nonneg _), ← exp_half, ← mul_assoc, ← exp_add]; congr 2; field_simp; ring
    refine or_iff_not_imp_right.2 fun l => ?_
    replace l : ‖(b.flow a).pos fun i => t i‖ < 4 * w := not_le.1 l
    grw [e, ← l₂, one_le_inv_mul₀ hw]; nlinarith [o.trans ((H _ sh).2 _)]
  have := (lower (toBlurred h) (M := 1) (u := vec u 0) (τ := (a - s) * c.z) hw ?_ (fun t ne m => ?_) fun t m => ?_).trans (le_of_abs_le (temp _))
  · nlinarith
  · have : √(exp (2 * a) • b.q').trace ≤ C := (H _ sh).1
    rw [trace_smul, smul_eq_mul, sqrt_mul (exp_nonneg _), ← exp_half, mul_div_cancel_left₀ _ two_ne_zero] at this
    grw [spread_of h, mul_div_cancel_right₀ _ z.ne', exp_sub, div_mul_eq_mul_div, this, ← l₁, div_div_cancel₀ pC.ne']
  · exact (far ne (sub_zero (b.fin t) ▸ m)).imp_right fun l => by rw [map_zero, sub_zero]; linarith
  obtain rfl | ne := eq_or_ne t 0
  · right; rw [map_zero]; simp [hu]
  · exact (far ne (sub_zero (b.fin t) ▸ m)).imp_right fun l => by rw [real_vec]; linarith [norm_sub_norm_le (real ((toBlurred h).atom t)) u]

variable (n k N) in
theorem exists_decay : ∃ m, ∀ L : ℕ, L ≠ 0 → ∀ R S : ℝ, ∃ C T, ∀ {c : Chain n} {b : BlurredBall n n} {a}, c.IsSmoothedChain b → Tempered k N c →
    Tempered k N c.mirror → c.mirror.z ≤ R * c.z → Shaped R (b.flow a).toBallForms → ∀ φ : Test (Fin n) ℝ, φ.level ∣ L → φ 0 = 0 → ∫ x, φ x = 0 →
    φ.seminorm m ≤ S → (Test.mirror φ).seminorm m ≤ S → ∀ τ, T ≤ |τ| → |∫ x, φ x ∂(b.flow (τ + a)).measure| ≤ C / τ ^ 2 := by
  refine (exists_early_le n k N).imp fun m H L nL R S => ?_
  obtain ⟨C, pC, T, early⟩ := H L nL
  obtain ⟨T', time⟩ := exists_time_le n k N R
  have key {c : Chain n} {b : BlurredBall n n} {a} (h : c.IsSmoothedChain b) (temp : Tempered k N c) (sh : Shaped R (b.flow a).toBallForms)
      (φ : Test (Fin n) ℝ) (lev : φ.level ∣ L) (z : φ 0 = 0) (le : φ.seminorm m ≤ S) {τ} (l : 2 * (|T| + |T'|) + 1 ≤ -τ) :
      |∫ x, φ x ∂(b.flow (τ + a)).measure| ≤ 4 * C * S / τ ^ 2 := by
    have := time h temp sh
    have pS := (φ.seminorm_nonneg m).trans le
    obtain ⟨l₁, l₂, l₃⟩ : T ≤ -(τ + a) ∧ -τ / 2 ≤ -(τ + a) ∧ 0 < -τ / 2 := by grind
    have := early h.z_pos temp φ lev z _ l₁
    rw [c.mass_apply, h.measure_eq, mul_div_cancel_right₀ _ h.z_pos.ne', neg_neg] at this
    exact this.trans (le_of_le_of_eq (b := C * S / (-τ / 2) ^ 2) (by gcongr) (by ring))
  refine ⟨max 1 R * (4 * C * S), 2 * (|T| + |T'|) + 1, fun {c b a} h t t' lz sh φ lev z z' s s' τ l => ?_⟩
  have pS := (φ.seminorm_nonneg m).trans s
  rw [mul_div_assoc]
  obtain l | l := le_abs.1 l
  swap
  · exact (key h t sh φ lev z s l).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
  obtain ⟨ez, e, b', dual, gf, h', -⟩ := h.exists_flip
  generalize e / c.mirror.z = e at h'
  have := key (a := -a - e) (τ := -τ) h' t' ?_ (Test.mirror φ) ((Test.level_mirror_dvd φ).trans lev) (by simpa) s' (by simpa)
  · have I := Chain.SmoothedBallAction.integral_mirror (b := b'.flow (-(τ + a))) (b' := b.flow (τ + a))
      (by simpa [Chain.SmoothedBallAction.IsDual] using congrArg transpose (dual.flow (τ + a))) (show b.gfᵀ * b'.gf = 1 by simpa using congrArg transpose gf) φ
    rw [Chain.SmoothedBallAction.flow_flow, show -τ + (-a - e) + e = -(τ + a) by ring] at this
    grw [← I, abs_mul, this, ← le_max_right, abs_of_nonneg (sqrt_nonneg _), Chain.SmoothedBallAction.det_flow]
    rw [neg_sq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [eq_inv_of_mul_eq_one_left (show b'.block.det * b.block.det = 1 by simpa using congrArg det dual), sqrt_inv]
    rwa [ez, div_eq_inv_mul, mul_le_mul_iff_left₀ h.z_pos] at lz
  obtain ⟨Q, eQ, le⟩ := sh
  have d := dual.flow a
  obtain rfl := left_inv_eq_left_inv eQ d
  rw [Chain.SmoothedBallAction.flow_flow, sub_add_cancel]
  exact ⟨(b.flow a).blockᵀ, by simpa using congrArg transpose d, fun i j => (le j i).symm⟩

end FormsAsCovers.Infinity.Patch
