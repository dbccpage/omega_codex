import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.NegligibleTails
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ComplexPlanarChain

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.𝔸 Filter Set Topology
open Matrix hiding vec

variable {n k : ℕ} (K : Complexify n k)

theorem exists_block : ∃ B : Point k → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, Continuous B ∧ ∀ F x, Represents K F x → F.block = B x := by
  let pol (Q : (Fin n → ℝ) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    of fun i j => (Q (Pi.single i 1 + Pi.single j 1) - Q (Pi.single i 1) - Q (Pi.single j 1)) / 2
  have key {q : Matrix (Fin n) (Fin n) ℝ} (h : q.PosSemidef) {Q} (e : ∀ v, v ⬝ᵥ q *ᵥ v = Q v) : q = pol Q := by
    ext i j; simp [pol, ← e, mulVec_add, show q j i = q i j from h.1.apply i j]; ring
  let g (x : Point k) : Matrix (Fin n) (Fin n) ℝ := of fun i j => K.e.symm (of x.1 *ᵥ K.e (Pi.single j 1)) i
  have c : Continuous K.e.symm := K.e.symm.toLinearMap.continuous_of_finiteDimensional
  have cg : Continuous g := continuous_matrix fun i _ => (continuous_apply i).comp (c.comp (.matrix_mulVec continuous_fst continuous_const))
  refine ⟨fun x => fromBlocks (pol fun v => ‖x.2.2 ⬝ᵥ K.e v‖ ^ 2) (g x)ᵀ (-g x)
    (pol fun ξ => (ξ ⬝ᵥ K.e.symm x.2.1) ^ 2 + (ξ ⬝ᵥ K.e.symm (Complex.I • x.2.1)) ^ 2),
    .matrix_fromBlocks (continuous_matrix fun _ _ => by simp only [pol, of_apply]; fun_prop) cg.matrix_transpose cg.neg
      (continuous_matrix fun _ _ => by simp only [pol, of_apply]; fun_prop), fun F x h => ?_⟩
  have : F.g = g x := by ext; simp [g, ← h.pos]
  dsimp only
  rw [← this, ← key F.q_nonneg h.quad, ← key F.q'_nonneg h.blur]; rfl

theorem exists_shape (R : ℝ) {η : ℝ} (p : 0 < η) : ∃ R', ∀ F x, Represents K F x → ‖x‖ ≤ R → η ≤ F.block.det → Shaped R' F := by
  obtain ⟨B, c, e⟩ := exists_block K
  have cK := (isCompact_closedBall (0 : Point k) R).inter_right (isClosed_le (continuous_const (y := η)) c.matrix_det)
  obtain ⟨R', H⟩ := cK.exists_bound_of_continuousOn (f := fun x i j => (B x i j, (B x).det⁻¹ * (B x).adjugate i j)) <|
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (c.matrix_elem i j).continuousOn.prodMk
      ((c.matrix_det.continuousOn.inv₀ fun _ m => (p.trans_le m.2).ne').mul (c.matrix_adjugate.matrix_elem i j).continuousOn)
  refine ⟨R', fun F x h l d => ?_⟩
  rw [Shaped]; rw [e F x h] at d ⊢
  exact ⟨(B x).det⁻¹ • (B x).adjugate, by simp [adjugate_mul, (p.trans_le d).ne'], fun i j =>
    norm_prod_le_iff.1 ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (H x ⟨by simpa, d⟩)))⟩

def SameCells (L : ℕ) (b b' : BlurredBall n n) : Prop := HasCells b L fun i => b'.fin (Pi.single i 1)

theorem mass_modulus (φ : Test (Fin n) ℝ) (R : ℝ) {η ε : ℝ} (pη : 0 < η) (pε : 0 < ε) : ∃ δ > 0, ∀ (b b' : BlurredBall n n) (x x'),
    Represents K b.toBallForms x ∧ ‖x‖ ≤ R ∧ η ≤ b.block.det → Represents K b'.toBallForms x' ∧ ‖x'‖ ≤ R ∧ η ≤ b'.block.det →
    SameCells (φ.level * φ.level) b b' → dist x x' < δ → |(∫ v, φ v ∂b.measure) - ∫ v, φ v ∂b'.measure| ≤ 3 * ε := by
  have lev := φ.hasLevel
  have pL := φ.level_pos
  generalize φ.level = L at lev pL
  have nL : (L : ℚ) ≠ 0 := by positivity
  obtain ⟨R', shape⟩ := exists_shape K R pη
  obtain ⟨C, pC, sep⟩ := exists_shaped n R'
  obtain ⟨C', pC', peetre⟩ := exists_peetre n (n + 1) C
  have fin : (range φ.slice).Finite := by
    obtain ⟨s, -, cover⟩ := (isCompact_lattice (ι := Fin n) (q := (L : ℚ)⁻¹)).elim_nhds_subcover (fun a => (· - a) ⁻¹' lattice (Fin n) L)
      fun a _ => ((isOpen_lattice nL).preimage (by fun_prop)).mem_nhds (by simp)
    refine ((s.finite_toSet.image φ.slice).insert 0).subset (range_subset_iff.2 fun y => (em' _).imp lev.slice_eq_zero fun m => ?_)
    obtain ⟨a, m, e⟩ := mem_iUnion₂.1 (cover m)
    exact ⟨a, m, (lev.slice_eq e).symm⟩
  let t (m : Fin n → ℤ) (i) : ℚ := (L : ℚ)⁻¹ * m i
  let term (f : SchwartzMap (Euc (Fin n)) ℝ) (m : Fin n → ℤ) (x : Point k) := exp (-π * ‖x.2.2 ⬝ᵥ K.e fun i => t m i‖ ^ 2) *
    ∫ ζ : ℂ, exp (-π * ‖ζ‖ ^ 2) * f (K.euc.symm (of x.1 *ᵥ K.e (fun i => t m i) + ζ • x.2.1))
  have cont (f m) : Continuous (term f m) := by
    have c : Continuous fun x : Point k => of x.1 := continuous_fst
    exact .mul (by fun_prop) (continuous_of_dominated (fun _ => by fun_prop) (fun _ => .of_forall fun _ =>
      norm_mul_le_of_le (norm_of_nonneg (exp_nonneg _)).le (f.norm_le_seminorm ℝ _)) 
      (Integrable.mul_const (.of_integral_ne_zero (by rw [GaussianFourier.integral_rexp_neg_mul_sq_norm pi_pos]; positivity)) _) (.of_forall fun _ => by fun_prop))
  have pS := φ.seminorm_nonneg (n + 1)
  let A := exp 2 * (n + 1).factorial * (C' * φ.seminorm (n + 1)) * (1 + L * C) ^ (n + 1)
  obtain ⟨s, tail⟩ := ((BlurredBall.summable_int_weight n).mul_left A).vanishing (Iic_mem_nhds pε)
  have approx {b : BlurredBall n n} {x} (h : Represents K b.toBallForms x ∧ ‖x‖ ≤ R ∧ η ≤ b.block.det) :
      |(∫ v, φ v ∂b.measure) - ∑ m ∈ s, term (φ.slice (b.fin (t m))) m x| ≤ ε := by
    obtain ⟨tr, le⟩ := sep _ (shape _ _ h.1 h.2.1 h.2.2)
    have e (f m) : term f m x = exp (-π * b.quad fun i => t m i) * ∫ v, f ((b.pos fun i => t m i) + v) ∂BallForms.gauss b.q' := by
      simp only [term]
      rw [h.1.quad, ← h.1.integral_blur (F := fun v => f (K.euc.symm (of x.1 *ᵥ K.e (fun i => t m i) + v))) (by fun_prop)]
      congr with v; rw [← h.1.pos, ← map_add]; exact congrArg f (K.euc.symm_apply_apply ((b.pos fun i => t m i) + v))
    have inj : Function.Injective t := fun _ _ e => by simpa [t, funext_iff, pL.ne'] using e
    have S : HasSum (fun m => term (φ.slice (b.fin (t m))) m x) _ := ((inj.hasSum_iff fun u no => mul_eq_zero_of_right _
      (integral_eq_zero_of_ae (.of_forall fun v => by_contra fun z => no ((b.fin_mem_lattice.1 (lev.support z)).imp fun _ => Eq.symm)))).2
        (b.hasSum_integral φ)).congr_fun fun m => e ..
    refine le_of_tendsto ((Tendsto.sub_const S _).abs) ((eventually_ge_atTop s).mono fun u l => ?_)
    rw [← Finset.sum_sdiff_eq_sub l]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun m _ => ?_).trans (tail _ Finset.sdiff_disjoint))
    have l := le fun i => t m i
    grw [e, abs_mul, abs_exp, peetre b.q'_nonneg tr (f := φ.slice _) fun v => φ.le_seminorm _ (vec v (b.fin (t m))), ← sq_sqrt (b.zero_le_quad _)]
    have py := sqrt_nonneg (b.quad fun i => t m i)
    have px := norm_nonneg (b.pos fun i => t m i)
    generalize √(b.quad fun i => t m i) = y at l py
    generalize ‖b.pos fun i => t m i‖ = r at l px
    have h₁ : 1 + ‖fun i => (m i : ℝ)‖ ≤ (1 + L * C) * ((1 + y) * (1 + r)) := by
      grw [show (fun i => (m i : ℝ)) = (L : ℝ) • fun i => (t m i : ℝ) by ext; simp [t, pL.ne'], norm_smul_of_nonneg L.cast_nonneg, l]
      nlinarith [show 0 ≤ L * C * (1 + y * r) + y * r by positivity]
    have h₂ : exp (-π * y ^ 2) ≤ exp 2 * (n + 1).factorial / (1 + y) ^ (n + 1) := by
      grw [le_div_iff₀ (by positivity), ← div_le_iff₀ (by positivity), mul_div_assoc, pow_div_factorial_le_exp _ (by positivity), ← exp_add]
      gcongr; nlinarith [two_le_pi, sq_nonneg (y - 1), sq_nonneg y]
    grw [h₁, h₂, mul_pow, mul_pow]; exact le_of_eq (by simp only [A]; field_simp)
  obtain ⟨ε', pε', lt⟩ := exists_pos_mul_lt pε s.card
  obtain ⟨δ, pδ, H⟩ := (fin.eventually_all.2 fun f _ => s.eventually_all.2 fun m _ =>
    have ⟨δ, p, h⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall 0 R).uniformContinuousOn_of_continuous (cont f m).continuousOn) ε' pε'
    (eventually_le_nhds p).mono fun d l x a x' b (k : dist x x' < d) => h x a x' b (k.trans_le l)).exists_gt
  refine ⟨δ, pδ, fun b b' x x' h h' cells near => ?_⟩
  have same (m) : φ.slice (b.fin (t m)) = φ.slice (b'.fin (t m)) := lev.slice_eq <| by
    rw [show t m = (L : ℚ)⁻¹ • ∑ i, m i • Pi.single i 1 by ext; simp [t, Pi.single_apply], map_smul, map_smul, ← smul_sub,
      smul_mem_lattice_iff (inv_ne_zero nL), inv_inv, ← Nat.cast_mul, map_sum, map_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => by rw [map_zsmul, map_zsmul, ← smul_sub]; exact zsmul_mem (cells i) _
  have a := abs_le.1 (approx h)
  have a' := abs_le.1 (approx h')
  have := abs_le.1 (dist_sum_sum_le_of_le s fun m i =>
    (H _ (mem_range_self (b.fin (t m))) m i x (by simpa using h.2.1) x' (by simpa using h'.2.1) near).le)
  simp only [← same] at a'
  rw [Finset.sum_const, nsmul_eq_mul] at this
  rw [abs_le]; constructor <;> linarith

structure Tamed (j : ℕ) (N R : ℝ) (c : Chain n) (b : BlurredBall n n) (x : Point k) : Prop where
  blurred : c.IsSmoothedChain b
  tempered : Tempered j N c
  label : ∃ a, Represents K (b.flow a).toBallForms x
  le : ‖x‖ ≤ R
  second : c.mirror.z ≤ 4 * c.z

theorem exists_modulus (φ : Exponent n) (j : ℕ) (N R : ℝ) {ε : ℝ} (pε : 0 < ε) : ∃ δ > 0, ∀ {c c' b b' x x'},
    Tamed K j N R c b x → Tamed K j N R c' b' x' → SameCells (φ.val.level * φ.val.level) b b' → dist x x' < δ →
    |c.G φ.val / c.z - c'.G φ.val / c'.z| ≤ ε := by
  obtain ⟨φ, at0, zero⟩ := φ
  obtain ⟨R', shape⟩ := exists_shape K R (η := 16⁻¹) (by simp)
  obtain ⟨B, cB, eB⟩ := exists_block K
  obtain ⟨D, pD, hD⟩ := ((isCompact_closedBall 0 R).image cB.matrix_det.sqrt).isBounded.exists_pos_norm_le
  obtain ⟨l, A, -, gauge⟩ := Test.gauge_mirror_le (Fin n) j
  obtain ⟨m, H⟩ := exists_decay n (max j l) (max |N| (|N| * |A| * D))
  obtain ⟨C, T₀, decay⟩ := H _ φ.level_pos.ne' (max 4 R') (max (φ.seminorm m) ((Test.mirror φ).seminorm m))
  have det {c b x} (h : Tamed K j N R c b x) (a) : 16⁻¹ ≤ (b.flow a).block.det := by
    have := h.second
    rw [h.1.mirror_z, div_le_iff₀ (sqrt_pos.2 h.1.det_pos)] at this
    have := (le_sqrt' (x := 4⁻¹) (y := b.block.det) (by simp)).1 (by nlinarith [h.1.z_pos])
    rw [Chain.SmoothedBallAction.det_flow]; linarith
  replace decay {c b x a} (h : Tamed K j N R c b x) (r : Represents K (b.flow a).toBallForms x) := by
    have z := h.1.z_pos
    have z' := c.mirror.z_nonneg
    refine decay (a := a) h.1 (fun ψ => ?_) (fun ψ => ?_) (by grw [h.second, ← le_max_left])
      ((shape _ _ r h.le (det h a)).imp fun _ k => ⟨k.1, fun i j => (k.2 i j).imp le_max_of_le_right le_max_of_le_right⟩)
      φ dvd_rfl at0 zero (le_max_left ..) (le_max_right ..)
    · have := ψ.gauge_nonneg j
      grw [h.tempered ψ, ← ψ.gauge_mono (le_max_left j l), ← le_max_left |N|, ← le_abs_self N]
    have := ψ.gauge_nonneg l
    have := (Test.mirror ψ).gauge_nonneg j
    have e : c.z ≤ D * c.mirror.z := by
      grw [← le_of_abs_le (hD _ ⟨x, by simpa using h.le, rfl⟩), h.1.mirror_z]
      dsimp only; rw [← eB _ _ r, Chain.SmoothedBallAction.det_flow, mul_div_cancel₀ _ (sqrt_pos.2 h.1.det_pos).ne']
    rw [Chain.mirror_G]
    calc _ ≤ |N| * (|A| * ψ.gauge l) * (D * c.mirror.z) := (h.tempered _).trans (by gcongr; exacts [le_abs_self N, by grw [gauge, ← le_abs_self A]])
      _ ≤ _ := by grw [← ψ.gauge_mono (le_max_right j l), ← le_max_right |N|]; exact le_of_eq (by ring)
  obtain ⟨C', lC, pC⟩ := ((eventually_ge_atTop C).and (eventually_gt_atTop 0)).exists
  obtain ⟨T, pT, lT, small⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop T₀).and
    ((tendsto_id.const_div_atTop (6 * C' * π)).eventually_le_const pε))).exists
  let flow (v : ℝ × Point k) := rescale (exp v.1) (exp (-v.1)) v.2
  have cf : Continuous flow := by simp only [flow, rescale]; fun_prop
  have cK := (isCompact_Icc (a := -T) (b := T)).prod (isCompact_closedBall (0 : Point k) R)
  obtain ⟨S, hS⟩ := cK.exists_bound_of_continuousOn cf.continuousOn
  obtain ⟨η, pη, mass⟩ := mass_modulus K φ S (η := 16⁻¹) (ε := C' / T ^ 2) (by simp) (by positivity)
  refine (Metric.uniformContinuousOn_iff.1 (cK.uniformContinuousOn_of_continuous cf.continuousOn) η pη).imp
    fun δ k => ⟨k.1, fun {c c' b b' x x'} h h' cells near => ?_⟩
  have total {c b x} (h : Tamed K j N R c b x) (a : ℝ) :
      Integrable (fun τ => ∫ v, φ v ∂(b.flow (τ + a)).measure) ∧ c.G φ / c.z = ∫ τ, ∫ v, φ v ∂(b.flow (τ + a)).measure := by
    have z := h.1.z_pos
    obtain ⟨i, e⟩ := Entry.hasTotal_mass c 1 zero
    simp only [at0, zero_mul, sub_zero, c.mass_apply, h.1.measure_eq, h.1.tailPart_eq_zero, LinearMap.zero_apply] at i e
    refine ⟨((integrable_comp_div_iff (fun τ => ∫ v, φ v ∂(b.flow τ).measure) z.ne').1 i).comp_add_right a, ?_⟩
    rw [← e, Measure.integral_comp_div fun τ => ∫ v, φ v ∂(b.flow τ).measure, integral_add_right_eq_self fun τ => ∫ v, φ v ∂(b.flow τ).measure]
    simp [abs_of_pos z, z.ne']
  obtain ⟨a, r⟩ := h.label
  obtain ⟨a', r'⟩ := h'.label
  rw [(total h a).2, (total h' a').2, ← integral_sub (total h a).1 (total h' a').1]
  refine (norm_integral_le_of_norm_le ((integrable_inv_one_add_sq.comp_div pT.ne').const_mul (6 * C' / T ^ 2)) (G := ℝ) (.of_forall fun τ => ?_)).trans ?_
  · obtain l | l := le_total |τ| T
    · have m {c b x} (h : Tamed K j N R c b x) : (τ, x) ∈ Icc (-T) T ×ˢ Metric.closedBall 0 R := ⟨abs_le.1 l, by simpa using h.le⟩
      have good {c b x a} (h : Tamed K j N R c b x) (r : Represents K (b.flow a).toBallForms x) :
          Represents K (b.flow (τ + a)).toBallForms (flow (τ, x)) := by rw [← Chain.SmoothedBallAction.flow_flow]; exact r.flow τ
      refine (mass _ _ _ _ ⟨good h r, hS _ (m h), det h _⟩ ⟨good h' r', hS _ (m h'), det h' _⟩ cells (k.2 _ (m h) _ (m h') (by simpa))).trans ?_
      grw [div_pow, ← sq_abs τ, l]; exact le_of_eq (by field_simp; norm_num)
    have pτ := pT.trans_le l
    grw [norm_sub_le, norm_eq_abs, norm_eq_abs, decay h r τ (lT.trans l), decay h' r' τ (lT.trans l), lC, div_pow, ← sq_abs τ]
    field_simp; nlinarith
  · rw [integral_const_mul, Measure.integral_comp_div fun x => (1 + x ^ 2)⁻¹, integral_univ_inv_one_add_sq, abs_of_pos pT]
    exact le_of_eq_of_le (by simp; field_simp) small

end FormsAsCovers.Infinity.Patch
