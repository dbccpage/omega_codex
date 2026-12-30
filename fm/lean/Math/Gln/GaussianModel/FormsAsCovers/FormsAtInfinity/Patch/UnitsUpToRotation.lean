import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.UniformContinuity
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.PolytopeVolume

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand Grand.𝔸 FormsAsCovers.Graph Set Filter Topology
open Grand.Limit hiding Tame
open Matrix hiding vec
open Complex (I)

variable {n k : ℕ} {K : Complexify n k} {x : Point k}

theorem Represents.rescale {b : BlurredBall n n} (h : Represents K b.toBallForms x) {c d : ℂ} (o : ‖c * d‖ = 1) :
    ∃ a, Represents K (b.flow a).toBallForms (Infinity.rescale c d x) := by
  rw [norm_mul] at o
  have pc := (norm_nonneg c).lt_of_ne' (left_ne_zero_of_mul_eq_one o)
  have r := h.flow (Real.log ‖c‖)
  rw [Real.exp_neg, Real.exp_log pc, inv_eq_of_mul_eq_one_right o] at r
  refine ⟨_, r.pos, fun v => (r.quad v).trans (by simp [Infinity.rescale]), fun ξ => (r.blur ξ).trans ?_⟩
  have e (c : ℂ) : ξ ⬝ᵥ K.e.symm (c • x.2.1) = c.re * (ξ ⬝ᵥ K.e.symm x.2.1) + c.im * (ξ ⬝ᵥ K.e.symm (I • x.2.1)) := by
    conv_lhs => rw [← c.re_add_im, add_smul, mul_smul]
    simp
  generalize ξ ⬝ᵥ K.e.symm (I • x.2.1) = v at e
  simp only [Infinity.rescale, smul_smul, e]
  simp [mul_pow, Complex.sq_norm, Complex.normSq_apply]; ring

def turn (θ : Circle) (x : Point k) : Point k := ((θ : ℂ) • x.1, (θ : ℂ) • x.2.1, x.2.2)

variable (K) in
theorem exists_turns : ∃ g : Circle → GL (Fin n) 𝔸, Continuous g ∧ g 1 = 1 ∧ ∀ θ {c : Chain n} {b : BlurredBall n n} {a x}, c.IsSmoothedChain b →
    Represents K (b.flow a).toBallForms x → ∃ (b' : BlurredBall n n) (a' : ℝ), (g θ • c).IsSmoothedChain b' ∧ b'.gf = b.gf ∧
      Represents K (b'.flow a').toBallForms (turn θ x) ∧ b'.block.det = b.block.det := by
  let M (θ : Circle) : Matrix (Fin n) (Fin n) ℝ := (θ : ℂ).re • 1 + (θ : ℂ).im • K.J
  have e (θ : Circle) (v) : K.e (M θ *ᵥ v) = (θ : ℂ) • K.e v := by
    conv_rhs => rw [← (θ : ℂ).re_add_im, add_smul, mul_smul]
    simp [M, add_mulVec, smul_mulVec]
  let R : Circle →* GL (Fin n) ℝ := MonoidHom.toHomUnits ⟨⟨M, by simp [M]⟩, fun _ _ => ext_iff_mulVec.2 fun v => K.e.injective (by
    simp only [← mulVec_mulVec, e, Circle.coe_mul, mul_smul])⟩
  have cont : Continuous fun θ => (Chain.join (R θ) 1).1 := continuous_matrix fun i j =>
    Continuous.prodMk (f := fun θ => M θ i j) (.matrix_elem (by fun_prop) i j) (continuous_const (y := ((1 : Matrix (Fin n) (Fin n) Zhat) i j : 𝔸f)))
  refine ⟨fun θ => Chain.join (R θ) 1, Units.continuous_iff.2 ⟨cont, cont.comp continuous_inv⟩, ?_, fun θ c b a x h r => ?_⟩
  · dsimp only; rw [map_one]; refine Units.ext (Matrix.ext fun i j => ?_)
    change ((1 : Matrix (Fin n) (Fin n) ℝ) i j, ((1 : Matrix (Fin n) (Fin n) Zhat) i j : 𝔸f)) = _
    simp only [Units.val_one, Matrix.one_apply]; split_ifs <;> rfl
  have h' := h.smul (R θ) 1
  generalize c.G _ / c.z = s at h'
  refine ⟨_, a - s, h', Matrix.one_mul _, ?_, ?_⟩
  · rw [Chain.SmoothedBallAction.act_flow, Chain.SmoothedBallAction.flow_flow, sub_add_cancel]
    generalize b.flow a = b at r
    have e' (v) : M θ *ᵥ K.e.symm v = K.e.symm ((θ : ℂ) • v) := K.e.injective (by rw [e]; simp)
    refine ⟨fun v => ?_, r.quad, fun ξ => ?_⟩
    · change K.e ((M θ * b.g) *ᵥ v) = ((θ : ℂ) • of x.1) *ᵥ _
      rw [← mulVec_mulVec, e, r.pos, smul_mulVec]
    · refine (quad_mul b.q' (M θ)ᵀ ξ).trans ?_
      simp only [r.blur, mulVec_transpose, ← dotProduct_mulVec, e', turn, smul_comm I]
  have one : (M θ).det = 1 := by
    have := congrArg LinearMap.det (show ((θ : ℂ) • 1 : Vec k →ₗ[ℂ] _).restrictScalars ℝ = K.e ∘ₗ toLin' (M θ) ∘ₗ K.e.symm from LinearMap.ext fun v => by simp [e])
    rw [LinearMap.det_conj, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply] at this
    simpa using this.symm
  rw [← Chain.SmoothedBallAction.det_flow b s]
  generalize b.flow s = b
  rw [show (b.act (R θ) 1).block = fromBlocks 1 0 0 (M θ) * b.block * fromBlocks 1 0 0 (M θ)ᵀ by
    change fromBlocks b.q (M θ * b.g)ᵀ (-(M θ * b.g)) (M θ * b.q' * (M θ)ᵀ) = _
    simp [BallForms.block, fromBlocks_multiply]]
  simp [one]

variable {d : ℕ} {P ι : Type} [Fintype ι] [Meets d P] [TopologicalSpace P] [DiscreteTopology P] {A : units P} {κ : Fn A} {Θ : Graph.Cycle P}

theorem HasUnits.still {c : P → Chain n} (hc : HasUnits c) (nef : NefOn A {p | κ p ≠ 0} Θ) (pos : ∀ p, 0 ≤ κ p) {y : P → ℝ}
    (y₁ : Limiting Θ κ y) (y₂ : Limiting Θ κ (y · ^ 2)) {X : ι → Fn A} (mX : ∀ i, X i ∈ constants κ Θ) {N : ℝ}
    {Φ : (ι → ℝ) × ℝ → Point k} (cΦ : Continuous Φ)
    (h : ∀ p, κ p ≠ 0 → (fib A p = (c p).z ∧ majorant p ≤ N * fib A p ∧ (c p).mirror.z ≤ 4 * (c p).z) ∧
      ∃ (θ : Circle) (b : BlurredBall n n) (a : ℝ), (c p).IsSmoothedChain b ∧ Represents K (b.flow a).toBallForms (turn θ (Φ ((X · p), y p))))
    (φ : Exponent n) : (fun p => (c p).G φ.val / fib A p) ∈ Still κ Θ := by
  obtain ⟨g, cg, g1, act⟩ := exists_turns K
  obtain ⟨D, -, B, oB, dist⟩ := Test.LevelSeminormBound.of_compact (isCompact_range cg.inv)
  obtain ⟨j, C, bound⟩ := hc.bound
  have pB : 0 < B := by linarith
  have nL : ((φ.val.level * φ.val.level : ℕ) : ℚ) ≠ 0 := by have := φ.val.level_pos; positivity
  obtain ⟨s, -, cover⟩ := (isCompact_lattice (ι := Fin n) (q := 1)).elim_nhds_subcover
    (fun a => (· - a) ⁻¹' lattice (Fin n) (φ.val.level * φ.val.level : ℕ)) fun a _ => ((isOpen_lattice nL).preimage (by fun_prop)).mem_nhds (by simp)
  obtain ⟨F, -, near⟩ := y₁ 1 one_pos
  let S := Metric.closedBall (0 : ι → ℝ) ‖X‖ ×ˢ Metric.closedBall (0 : ℝ) (‖F‖ + 1)
  have mS (p) (ne : κ p ≠ 0) : ((X · p), y p) ∈ S := ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    ((X i).abs_le p).trans (norm_le_pi_norm X i)), mem_closedBall_zero_iff.2 ((norm_le_norm_add_norm_sub' _ (F p)).trans (add_le_add (F.abs_le p) (near p ne)))⟩
  have cK : IsCompact (univ ×ˢ S : Set (Circle × _)) := isCompact_univ.prod ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
  have cT : ContinuousOn (fun v : Circle × _ => turn v.1 (Φ v.2)) (univ ×ˢ S) := Continuous.continuousOn (by unfold turn; fun_prop)
  obtain ⟨R, hR⟩ := cK.exists_bound_of_continuousOn cT
  obtain ⟨l, N', temp⟩ : ∃ l N', ∀ θ p, κ p ≠ 0 → Tempered l N' (g θ • c p) := by
    obtain ⟨l, E, -, gauge⟩ := Test.gauge_mirror_le (Fin n) 0
    refine ⟨max j l, |C| * (D * B) ^ j * |N| * (1 + (Chain.origin n).gauge j + |E| * (Test.mirror (Chain.origin n)).gauge j), fun θ p ne ψ => ?_⟩
    have z := (c p).z_nonneg
    have key (ψ : Test (Fin n) ℝ) : |(c p).G ((g θ)⁻¹ • ψ)| ≤ |C| * ((D * B) ^ j * ψ.gauge j) * (|N| * (c p).z) := (bound _ p).trans <| by
      have := ψ.gauge_nonneg j; have := ((g θ)⁻¹ • ψ).gauge_nonneg j; have := majorant_pos p
      gcongr
      exacts [le_abs_self C, (dist _ ⟨θ, rfl⟩).gauge_le (fun _ => rfl) j, by grw [(h p ne).1.2.1, (h p ne).1.1, ← le_abs_self N]]
    have := ψ.gauge_nonneg l; have := ψ.gauge_nonneg (max j l)
    have := (Chain.origin n).gauge_nonneg j; have := (Test.mirror (Chain.origin n)).gauge_nonneg j
    have h₁ : |ψ 0| ≤ ψ.gauge (max j l) := ψ.norm_le_gauge _ 0
    have h₂ : |∫ x, ψ x| ≤ |E| * ψ.gauge (max j l) := by
      grw [← Test.mirror_apply_zero, ← Real.norm_eq_abs, Test.norm_le_gauge _ 0, gauge, ← ψ.gauge_mono (le_max_right j l), ← le_abs_self E]
    grw [Chain.smul_G, Chain.smul_z, abs_sub, abs_sub, abs_mul, abs_mul, key, key, key, h₁, h₂, ψ.gauge_mono (le_max_left j l)]
    exact le_of_eq (by ring)
  have val (θ p) : (g θ • c p).G φ.val = (c p).G ((g θ)⁻¹ • φ.val) := by rw [Chain.smul_G, φ.2, φ.3]; simp
  have (p : P) (ne : κ p ≠ 0) : ∃ (ph : Circle) (cls : Fin n → s), ∀ θ, ∃ b, Tamed K l N' R (g θ • c p) b (turn (θ * ph) (Φ ((X · p), y p))) ∧
      HasCells b (φ.val.level * φ.val.level) (cls ·) := by
    obtain ⟨⟨-, -, four⟩, ph, b, a, hb, r⟩ := h p ne
    have (i : Fin n) : ∃ a : s, b.fin (Pi.single i 1) - a.1 ∈ lattice (Fin n) (φ.val.level * φ.val.level : ℕ) := by simpa using cover (fin_single_mem b i)
    choose cls cells using this
    refine ⟨ph, cls, fun θ => ?_⟩
    obtain ⟨b', a', hb', gf, r', det⟩ := act θ hb r
    exact ⟨b', ⟨hb', temp θ p ne, ⟨a', by simpa only [turn, Circle.coe_mul, mul_smul] using r'⟩, hR (_, _) ⟨trivial, mS p ne⟩,
      by rwa [hb'.mirror_z, det, Chain.smul_z, ← hb.mirror_z]⟩, by simpa only [HasCells, BlurredBall.fin_apply, gf] using cells⟩
  have _ : Nonempty s := have ⟨a, m, _⟩ := mem_iUnion₂.1 (cover (zero_mem _)); ⟨a, m⟩
  choose! ph cls tamed using this
  choose f hf using fun θ => Fn.exists_fn_eq_clip_div_fib (A := A) (.of_unit (hc.unit ((g θ)⁻¹ • φ.val))) (abs_nonneg (N' * φ.val.gauge l))
  have ef (θ p) (ne : κ p ≠ 0) : f θ p = (c p).G ((g θ)⁻¹ • φ.val) / fib A p := (hf θ p).trans <| clamp_eq_self_of_abs_le <| by
    have z := (c p).z_nonneg
    rw [(h p ne).1.1, abs_div, abs_of_nonneg z]
    exact div_le_of_le_mul₀ z (abs_nonneg _) (by grw [← val, temp θ p ne _, Chain.smul_z, ← le_abs_self])
  refine ⟨f 1, mem_constants_of_turns nef pos y₁ y₂ mX cls ph (fun θ p => hf θ p ▸ abs_clip_le (abs_nonneg _))
    (fun θ => DFunLike.ext _ _ fun u => ?_) fun ε pε => ?_, fun p ne => by simp [ef 1 p ne, g1]⟩
  · rw [lap_apply, meet_comm, meet_apply, kl_apply (f θ), kl_mul_cl (f θ).divisor (.of_unit (hc.unit _)) fun p l ne => by
      rw [ef θ p (left_ne_zero_of_mul ne), mul_div_cancel₀ _ l.ne'], cl_unit (hc.unit _)]; simp
  obtain ⟨η, pη, modulus⟩ := exists_modulus K φ l N' R pε
  refine (Metric.uniformContinuousOn_iff.1 (cK.uniformContinuousOn_of_continuous cT) η pη).imp fun δ H => ⟨H.1, fun p q θ θ' np nq e l₁ l₂ l₃ => ?_⟩
  obtain ⟨b, t, cells⟩ := tamed p np θ
  obtain ⟨b', t', cells'⟩ := tamed q nq θ'
  simpa only [ef _ _ np, ef _ _ nq, val, Chain.smul_z, (h p np).1.1, (h q nq).1.1] using modulus t t'
    (fun i => by simpa [e] using sub_mem (cells i) (cells' i))
    (H.2 (_, _) ⟨trivial, mS p np⟩ (_, _) ⟨trivial, mS q nq⟩ (max_lt l₃ (max_lt ((dist_pi_lt_iff H.1).2 l₁) l₂)))

end FormsAsCovers.Infinity.Patch
