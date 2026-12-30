import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.LeafPoint
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.AffineCharts

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand Grand.𝔸 FormsAsCovers.Graph Set Filter Topology Real
open Grand.Limit hiding Tame
open Matrix hiding vec

variable {n k : ℕ} (K : Complexify n k)

theorem offset_le {x : Point k} {r : ℝ} (p : 0 ≤ r) :
    offset x ≤ r ↔ (∀ a b, ‖(of x.1 - 1) a b‖ ≤ r) ∧ ∀ a b, ‖x.2.1 a‖ * ‖x.2.2 b‖ ≤ r := by
  simp only [offset, Prod.dist_eq, max_le_iff, dist_pi_le_iff p]
  simp [dist_eq_norm, matrices, one_apply]

theorem norm_dot_le {ι : Type} [Fintype ι] {u v : ι → ℂ} {r : ℝ} (h : ∀ i, ‖u i‖ ≤ r) : ‖u ⬝ᵥ v‖ ≤ Fintype.card ι * (r * ‖v‖) :=
  (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (h i) (norm_le_pi_norm v i)).trans (by simp)

theorem offset_spec (x : Point k) : (∀ v, ‖of x.1 *ᵥ v - v‖ ≤ k * (offset x * ‖v‖)) ∧ ‖x.2.2‖ * ‖x.2.1‖ ≤ offset x := by
  have p : 0 ≤ offset x := dist_nonneg
  obtain ⟨g, u⟩ := (offset_le p).1 le_rfl
  constructor
  · intro v
    nth_rw 2 [← one_mulVec v]
    rw [← sub_mulVec, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun a => (norm_dot_le (g a)).trans (by simp)
  · rw [← norm_smul_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg p]
    intro a
    rw [Pi.smul_apply, norm_smul_of_nonneg (norm_nonneg _), mul_comm, ← norm_smul, pi_norm_le_iff_of_nonneg p]
    simpa using u a

theorem exists_comparable : ∃ C > 0, ∀ {c : Chain n} {b : BlurredBall n n} {x}, Represents K b.toBallForms x →
    (c.IsSmoothedChain b → InPatch c (C * offset x) b) ∧ (∀ ε, InPatch c ε b → offset x ≤ C * ε) ∧ rho b ≤ C * (‖x.2.2‖ * ‖x.2.1‖) := by
  obtain ⟨L, pL, hL⟩ := K.euc.toContinuousLinearMap.bound
  obtain ⟨M, pM, hM⟩ := K.euc.symm.toContinuousLinearMap.bound
  replace hL : ∀ v, ‖K.euc v‖ ≤ L * ‖v‖ := hL
  replace hM : ∀ v, ‖K.euc.symm v‖ ≤ M * ‖v‖ := hM
  obtain ⟨C, pC, c₁, c₂, c₃, c₄⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (M * k * L)).and
    ((eventually_ge_atTop (√n * k * L * (2 * M))).and ((eventually_ge_atTop (L * n * M)).and (eventually_ge_atTop (L * (n * M))))))).exists
  refine ⟨C, pC, fun {c b x} h => ?_⟩
  have pos (v : Euc (Fin n)) : K.euc (b.pos v - v) = of x.1 *ᵥ K.euc v - K.euc v := by rw [map_sub]; exact congrArg (· - _) (h.pos v)
  have tr : b.q'.trace = ‖K.euc.symm x.2.1‖ ^ 2 + ‖K.euc.symm (Complex.I • x.2.1)‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => .trans (by simp) ((h.blur (Pi.single i 1)).trans (by simp; rfl))
  have p : 0 ≤ offset x := dist_nonneg
  refine (fun near l back => ⟨fun hb => ⟨hb, near, le_trans l (by grw [(offset_spec x).2])⟩, back, l⟩) (fun i => ?_) ?_ fun ε (m : InPatch c ε b) => ?_
  · have := hM (K.euc (b.pos (EuclideanSpace.single i 1) - EuclideanSpace.single i 1))
    grw [K.euc.symm_apply_apply, pos, (offset_spec x).1, hL] at this
    grw [← c₁]; exact this.trans_eq (by simp; ring)
  · have h₁ : √b.q.trace ≤ √n * (k * (‖x.2.2‖ * L)) := by
      rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt n.cast_nonneg, trace_eq]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans (by rw [Finset.card_fin, nsmul_eq_mul])
      rw [h.quad]; gcongr
      grw [norm_dot_le (norm_le_pi_norm x.2.2), show ‖K.e (Pi.single i 1)‖ ≤ _ from hL (EuclideanSpace.single i 1)]; simp
    have h₂ : √b.q'.trace ≤ 2 * (M * ‖x.2.1‖) := by
      grw [sqrt_le_left (by positivity), tr, hM, hM, norm_smul, Complex.norm_I]; linarith [sq_nonneg (M * ‖x.2.1‖)]
    grw [rho, h₁, h₂, ← c₂]; exact le_of_eq (by ring)
  have pε := (rho_pos m.1).trans_le m.small
  refine (offset_le (by positivity)).2 ⟨fun a j => ?_, fun a j => ?_⟩
  · have := hL (b.pos (K.euc.symm (Pi.single j 1)) - K.euc.symm (Pi.single j 1))
    grw [pos, K.euc.apply_symm_apply, m.norm_sub_le, hM, ← norm_le_pi_norm (_ - _) a] at this
    grw [← c₃]
    exact le_of_eq_of_le (by simp [one_apply, Pi.single_apply]) (this.trans_eq (by simp [Pi.norm_single]; ring))
  have h₁ : ‖x.2.1 a‖ ≤ L * √b.q'.trace := by
    grw [norm_le_pi_norm, ← K.euc.apply_symm_apply x.2.1, hL]; gcongr; exact le_sqrt_of_sq_le (by simp [tr])
  have h₂ : ‖x.2.2 j‖ ≤ n * (M * √b.q.trace) := by
    have : x.2.2 j = x.2.2 ⬝ᵥ K.e (K.e.symm (Pi.single j 1)) := by simp
    rw [this, pi_eq_sum_univ' (K.e.symm _), map_sum, dotProduct_sum]
    refine (norm_sum_le_of_le _ (n := fun _ => M * √b.q.trace) fun i _ => ?_).trans (by simp)
    rw [map_smul, dotProduct_smul, norm_smul]
    gcongr
    · exact (PiLp.norm_apply_le _ i).trans ((hM _).trans (by simp [Pi.norm_single]))
    · refine le_sqrt_of_sq_le ?_
      rw [← h.quad, trace_eq]
      exact Finset.single_le_sum (f := fun i => b.quad (Pi.single i 1)) (fun _ _ => b.zero_le_quad _) (Finset.mem_univ i)
  grw [h₁, h₂, ← c₄, ← m.small, rho]; exact le_of_eq (by ring)

variable (k) in
theorem eventually_leafPatch {ρ : ℝ} (pρ : 0 < ρ) : ∀ᶠ δ in 𝓝 0, ∀ x : Point k, offset x ≤ δ → Tame x →
    x ∈ leafPatch k 2 ρ ∧ 9 / 10 ≤ ‖detAt x‖ := by
  obtain ⟨r, pr, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <|
    (Continuous.tendsto (f := fun g : Fin k → Fin k → ℂ => ‖(of g).det‖) (Continuous.matrix_det continuous_id).norm
      (of.symm 1)).eventually_const_le (u := 9 / 10) (by norm_num)
  have T : Tendsto (fun δ : ℝ => k * δ) (𝓝 0) (𝓝 0) := by simpa using (continuous_const_mul (k : ℝ)).tendsto 0
  filter_upwards [eventually_le_nhds pr, eventually_le_nhds one_pos, T.eventually_le_const pρ, T.eventually_le_const one_half_pos]
    with δ l₁ l₂ l₃ l₄ x l tame
  refine ⟨⟨tame, ⟨?_, fun v => ?_⟩, ?_⟩, H ((le_max_left ..).trans (l.trans l₁))⟩
  · simp only [pi_norm_le_iff_of_nonneg zero_le_two]
    intro a b
    have := norm_add_le_of_le (((offset_le zero_le_one).1 (l.trans l₂)).1 a b)
      (show ‖(1 : Matrix _ _ ℂ) a b‖ ≤ 1 by rw [one_apply]; split_ifs <;> simp)
    simpa [one_add_one_eq_two] using this
  · have := (offset_spec x).1 v
    grw [l, ← mul_assoc, l₄] at this
    linarith [norm_le_insert (of x.1 *ᵥ v) v]
  · have : len x.2.1 ≤ k * ‖x.2.1‖ := (sqrt_le_left (by positivity)).2 <| by
      grw [Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _, Pi.sum_norm_apply_le_norm]; simp
    grw [this, mul_left_comm, (offset_spec x).2, l, l₃]

theorem norm_coords_le {ρ : ℝ} {x : Point k} (m : x ∈ leafPatch k 2 ρ) : ‖coords x‖ ≤ max 2 (ρ ^ 2) := by
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (le_max_of_le_left m.2.1.1) (max_le_max ?_ ?_) <;>
    simp only [pi_norm_le_iff_of_nonneg zero_le_two, pi_norm_le_iff_of_nonneg (sq_nonneg ρ), coords, norm_div, norm_mul, norm_star,
      norm_pow, Complex.norm_real, norm_eq_abs, sq_abs]
  · have l (a) : ‖x.2.1 a‖ ≤ len x.2.1 := le_sqrt_of_sq_le (Finset.single_le_sum (fun a _ => sq_nonneg ‖x.2.1 a‖) (Finset.mem_univ a))
    exact fun a b => (div_le_one_of_le₀ (by rw [sq]; exact mul_le_mul (l a) (l b) (norm_nonneg _) (sqrt_nonneg _)) (sq_nonneg _)).trans one_le_two
  · have : 0 ≤ len x.2.1 := sqrt_nonneg _
    intro a b; grw [← m.2.2, norm_le_pi_norm _ a, norm_le_pi_norm _ b]; exact le_of_eq (by ring)

set_option maxHeartbeats 600000 in
theorem exists_sheet [NeZero n] {ρ L r : ℝ} {M₀ M : ℕ} (pol : Polarises k 2 ρ L M₀) [NeZero M] (hM : M₀ ≤ M) (pr : 0 < r) : ∃ δ > 0,
    ∀ {d : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] [DiscreteTopology P] {c : P → Chain n} {A : units P}, HasUnits c →
    (∀ p, IsComplex K (c p)) → (∀ p, fib A p = (c p).z) → ∀ {y : Fin n → Fin n → 𝔸f}, (∀ i, y i ∈ lattice (Fin n) 1) → ∀ x : P → Point k,
    ∃ Z : Sheet k A, Z.δ = δ ∧ (∀ p ∈ Z.S, OnLeaf K (c p) M y (Z.pt p) ∧ offset (Z.pt p) ≤ r) ∧
      ∀ p, OnLeaf K (c p) M y (x p) → offset (x p) ≤ Z.δ → p ∈ Z.S ∧ Z.pt p = x p := by
  obtain ⟨C, pC, comp⟩ := exists_comparable K
  obtain ⟨ε₀, p₀, leaf⟩ := exists_leaf K
  obtain ⟨ε₁, p₁, uniq⟩ := exists_pos_mul_lt (show (0 : ℝ) < 5⁻¹ by simp) n
  obtain ⟨δ₁, q₁, C₁, tent⟩ := exists_tent' n p₁
  have T : Tendsto (fun δ : ℝ => C * δ) (𝓝 0) (𝓝 0) := by simpa using (continuous_const_mul C).tendsto 0
  obtain ⟨ε, pε, l₀, l₁, l₂, l₃, good, lr⟩ := ((eventually_le_nhds p₀).and ((eventually_le_nhds p₁).and ((eventually_le_nhds q₁).and
    ((eventually_le_nhds (exp_pos (-C₁ - 1))).and (T.eventually ((eventually_leafPatch k pol.pos).and (eventually_le_nhds pr))))))).exists_gt
  obtain ⟨δ₂, q₂, C₂, tent₂⟩ := exists_tent' n pε
  obtain ⟨δ, pδ, m₁, m₂, m₃⟩ := ((T.eventually_le_const pε).and ((T.eventually_le_const q₂).and (T.eventually_le_const (exp_pos (-C₂ - 1))))).exists_gt
  refine ⟨δ, pδ, fun {_ P _ _ _ c A} hc complex hA y hy x => ?_⟩
  obtain ⟨_, _, tent⟩ := tent hc
  obtain ⟨_, _, tent₂⟩ := tent₂ hc
  let S := {p | ∃ b, InPatch (c p) ε b ∧ HasCells b M y}
  have small {p b x} (r : Represents K b.toBallForms x) (h : (c p).IsSmoothedChain b) (l : offset x ≤ δ) : InPatch (c p) (C * δ) b :=
    ((comp r).1 h).mono (by gcongr)
  have (p : P) : ∃ x', (OnLeaf K (c p) M y (x p) → offset (x p) ≤ δ → p ∈ S ∧ x' = x p) ∧
      (p ∈ S → ∃ b, InPatch (c p) ε b ∧ HasCells b M y ∧ Represents K b.toBallForms x') := by
    by_cases h : OnLeaf K (c p) M y (x p) ∧ offset (x p) ≤ δ
    · obtain ⟨⟨b, h, r, cells⟩, l⟩ := h
      exact ⟨x p, fun _ _ => ⟨⟨b, (small r h l).mono m₁, cells⟩, rfl⟩, fun _ => ⟨b, (small r h l).mono m₁, cells, r⟩⟩
    by_cases m : p ∈ S
    · obtain ⟨b, m, cells⟩ := m
      exact (leaf (complex p) (m.mono l₀)).imp fun _ r => ⟨fun a b => (h ⟨a, b⟩).elim, fun _ => ⟨b, m, cells, r⟩⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim, (m · |>.elim)⟩
  choose pt given spec using this
  have on {p} (m : p ∈ S) : OnLeaf K (c p) M y (pt p) := (spec p m).imp fun _ h => ⟨h.1.1, h.2.2, h.2.1⟩
  have pos {p} (m : p ∈ S) : 0 < (c p).z := m.elim fun _ h => h.1.1.z_pos
  have mem {p} (m : p ∈ S) : pt p ∈ leafPatch k 2 ρ ∧ 9 / 10 ≤ ‖detAt (pt p)‖ :=
    have ⟨_, h, _, r⟩ := spec p m; good _ ((comp r).2.1 _ h) (r.tame h.1)
  have second {p} (m : p ∈ S) : (c p).mirror.z ≤ 5 / 4 * (c p).z := by
    obtain ⟨_, h, _, r⟩ := spec p m
    have l := (mem m).2
    have := pos m
    grw [r.mirror_z h.1 (norm_pos_iff.1 (by linarith)), ← l, ← sq_nonneg ‖yAt _‖, div_le_iff₀ (by positivity)]; linarith
  have dom {M : ℕ} [NeZero M] {y : Fin n → Fin n → 𝔸f} (hy : ∀ i, y i ∈ lattice (Fin n) 1) {H h} (d : LeafDominates M (leafPatch k 2 ρ) H h) :
      ∃ E, IsDivisor E ∧ ∀ p ∈ S, OnLeaf K (c p) M y (pt p) → E p = fib A p * h (pt p) := by
    obtain ⟨u, cu, eu⟩ := hc.leafConvex hy K d.1
    obtain ⟨v, cv, ev⟩ := hc.leafConvex hy K d.2
    exact ⟨_, (cu.isDivisor.sub cv.isDivisor).const_mul 2⁻¹, fun p m o => by rw [eu p _ (mem m).1 o, ev p _ (mem m).1 o, hA]; ring⟩
  have clipped {D : P → ℝ} (h : IsDivisor D) : ∃ χ : Fn A, ∀ p, (0 < χ p → 0 < (c p).z ∧ 0 < D p) ∧ (0 < (c p).z → (c p).z ≤ D p → 1 ≤ χ p) :=
    (Fn.exists_fn_eq_clip_div_fib h zero_le_one).imp fun χ e p => by
      have := (c p).z_nonneg
      simp +contextual [e, clip, hA, div_pos_iff, this.not_gt, one_le_div, show ¬(1 : ℝ) < 0 by simp]
  have deep {p b} {C D : ℝ} (h : InPatch (c p) (exp (-C - 1)) b) (l : -((c p).z * log (rho b)) - C * (c p).z ≤ D) : (c p).z ≤ D := by
    nlinarith [(log_le_iff_le_exp (rho_pos h.1)).2 h.small, h.1.z_pos]
  refine ⟨⟨S, pt, fun m => hA _ ▸ pos m, fun m => (mem m).1.1, fun m => le_trans (by norm_num) (mem m).2, fun h s => ?_, fun j => ?_, ?_, δ, pδ, ?_⟩,
    rfl, fun p m => ⟨on m, (spec p m).elim fun _ h => ((comp h.2.2).2.1 _ h.1).trans lr⟩, given⟩
  · obtain ⟨_, -, d⟩ := pol.smooth h s
    obtain ⟨E, dE, e⟩ := dom hy (d M hM)
    obtain ⟨B, pB, bd⟩ := ((isCompact_closedBall 0 (max 2 (ρ ^ 2))).image s.continuous).isBounded.exists_pos_norm_le
    refine (Fn.exists_fn_eq_clip_div_fib dE pB.le).imp fun f hf => ⟨trivial, fun p m => ?_⟩
    rw [hf, e p m (on m), hA, mul_div_cancel_left₀ _ (pos m).ne']
    exact clamp_eq_self_of_abs_le (bd _ ⟨coords (pt p), mem_closedBall_zero_iff.2 (norm_coords_le (mem m).1), rfl⟩)
  · obtain ⟨_, -, d⟩ := pol.atom j (fun _ => 1) contDiff_const
    exact (dom hy (d M hM)).imp fun _ h => ⟨h.1, fun p m => by simp [h.2 p m (on m)]⟩
  · obtain ⟨H, cH, eH⟩ := hc.leafConvex hy K (pol.convex M hM)
    refine ⟨H, cH, fun x h n₁ n₂ ph fl η pη => ?_⟩
    obtain ⟨N, hN, M₁, flat⟩ := pol.flat x 0 h n₁ n₂ (fun c d o x _ => by simp [ph c d o]) fl.out.1 fl.out.2 η pη
    obtain ⟨s, sub, cover⟩ := (isCompact_lattice (ι := Fin n) (q := 1)).elim_nhds_subcover (fun a => (· - a) ⁻¹' lattice (Fin n) (M₁ + 1 : ℕ))
      fun a _ => ((isOpen_lattice (NeZero.ne _)).preimage (by fun_prop)).mem_nhds (by simp)
    choose D _ d _ _ lower upper using fun y : Fin n → s => tent (M₁ + 1) (y ·) fun i => sub _ (y i).2
    choose χ hχ using fun y => clipped ⟨_, d y⟩
    refine ⟨N, hN, _, inferInstance, χ, fun p ⟨b, h, _⟩ => ?_, fun y => ?_⟩
    · have (i : Fin n) : ∃ a : s, b.fin (Pi.single i 1) - a.1 ∈ lattice (Fin n) (M₁ + 1 : ℕ) := by simpa using cover (fin_single_mem b i)
      choose y cells using this
      exact ⟨y, (hχ y p).2 h.1.z_pos (deep (h.mono l₃) (lower y p b (h.mono l₂) cells))⟩
    refine (hc.leafConvex (y := (y ·)) (fun i => sub _ (y i).2) K (flat _ M₁.le_succ).1).imp fun v h => ⟨h.1, fun p m near l => ?_⟩
    obtain ⟨b, k, -, r⟩ := spec p m
    obtain ⟨b', k', cells, -⟩ := upper y p (pos m) (by linarith [second m, pos m]) ((hχ y p).1 l).2.le
    obtain rfl := (k.mono l₁).unique k' uniq.le
    rw [h.2 p _ ⟨(mem m).1, near⟩ ⟨_, k.1, r, cells⟩, eH p _ (mem m).1 (on m), hA]; ring
  obtain ⟨D, _, d, -, -, lower, upper⟩ := tent₂ M y hy
  have z' : IsConvex fun p => (c p).mirror.z := by
    simp only [Chain.z, Chain.anomaly, Chain.mirror_G]
    exact ((IsConvex.of_unit (neg_mem (hc.unit _))).max .zero).div_const (log_pos one_lt_two).le
  refine (clipped (IsDivisor.min ⟨_, d⟩ ((hc.convex_z.isDivisor.const_mul 6).sub (z'.isDivisor.const_mul 4)))).imp
    fun χ h p => ⟨fun l => ?_, fun m l => (h p).2 (pos m) (le_min ?_ (by linarith [second m]))⟩
  · obtain ⟨z, l⟩ := (h p).1 l
    rw [lt_min_iff] at l
    exact (upper p z (by linarith) l.1.le).imp fun _ h => ⟨h.1, h.2.1⟩
  · obtain ⟨b, k, cells, r⟩ := spec p m
    exact deep ((small r k.1 l).mono m₃) (lower p b ((small r k.1 l).mono m₂) cells)

end FormsAsCovers.Infinity.Patch
