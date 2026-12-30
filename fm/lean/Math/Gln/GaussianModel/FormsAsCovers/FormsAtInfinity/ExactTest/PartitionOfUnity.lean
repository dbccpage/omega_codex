import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.NearbyTranslates

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Polar Filter Topology Matrix Metric
open scoped ContDiff

variable {n N : ℕ} {h : Matrix (Fin n) (Fin n) ℂ} {δ ε B : ℝ} {x : Point n} {f : Point n → ℝ}

def unit : Fin n → Fin n → ℂ := of.symm 1

structure Tiny (n N : ℕ) (δ : ℝ) : Prop where
  rigid (g : Matrix (Fin n) (Fin n) ℂ) : ∀ γ ∈ congruence n N, dist (of.symm g) unit ≤ δ → dist (of.symm (g * γ.1)) unit ≤ δ → γ = 1
  sized {g : Fin n → Fin n → ℂ} : dist g unit ≤ δ → Sized 2 (of g)

theorem continuousAt_inverse {g : Fin n → Fin n → ℂ} (u : IsUnit (of g).det) : ContinuousAt (fun g => of.symm (of g)⁻¹) g :=
  continuousAt_matrix_inv (of g) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ u.ne_zero)

theorem tendsto_times {X} {l : Filter X} {f g : X → Fin n → Fin n → ℂ} {a b} (h : Tendsto f l (𝓝 a)) (k : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => of.symm (of (f x) * of (g x))) l (𝓝 (of.symm (of a * of b))) := Tendsto.mul (M := Matrix (Fin n) (Fin n) ℂ) h k

theorem eventually_unit {g : Fin n → Fin n → ℂ} (u : IsUnit (of g).det) : ∀ᶠ g in 𝓝 g, IsUnit (of g).det :=
  ((Continuous.matrix_det (A := fun g : Fin n → Fin n → ℂ => of g) continuous_id).continuousAt.eventually_ne u.ne_zero).mono fun _ => Ne.isUnit

variable [NeZero n]

theorem norm_unit : ‖unit (n := n)‖ ≤ 1 := norm_matrix.2 fun i k => by by_cases e : i = k <;> simp [unit, one_apply, e]

theorem eventually_tiny : ∀ᶠ δ in 𝓝 0, ∀ N, Tiny n N δ := by
  have u : IsUnit (of (unit (n := n))).det := by simp [unit]
  have i : Tendsto (fun g => of.symm (of g)⁻¹) (𝓝 (unit (n := n))) (𝓝 unit) := by simpa [unit] using (continuousAt_inverse u).tendsto
  have b : ∀ᶠ g in 𝓝 (unit (n := n)), ‖g‖ ≤ 2 := continuous_norm.continuousAt.eventually_le_const (norm_unit.trans_lt one_lt_two)
  obtain ⟨S, s, near⟩ := mem_prod_self_iff.1 (Metric.tendsto_nhds.1 (tendsto_times (i.comp tendsto_fst) (tendsto_snd (g := 𝓝 unit))) 1 one_pos)
  filter_upwards [eventually_closedBall_subset s, eventually_closedBall_subset ((eventually_unit u).and (b.and (i.eventually b)))] with δ s t N
  refine ⟨fun g γ ⟨A, e⟩ a b => Subtype.ext ?_, fun m => ⟨(t m).1, norm_matrix.1 (t m).2.1, norm_matrix.1 (t m).2.2⟩⟩
  have l : dist (of.symm (g⁻¹ * (g * γ.1))) (of.symm (1 * 1)) < 1 := near (a := (_, _)) ⟨s a, s b⟩
  rw [nonsing_inv_mul_cancel_left g _ (t a).1, mul_one, e, dist_eq_norm, map_add, map_one] at l
  suffices N • A = 0 by rw [e, this, add_zero, map_one]; rfl
  generalize N • A = A at l
  refine Matrix.ext fun i k => GaussianInt.norm_eq_zero.1 ((GaussianInt.norm_nonneg _).antisymm' (Int.lt_add_one_iff.1 ?_))
  replace l := ((norm_le_pi_norm _ k).trans (norm_le_pi_norm (of.symm (1 + complex A) - of.symm 1) i)).trans_lt l
  rw [entry_sub] at l
  have : ((A i k).norm : ℝ) < 1 := by rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) l (by simp)
  exact_mod_cast this

def spread (N : ℕ) (h : Matrix (Fin n) (Fin n) ℂ) (f : Point n → ℝ) (x : Point n) : ℝ := ∑' γ : congruence n N, f (move h γ.1.1 x)

theorem spread_move {γ} (m : γ ∈ congruence n N) : spread N h f (move 1 γ.1 x) = spread N h f x := by
  simp only [spread, move_move, mul_one]
  exact (Equiv.mulLeft (⟨γ, m⟩ : congruence n N)).tsum_eq fun γ => f (move h γ.1.1 x)

theorem exists_of_spread (ne : spread N h f x ≠ 0) : ∃ γ ∈ congruence n N, f (move h γ.1 x) ≠ 0 := by
  contrapose! ne; exact (tsum_congr fun γ => ne _ γ.2).trans tsum_zero

theorem Tiny.spread_eq (t : Tiny n N δ) (s : ∀ x, f x ≠ 0 → dist x.1 unit ≤ δ) {γ} (m : γ ∈ congruence n N) (l : dist (move h γ.1 x).1 unit ≤ δ) :
    spread N h f x = f (move h γ.1 x) := tsum_eq_single (⟨γ, m⟩ : congruence n N) fun β => not_imp_comm.1 fun ne =>
  Subtype.ext (inv_mul_eq_one.1 (t.rigid (h * of x.1 * γ.1) (γ⁻¹ * β.1) (mul_mem (inv_mem m) β.2) l (by
    rw [mul_assoc _ γ.1, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]; exact s (move h β.1.1 x) ne))).symm

theorem eventually_ball (u : IsUnit h.det) (d : IsUnit (of x.1).det) (lt : ε < δ) :
    ∀ᶠ y in 𝓝 x, ∀ γ, dist (move h γ y).1 unit ≤ ε → dist (move h γ x).1 unit < δ := by
  have a : Continuous fun y : Point n => h * of y.1 := Continuous.matrix_mul (B := fun y : Point n => of y.1) continuous_const continuous_fst
  have v : IsUnit (h * of x.1).det := by rw [det_mul]; exact u.mul d
  have k := eventually_translates (K := {g | dist (of.symm g) unit ≤ ε}) (O := {g | dist (of.symm g) unit < δ})
    (isCompact_closedBall (unit (n := n)) ε) (isOpen_ball (x := unit (n := n)) (ε := δ)) (Set.ofPred_subset_ofPred.2 fun _ l => l.trans_lt lt) v
  filter_upwards [(a.tendsto x).eventually k] with y k
  simpa only [move, Set.mem_ofPred_eq] using k

theorem eventually_dist {γ} (l : dist (move h γ x).1 unit < δ) : ∀ᶠ y in 𝓝 x, dist (move h γ y).1 unit ≤ δ :=
  (((moveContinuousLinearMap₂ h γ).continuous.fst.dist continuous_const).tendsto x).eventually_le_const l

theorem Tiny.exists_mild (t : Tiny n N δ) (lt : ε < δ) (s : ∀ x, f x ≠ 0 → dist x.1 unit ≤ ε) {C : ℕ} (k : ∀ B ≥ 2, ∀ x, ‖x‖ ≤ B → Mild f x (B ^ C)) :
    ∃ D : ℕ, ∀ B ≥ 2, ∀ h x, Sized B h → ‖x‖ ≤ B → Sized B (of x.1) → Mild (spread N h f) x (B ^ D) := by
  obtain ⟨E, big⟩ := pol fun B => (n * (B + n * (n * (B * B) * 2))) ^ 2 * (B + n * (n * (B * B) * 2)) + 2
  obtain ⟨D, last⟩ := pol fun B => 2 * (B ^ E) ^ C * (B ^ E) ^ 2
  refine ⟨D, fun B two h x sh le sx => ?_⟩
  by_cases e : ∃ γ ∈ congruence n N, dist (move h γ.1 x).1 unit < δ
  swap
  · exact .zero ((eventually_ball sh.1 sx.1 lt).mono fun y l => by_contra fun ne =>
      e ((exists_of_spread ne).imp fun γ m => ⟨m.1, l _ (s _ m.2)⟩)) (by positivity)
  obtain ⟨γ, m, l⟩ := e
  have sγ := (sh.mul sx).inv.mul (t.sized l.le)
  rw [move_fst, nonsing_inv_mul_cancel_left _ _ (sh.mul sx).1] at sγ
  have up : B ≤ B + n * (n * (B * B) * 2) := le_add_of_nonneg_right (by positivity)
  have a := (mild_move (by linarith) (sh.mono up).2 (sγ.mono (by linarith)).2 (le.trans up)).mono (b := B ^ E) (by linarith [big B two])
  have b : 2 ≤ B ^ E := (le_add_of_nonneg_left (by positivity)).trans (big B two)
  exact ((a.comp (k _ b _ (by simpa using a.2 0 (by simp))) (by linarith)).mono (last B two)).congr
    ((eventually_dist l).mono fun _ => t.spread_eq (fun x ne => (s x ne).trans lt.le) m)

variable (n) in
theorem exists_frames (pos : 0 < ε) : ∃ (h : ℕ → Matrix (Fin n) (Fin n) ℂ) (C : ℕ), (∀ i : ℕ, Sized (i + 2) (h i)) ∧
    ∀ R ≥ 2, ∀ g, Sized R g → ∃ i : ℕ, i + 2 ≤ R ^ C ∧ dist (of.symm (h i * g)) unit ≤ ε := by
  obtain ⟨C, net⟩ := exists_net (Fin n → Fin n → ℂ)
  obtain ⟨c, p, e⟩ : ∃ c ≥ 0, c = n / ε := ⟨_, by positivity, rfl⟩
  have each (k : ℕ) : ∃ h : ℕ → Matrix (Fin n) (Fin n) ℂ, (∀ i, Sized (k + 2) (h i)) ∧
      ∀ g, Sized (k + 2) g → ∃ i : ℕ, i ≤ (c * (k + 2) + 2 + k) ^ C ∧ dist (of.symm (h i * g)) unit ≤ ε := by
    obtain ⟨s, card, near⟩ := net (c * (k + 2) + 2 + k) (by linarith [show 0 ≤ c * (k + 2) + k by positivity])
      (fun g : {g : Matrix (Fin n) (Fin n) ℂ // Sized (k + 2) g} => of.symm g.1)
      fun g => (norm_matrix.2 g.2.2).trans (by linarith [show 0 ≤ c * (k + 2) by positivity])
    have one := norm_matrix.1 ((norm_unit (n := n)).trans (show (1 : ℝ) ≤ k + 2 by norm_cast; omega))
    refine ⟨fun i => if l : i < s.card then (s.equivFin.symm ⟨i, l⟩).1.1 else 1, fun i => ?_, fun g sg => ?_⟩
    · dsimp only; split_ifs; exacts [Subtype.prop _, ⟨by simp, one, by rw [inv_one]; exact one⟩]
    obtain ⟨b, m, l⟩ := near ⟨_, sg.inv⟩
    refine ⟨s.equivFin ⟨b, m⟩, (Nat.cast_le.2 Fin.is_le').trans card, ?_⟩
    simp only [Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply]
    rw [dist_eq_norm', norm_matrix]; intro i j
    have := norm_mul_entry (h := g⁻¹ - b.1) (norm_matrix.1 l) sg.2 i j
    rw [sub_mul, nonsing_inv_mul _ sg.1] at this
    refine this.trans ?_
    rw [mul_left_comm, inv_mul_le_iff₀ (by positivity), ← (eq_div_iff pos.ne').1 e]
    linarith [show 0 ≤ (2 + k) * ε by positivity]
  choose h s near using each
  obtain ⟨D, big⟩ := pol fun R => (R + (c * (R + 2) + 2 + R) ^ C + 1) ^ 2 + 2
  refine ⟨fun i => h i.unpair.1 i.unpair.2, D, fun i => (s _ _).mono (by grw [Nat.unpair_left_le]), fun R two g sg => ?_⟩
  obtain ⟨i, l, d⟩ := near ⌊R⌋₊ g (sg.mono (by linarith [Nat.lt_floor_add_one R]))
  refine ⟨Nat.pair ⌊R⌋₊ i, le_trans ?_ (big R two), by simpa using d⟩
  have : Nat.pair ⌊R⌋₊ i ≤ (⌊R⌋₊ + i + 1) ^ 2 := (Nat.pair_lt_max_add_one_sq ..).le.trans (by gcongr; omega)
  grw [this]; push_cast; grw [l, Nat.floor_le (by linarith)]

structure Bit (N : ℕ) (δ : ℝ) (h : Matrix (Fin n) (Fin n) ℂ) (R K : ℝ) (C : ℕ) (a : Point n → ℝ) : Prop where
  label {x y : Point n} : x.1 = y.1 → a x = a y
  fixed {γ} : γ ∈ congruence n N → ∀ x, a (move 1 γ.1 x) = a x
  support {x : Point n} : a x ≠ 0 → ∃ γ ∈ congruence n N, dist (move h γ.1 x).1 unit ≤ δ / 8
  mild : ∀ B ≥ R, ∀ x, ‖x‖ ≤ B → Sized B (of x.1) → Mild a x (K * B ^ C)

structure Partition (N : ℕ) (δ : ℝ) (h : ℕ → Matrix (Fin n) (Fin n) ℂ) (ψ : ℕ → Point n → ℝ) (C D : ℕ) : Prop where
  sized (i : ℕ) : Sized (i + 2) (h i)
  bit (i : ℕ) : Bit N δ (h i) (i + 2) 1 C (ψ i)
  late : ∀ R ≥ 2, ∀ x, ∀ γ ∈ congruence n N, Sized R (of x.1 * γ.1) →
    ∃ I : ℕ, I + 1 ≤ R ^ D ∧ ∀ᶠ y in 𝓝 x, ∑ i ∈ .range I, ψ i y = 1 ∧ ∀ i ≥ I, ψ i y = 0

theorem exists_partition (t : Tiny n N δ) (pos : 0 < δ) : ∃ h ψ C D, Partition (n := n) N δ h ψ C D := by
  obtain ⟨h, D, sized, near⟩ := exists_frames n (ε := δ / 32) (by linarith)
  let χ : ContDiffBump (unit (n := n)) := ⟨δ / 16, δ / 8, by linarith, by linarith⟩
  have supp (x : Point n) (ne : χ x.1 ≠ 0) : dist x.1 unit ≤ δ / 8 := not_lt.1 fun l => ne (χ.zero_of_le_dist l.le)
  obtain ⟨C, k⟩ := t.exists_mild (f := fun x => χ x.1) (by linarith) supp (exists_power ((χ.hasCompactSupport.hasTemperateGrowth χ.contDiff).comp
    (ContinuousLinearMap.fst ℝ _ ((Fin n → ℂ) × (Fin n → ℂ))).hasTemperateGrowth)).choose_spec
  obtain ⟨E, step⟩ := exists_power Norm.temperate_step
  let b (i) := spread N (h i) fun x => χ x.1
  let Θ (i x) := Real.smoothTransition (∑ j ∈ .range i, b j x)
  obtain ⟨Q, big⟩ := pol fun B => 2 * (2 * (B * B ^ C) ^ E * (B * B ^ C) ^ 2)
  refine ⟨h, fun i x => Θ (i + 1) x - Θ i x, Q, D, sized, fun i => ⟨fun e => by simp only [Θ, b, spread, move, e],
    fun m x => by simp only [Θ, b, spread_move m], fun {x} ne => ?_, fun B l x le s => ?_⟩, fun R two x γ m s => ?_⟩
  · exact (exists_of_spread fun z : b i x = 0 => ne (by simp [Θ, Finset.sum_range_succ, z])).imp fun γ m => ⟨m.1, supp _ m.2⟩
  · have two : 2 ≤ B := by linarith [i.cast_nonneg (α := ℝ)]
    have up : 2 ≤ B * B ^ C := two.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith)))
    have one (j : ℕ) (l : j + 1 ≤ B) : Mild (Θ j) x (2 * (B * B ^ C) ^ E * (B * B ^ C) ^ 2) := by
      have a := (Mild.sum (k := j) (f := b) fun i lt => k B two _ x ((sized i).mono (le_trans (by norm_cast; omega) l)) le s).mono
        (b := B * B ^ C) (by gcongr; linarith)
      exact a.comp (step _ up _ (by simpa using a.2 0 (by simp))) (by linarith)
    exact ((one (i + 1) (by push_cast; linarith)).sub (one i (by linarith))).mono (by linarith [big B two])
  obtain ⟨i, l, d⟩ := near R two _ s
  rw [← mul_assoc] at d
  refine ⟨i + 1, by push_cast; linarith, (eventually_dist (δ := δ / 16) (h := h i) (γ := γ.1) (d.trans_lt (by linarith))).mono fun y d => ?_⟩
  have one : b i y = 1 := (t.spread_eq (fun x ne => by linarith [supp x ne]) m (by linarith)).trans (χ.one_of_mem_closedBall d)
  have all (j) (l : i < j) : Θ j y = 1 := Real.smoothTransition.one_of_one_le
    (one.ge.trans (Finset.single_le_sum (f := (b · y)) (fun _ _ => tsum_nonneg fun _ => χ.nonneg) (Finset.mem_range.2 l)))
  exact ⟨by rw [Finset.sum_range_sub (Θ · y), all _ i.lt_succ_self]; simp [Θ], fun j l => by rw [all j l, all (j + 1) (by omega), sub_self]⟩

end FormsAsCovers.Infinity.Exact
