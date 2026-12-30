import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.BallPoints
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.FlagCoordinates

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology Real
variable {n k q : ℕ} {c : Chain n} {a b s y r r' : ℝ}

theorem packing {G ι : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] [Countable ι] {μ : Measure G} {A B : Set G} (γ : ι → G)
    (a : MeasurableSet A) (b : MeasurableSet B) (inv : ∀ i, μ.map (γ i + ·) = μ) (cover : ∀ᵐ x ∂μ, x ∈ A → ∃ i, γ i + x ∈ B)
    (inj : ∀ x ∈ A, ∀ y ∈ A, ∀ i j, γ i + x = γ j + y → i = j) : μ A ≤ μ B := by
  have m (i) : MeasurableSet ((-γ i + ·) ⁻¹' A ∩ B) := (measurable_const_add _ a).inter b
  calc μ A ≤ μ (⋃ i, (γ i + ·) ⁻¹' ((-γ i + ·) ⁻¹' A ∩ B)) :=
        measure_mono_ae (cover.mono fun x h m => mem_iUnion.2 ((h m).imp fun _ k => ⟨by simpa, k⟩))
    _ ≤ ∑' i, μ ((-γ i + ·) ⁻¹' A ∩ B) :=
        (measure_iUnion_le _).trans_eq (tsum_congr fun i => by rw [← Measure.map_apply (measurable_const_add _) (m i), inv])
    _ ≤ μ B := (measure_iUnion (fun i j ne => disjoint_left.2 fun x h k => ne (inj _ h.1 _ k.1 i j (by simp))) m).ge.trans
        (measure_mono (iUnion_subset fun _ => inter_subset_right))

theorem Flag.eq_of_cell (F : Flag n k) {x y a b} (h : x ∈ F.cell) (h' : y ∈ F.cell) (e : F.comb a + x = F.comb b + y) : a = b := funext fun i => by
  have := congrArg (F.co · i) e
  simp only [map_add, Pi.add_apply, F.co_comb _ i.2] at this
  exact eq_of_sub_eq_zero <| Int.abs_lt_one_iff.1 <| by have := h.2 i; have := h'.2 i; rify; grind

theorem graph_le (g : Gap c.fwd.1) (F : Flag n k) {τ : {i : Fin n // i < k} → Fin g.ℓ ⊕ Fin n → 𝔸} (m : ∀ i, τ i ∈ g.H) (e : ∀ i, pt (τ i) = F.t i)
    {E X : ℝ} (hE : ∑ i, ‖arg (τ i)‖ ≤ E) (no : Disjoint (points c (g.ρ r)) (triangularExceptionalSet n k)) (X0 : 0 ≤ X) (j : ℕ) (l : j ≠ 0 → 2 ^ j * (X + E) + E ≤ exp r) :
    g.μ ({z | ‖arg z‖ ≤ 2 ^ j * X} ∩ pt ⁻¹' F.cell) ≤ .ofReal (exp (g.m * (j * log 2))) * g.μ ({z | ‖arg z‖ ≤ X + 2 * E} ∩ pt ⁻¹' F.cell) := by
  have E0 : 0 ≤ E := le_trans (by positivity) hE
  let f : (Fin g.ℓ ⊕ Fin n → 𝔸) →+ Euc (Fin g.ℓ) := .mk' (fun z => arg z - ∑ i, F.co (pt z) i.1 • arg (τ i)) fun _ _ => by
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  have cont : Continuous f := continuous_arg.sub (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i.1).comp (F.continuous_co.comp continuous_pt)).smul continuous_const)
  have near {z} (m : pt z ∈ F.cell) : |‖arg z‖ - ‖f z‖| ≤ E := by
    grw [abs_norm_sub_norm_le, ← hE, show arg z - f z = _ from sub_sub_cancel ..]
    exact norm_sum_le_of_le _ fun i _ => (norm_smul ..).trans_le (mul_le_of_le_one_left (norm_nonneg _) (by have := m.2 i; rw [norm_eq_abs]; grind))
  let γ (a : {i : Fin n // i < k} → ℤ) := ∑ i, a i • τ i
  have γH (a) : γ a ∈ g.H := sum_mem fun i _ => zsmul_mem (m i) _
  have γp (a) : pt (γ a) = F.comb a := by simp only [γ, map_sum, map_zsmul, e, Flag.comb]
  have γf (a) : f (γ a) = 0 := by
    have k (i) : f (τ i) = 0 := sub_eq_zero.2 <| by
      rw [e, F.co_t i.2, Finset.sum_eq_single i (by simp +contextual [Subtype.ext_iff]) (by simp)]; simp
    simp only [γ, map_sum, map_zsmul, k, smul_zero, Finset.sum_const_zero]
  let A (X : ℝ) := {z | ‖f z‖ ≤ X} ∩ pt ⁻¹' F.cell
  have mA (X) : MeasurableSet (A X) := (isClosed_le cont.norm continuous_const).measurableSet.inter (continuous_pt.measurable F.measurableSet_cell)
  have step {X} (l : 2 * X + E ≤ exp r) : g.μ (A (2 * X)) ≤ .ofReal (2 ^ g.m) * g.μ (A X) := by
    have mB := (continuous_const_smul (2⁻¹ : ℚ)).measurable (mA X)
    refine (packing γ (mA _) mB (fun a => g.haar.map_add _ (γH a)) (g.haar.ae_mem.mono fun z m h => ?_)
      fun x h y h' a b e => F.eq_of_cell h.2 h'.2 (by simpa only [map_add, γp] using congrArg pt e)).trans_eq ?_
    swap
    · conv_lhs => rw [g.modulus 2 two_ne_zero, Measure.smul_apply, Measure.map_apply (continuous_const_smul _).measurable mB]
      simp [preimage_preimage, smul_smul]
    obtain ⟨a, even⟩ := F.exists_even h.2.1 fun _ le => (F.clean h.2.1 (no.notMem_of_mem_left (points_gap g m
      (by have := near h.2; have := h.1.out; grind))) (fun i => by have := h.2.2 i; grind) le).2
    obtain ⟨b, red⟩ := F.exists_reduce ((2⁻¹ : ℚ) • (pt z + F.comb a))
    refine ⟨a + (b + b), ?_, ?_⟩
    · change ‖f _‖ ≤ X
      rw [map_rat_smul, map_add, γf, zero_add, ← Rat.cast_smul_eq_qsmul ℝ, norm_smul]
      norm_num; linarith [h.1.out]
    rw [mem_preimage, show pt ((2⁻¹ : ℚ) • (γ (a + (b + b)) + z)) = (2⁻¹ : ℚ) • (pt z + F.comb a) + F.comb b by
      rw [map_smul, map_add, γp, F.comb_add, F.comb_add]; module]
    refine ⟨add_mem (by simpa [mem_integers_iff₂] using smul_mem_lattice 2⁻¹ even) (F.comb_int b), fun i => ?_⟩
    rw [map_add]
    obtain l | l := lt_or_ge i.1 k
    · exact red i l
    have := h.2.2 i
    simp only [map_smul, map_add, Pi.add_apply, Pi.smul_apply, F.co_comb' _ l, Rat.smul_def]; push_cast; grind
  have key : g.μ (A (2 ^ j * (X + E))) ≤ .ofReal (exp (g.m * (j * log 2))) * g.μ (A (X + E)) := by
    induction j with
    | zero => simp
    | succ j ih =>
    have l := l j.succ_ne_zero
    rw [pow_succ', mul_assoc] at l ⊢
    grw [step l, ih fun _ => by linarith [show 0 ≤ 2 ^ j * (X + E) by positivity], ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), rpow_def_of_pos two_pos,
      ← exp_add]
    push_cast; ring_nf; rfl
  refine le_trans (measure_mono ?_) (key.trans (mul_le_mul_right (measure_mono ?_) _))
  all_goals refine fun z h => ⟨?_, h.2⟩; have := h.1.out; have := le_mul_of_one_le_left E0 (one_le_pow₀ (n := j) one_le_two); rw [mem_ofPred_eq]; linarith [abs_le.1 (near h.2)]

variable (n) in
theorem exists_span_le (J : ℕ) : ∃ C > 0, ∀ {c : Chain n} (g : Gap c.fwd.1) (r), bumpMass c (g.ρ (r + J * log 2)) - bumpMass c (g.ρ r) ≤ C * period c 2 (g.ρ r) := by
  induction J with
  | zero => exact ⟨1, one_pos, by simp [period_nonneg]⟩
  | succ J ih =>
  obtain ⟨C, p, h⟩ := ih
  obtain ⟨D, D0, d⟩ := exists_period_scale n two_ne_zero
  refine ⟨C * D + 1, by positivity, fun {c} g r => ?_⟩
  have := (h g (r + log 2)).trans (mul_le_mul_of_nonneg_left (scale_two g r ▸ d c (g.ρ r) two_ne_zero) p.le)
  rw [show r + (J + 1 : ℕ) * log 2 = r + log 2 + J * log 2 by push_cast; ring]
  linarith [period_gap g r]

variable (n) in
theorem exists_gap_le : ∃ C > 0, ∀ {c : Chain n} {g : Gap c.fwd.1}, g.m ≤ n + 2 → ∀ {k : ℕ} {r r'} {t : Fin n → Fin n → 𝔸},
    (∀ i : Fin n, i < k → Std (slack n) 2 i (t i)) → (∀ i : Fin n, i < k → t i ∈ points c (g.ρ r)) → r ≤ r' →
    Disjoint (points c (g.ρ r')) (triangularExceptionalSet n k) → period c 2 (g.ρ r') ≤ C * period c 2 (g.ρ r) := by
  have two := log_pos one_lt_two
  obtain ⟨U, o, sub⟩ := exists_subset_cell n
  obtain ⟨ε, ε0, low⟩ := exists_le_measure o
  obtain ⟨L, L0, δ, δ0, core⟩ := exists_core (isCompact_cube (n := n) (2 * n)) ε0
  obtain ⟨M, M0, lift⟩ := exists_graph_point (box_mem_nhds (ι := Fin n) (slack_pos n) two_ne_zero)
  obtain ⟨B, B0, up⟩ := exists_ball_le (isCompact_cube (n := n) (2 * n))
  obtain ⟨D, D0, d⟩ := exists_period_scale n two_ne_zero
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (L + 2 * (n * M)) one_lt_two
  obtain ⟨C, C0, span⟩ := exists_span_le n (J + 2)
  refine ⟨C * (exp (π * (L + 2 * (n * M)) ^ 2) * (B * D) / δ), by positivity, fun {c g} hm k r r' t std born le no => ?_⟩
  choose! τ m small near using fun i l => lift hm (born i l)
  let F := Flag.near (fun i => pt (τ i)) std near
  obtain ⟨j, j1, j2⟩ : ∃ j : ℕ, (j ≠ 0 → r + (j + J) * log 2 ≤ r') ∧ r' ≤ r + (j + J + 1) * log 2 := by
    have a := (le_div_iff₀ two).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 le) two.le))
    have b := (div_lt_iff₀ two).1 (Nat.lt_floor_add_one ((r' - r) / log 2))
    generalize ⌊(r' - r) / log 2⌋₊ = i at a b
    have : (i : ℝ) ≤ (i - J : ℕ) + J := by norm_cast; omega
    exact ⟨i - J, fun _ => by rw [Nat.cast_sub (by omega)]; linarith, by nlinarith⟩
  have pow (j : ℕ) : exp (r + j * log 2) = 2 ^ j * exp r := by rw [exp_add, exp_nat_mul, exp_log two_pos, mul_comm]
  have first : period c 2 (g.ρ r') ≤ C * period c 2 (g.ρ (r + j * log 2)) := by
    grw [← span, period_gap]
    refine sub_le_sub (bumpMass_mono c (g.mono.monotone (by push_cast; linarith))) (bumpMass_mono c (g.mono.monotone ?_))
    obtain rfl | z := eq_or_ne j 0
    exacts [by simpa, by linarith [j1 z, show 0 ≤ J * log 2 by positivity]]
  have mid := graph_le g F (τ := fun i => τ i) (fun i => m i i.2) (fun _ => rfl) (E := n * M * exp r) (X := L * exp r) (by
    refine (Finset.sum_le_card_nsmul _ _ _ fun (i : {i : Fin n // i < k}) _ => small i i.2).trans ?_
    rw [nsmul_eq_mul, mul_assoc]
    gcongr; exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)) no (by positivity) j fun z => by
      grw [← j1 z, ← Nat.cast_add, pow, pow_add, ← hJ]
      linarith [le_mul_of_one_le_left (show 0 ≤ n * M * exp r by positivity) (one_le_pow₀ (n := j) one_le_two)]
  have mS (X) : MeasurableSet ({z : Fin g.ℓ ⊕ Fin n → 𝔸 | ‖arg z‖ ≤ X} ∩ pt ⁻¹' F.cell) :=
    (isClosed_le continuous_arg.norm continuous_const).measurableSet.inter (continuous_pt.measurable F.measurableSet_cell)
  have := period_gap_pos g r
  rw [mul_assoc C]
  refine first.trans (mul_le_mul_of_nonneg_left ?_ C0.le)
  rw [div_mul_eq_mul_div, le_div_iff₀' δ0, ← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  calc _ ≤ _ := core hm (u := 0) F.measurableSet_cell (by simpa using F.cell_subset) (period_gap g _ ▸ (low c (le_next g _)).trans (measure_mono (sub F)))
    _ ≤ .ofReal (exp (-(g.m * (r + j * log 2 + log 2)))) * g.μ ({z | ‖arg z‖ ≤ 2 ^ j * (L * exp r)} ∩ pt ⁻¹' F.cell) := by
      rw [lifted, withDensity_apply _ (mS _), pow, mul_left_comm L, ← setLIntegral_const]
      exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.2 (by rw [neg_mul, neg_nonpos]; positivity)))
    _ ≤ .ofReal (exp (π * (L + 2 * (n * M)) ^ 2)) * lifted g (r + log 2) ({z | ‖arg z‖ ≤ L * exp r + 2 * (n * M * exp r)} ∩ pt ⁻¹' F.cell) := by
      grw [mid, ← mul_assoc, ← setLIntegral_const, lifted, withDensity_apply _ (mS _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (mS _) fun z h => ?_
      simp only [weight, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      gcongr ENNReal.ofReal (exp ?_)
      have e : exp (-2 * r) * exp r ^ 2 = 1 := by simp [← exp_nat_mul, ← exp_add]
      have : π * exp (-2 * (r + log 2)) * ‖arg z‖ ^ 2 ≤ π * exp (-2 * r) * (L * exp r + 2 * (n * M * exp r)) ^ 2 := by
        gcongr π * exp ?_ * ?_ ^ 2; exacts [by linarith, h.1]
      linear_combination this + π * (L + 2 * (n * M)) ^ 2 * e
    _ ≤ _ := by
      have := up hm (r + log 2) 0
      simp only [zero_add, preimage_id'] at this
      grw [measure_mono inter_subset_right, ← ball_eq g F.measurableSet_cell, measure_mono F.cell_subset, this, ← scale_two, d c _ two_ne_zero,
        ← ENNReal.ofReal_mul (exp_pos _).le]
      simp only [mul_assoc, le_rfl]

theorem smul_mem_stab {r : ℚ} {u} (z : r ≠ 0) (m : u ∈ c.fwd.stab s) : r • u ∈ c.fwd.stab (c.fwd.scale r s) :=
  scalarGL_mulVec z u ▸ (c.carries_scale z).mem_stab m

theorem scale_le_of_ball (h : IsBall c.fwd.1 s) (pp : q.Prime) : c.fwd.scale q s ≤ s := by
  obtain ⟨-, p, hp, l, e⟩ := h
  by_cases d : p ∣ q
  exacts [(Nat.prime_dvd_prime_iff_eq hp pp).1 d ▸ l, (e q d).le]

def Flag.Free (F : Flag n k) (q : ℕ) : Prop := ∀ a, (q : ℚ)⁻¹ • F.comb a ∈ integralVectors₃ n → ∀ i, (q : ℤ) ∣ a i

theorem cell_le (F : Flag n k) (z : q ≠ 0) (free : F.Free q) (h : IsBall c.fwd.1 s) (no : Disjoint (c.fwd.stab s : Set _) (triangularExceptionalSet n k))
    (born : ∀ i : Fin n, i < k → F.t i ∈ c.fwd.stab a) (l : a ≤ s) :
    c.fwd.green (c.fwd.scale (q : ℚ)⁻¹ a) s F.cell ≤ c.fwd.green a (c.fwd.scale q s) F.cell := by
  have q0 : (q : ℚ) ≠ 0 := mod_cast z
  have q1 : (0 : ℝ) < q := by positivity
  conv_rhs => rw [← scale_inv c q0 a, ← c.fwd.map_smul q0, Measure.map_apply (continuous_const_smul _).measurable F.measurableSet_cell]
  refine packing (fun b => (q : ℚ)⁻¹ • F.comb b) F.measurableSet_cell ((continuous_const_smul _).measurable F.measurableSet_cell)
    (fun b => smul_mem_stab (inv_ne_zero q0) (F.comb_mem born b) _ _ le_rfl) ((h.1 _).mono fun x m h => ?_) fun x h y h' b b' e => ?_
  · obtain ⟨b, red⟩ := F.exists_reduce (q • x)
    refine ⟨b, ?_⟩
    rw [mem_preimage, smul_add, smul_inv_smul₀ q0, add_comm, Nat.cast_smul_eq_nsmul]
    refine ⟨add_mem (nsmul_mem h.1 _) (F.comb_int b), fun i => ?_⟩
    rw [map_add]
    obtain lt | le := lt_or_ge i.1 k
    · exact red i lt
    rw [Pi.add_apply, F.co_comb' _ le, map_nsmul, Pi.smul_apply,
      F.co_eq_zero (fun i lt => c.stab_mono l (born i lt)) no ⟨m, h.1⟩ (fun i _ => by have := h.2 i; grind) le]
    simp
  obtain ⟨d, rfl⟩ : ∃ d, b' + d = b := ⟨_, add_sub_cancel ..⟩
  replace e : (q : ℚ)⁻¹ • F.comb d = y - x := by rw [F.comb_add] at e; linear_combination (norm := module) e
  refine add_eq_left.2 (funext fun i => Int.eq_zero_of_abs_lt_dvd (free d (e ▸ sub_mem h'.1 h.1) i) ?_)
  have := congrArg (F.co · i) e
  simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, F.co_comb _ i.2, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, inv_mul_eq_iff_eq_mul₀ q1.ne'] at this
  rify
  rw [this, abs_mul, abs_of_pos q1]
  exact mul_lt_of_lt_one_right q1 (by have := h.2 i; have := h'.2 i; grind)

variable (n) in
theorem exists_period_le (pp : q.Prime) : ∃ C > 0, ∀ {c : Chain n} {k : ℕ} {y s} {t : Fin n → Fin n → 𝔸} (std : ∀ i : Fin n, i < k → Std (slack n) 2 i (t i)),
    Whole c → (Flag.of std).Free q → (∀ i : Fin n, i < k → t i ∈ points c y) → y ≤ s → Disjoint (points c s) (triangularExceptionalSet n k) →
    period c q s ≤ C * (period c q y + period c 2 y) := by
  have q0 : (q : ℚ) ≠ 0 := mod_cast pp.ne_zero
  obtain ⟨A, A0, gap⟩ := exists_gap_le n
  obtain ⟨B, B0, span⟩ := exists_span_le n q
  obtain ⟨U, o, sub⟩ := exists_subset_cell n
  obtain ⟨ε, ε0, low⟩ := exists_le_measure o
  obtain ⟨C, C0, up⟩ := exists_measure_le (isCompact_cube (n := n) (2 * n))
  obtain ⟨D, D0, d⟩ := exists_period_scale n (inv_ne_zero q0)
  refine ⟨max (B * A) (C * (D + 1) / ε), by positivity, fun {c k y s t} std w free born le no => ?_⟩
  have := period_nonneg c q y
  have := period_nonneg c 2 y
  obtain h | ⟨g, hm, r', rfl⟩ := w.fwd s
  · obtain ⟨a, ya, l, b, small⟩ : ∃ a ≥ y, a ≤ s ∧ IsBall c.fwd.1 a ∧ period c q a ≤ period c q y := by
      obtain b | ⟨g, -, r, rfl⟩ := w.fwd y
      · exact ⟨y, le_rfl, le, b, le_rfl⟩
      obtain ⟨σ, l, b, T, lt⟩ := exists_top g (s := s) (fun ⟨t, e⟩ => not_ball g t (e ▸ h)) le
      refine ⟨σ, (lt r).le, l, b, ?_⟩
      rwa [period, tendsto_nhds_unique (((c.fwd.scale q).continuous.tendsto σ).comp T)
        ((T.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).congr fun t => (g.scale_eq q0 t).symm), sub_self, abs_zero]
    have back := scale_le_of_ball b pp
    have fwd : a ≤ c.fwd.scale (q : ℚ)⁻¹ a := (c.fwd.scale q).le_iff_le.1 (by rwa [scale_inv c q0])
    have back' := scale_le_of_ball h pp
    have cmp := cell_le (.of std) pp.ne_zero free h (w.points_eq h ▸ no) (fun i lt => w.mem_stab b (points_mono c ya (born i lt))) l
    have key : c.fwd.green (c.fwd.scale q s) s (Flag.of std).cell ≤ c.fwd.green (c.fwd.scale q a) (c.fwd.scale (q : ℚ)⁻¹ a) (Flag.of std).cell := by
      obtain k | k := le_total s (c.fwd.scale (q : ℚ)⁻¹ a)
      · exact c.fwd.green_mono ((c.fwd.scale q).monotone l) k _
      refine le_trans ?_ (c.fwd.green_mono back le_rfl _)
      refine ENNReal.le_of_add_le_add_left (a := c.fwd.green a (c.fwd.scale q s) (Flag.of std).cell)
        (measure_ne_top_of_subset (Flag.cell_subset _) (isCompact_cube _).measure_ne_top) ?_
      rw [← Measure.add_apply, c.fwd.add (scale_inv c q0 a ▸ (c.fwd.scale q).monotone k) back', ← c.fwd.add fwd k, Measure.add_apply, add_comm]
      gcongr
    have up := up c 0 (back.trans fwd)
    simp only [zero_add, preimage_id'] at up
    have key := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C0.le (sub_nonneg.2 (bumpMass_mono c (back.trans fwd))))).1 <|
      (low c back').trans <| (measure_mono (sub _)).trans <| key.trans <| (measure_mono (Flag.cell_subset _)).trans up
    have d := d c a q0
    have : bumpMass c (c.fwd.scale (q : ℚ)⁻¹ a) - bumpMass c (c.fwd.scale q a) ≤ (D + 1) * period c q a := by
      rw [period, scale_inv c q0] at d; grind [period]
    grw [this, small] at key
    grw [← le_max_right, div_mul_eq_mul_div, le_div_iff₀' ε0, period, abs_of_nonpos (sub_nonpos.2 (bumpMass_mono c back')), neg_sub, key, mul_assoc]
    gcongr; linarith
  have a : period c q (g.ρ r') ≤ B * period c 2 (g.ρ r') := by
    grw [← span, period, g.scale_eq q0, Rat.cast_natCast, abs_of_nonneg (sub_nonneg.2 (bumpMass_mono c (g.mono.monotone (by linarith [log_natCast_nonneg q]))))]
    refine sub_le_sub_right (bumpMass_mono c (g.mono.monotone ?_)) _
    rw [← log_pow]; gcongr; exacts [mod_cast pp.pos, mod_cast q.lt_two_pow_self.le]
  have b : period c 2 (g.ρ r') ≤ A * period c 2 y := by
    by_cases m : y ∈ range g.ρ
    · obtain ⟨r, rfl⟩ := m; exact gap hm std born (g.mono.le_iff_le.1 le) no
    obtain ⟨σ, l, -, T, lt⟩ := exists_bot g m le
    have T := ((continuous_bumpMass c).tendsto σ).comp T
    refine le_trans (ge_of_tendsto (((T.comp (tendsto_atBot_add_const_right _ (log 2) tendsto_id)).sub T).const_mul A) ?_) (by simp; positivity)
    filter_upwards [eventually_le_atBot r'] with r le
    exact (gap hm std (fun i h => points_mono c (l.trans (lt r).le) (born i h)) le no).trans_eq (by rw [period_gap]; rfl)
  grw [a, b, ← le_max_left, mul_assoc]; gcongr; linarith

end FormsAsCovers.Boundary.Bars
