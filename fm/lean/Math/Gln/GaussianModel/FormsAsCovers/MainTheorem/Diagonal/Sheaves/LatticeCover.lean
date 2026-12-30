import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeQuotientLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePresentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.ThickRelations

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology PartialClassEmbedding Transport Transport.Frame
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {h : (convex P).Convex} (E : Y.Sheaf h) {m t k δ : ℝ}

theorem cost_size_smul_polar_le (le : size ((convex P).polar h) E.cx ≤ m) (o : t ∈ Set.Icc 0 k) : E.size (t • (convex P).polar h) ≤ cost d k * m := by
  rw [← E.hilbert_eq (g := t • (convex P).polar h) (Divisors.smul_mem o.1 h.2)]
  exact (le_of_abs_le (abs_chi_le_row E.cx _)).trans ((row_le (A := Y.all.rich h) (h := (convex P).polar h) h.2 (.of_abs h.2 ((abs_of_nonneg o.1).trans_le o.2)) E.cx).trans
    (mul_le_mul_of_nonneg_left le (cost_twist_constant_pos ..).le))

theorem size_smul_polar_le_size_add (le : size ((convex P).polar h) E.cx ≤ m) (o : t ∈ Set.Icc 0 k) (w : δ ∈ Set.Icc 0 1) :
    E.size (t • (convex P).polar h) ≤ E.size ((t + δ) • (convex P).polar h) + cost d k * slope d * m * δ := by
  have := cost_twist_constant_pos d k; have := slope_pos d; have := w.1
  have am : IsAmple (Y.all.rich h) ((convex P).polar h) := .polar
  have e := abs_tw_le am (chi_additive (Y.all.axes h) Y.Cᵐᵒᵖ (t • (convex P).polar h)) (cost_twist_constant_pos d k).le (fun X => (abs_chi_le_row X _).trans
    (row_le am.nef (.of_abs am.nef ((abs_of_nonneg o.1).trans_le o.2)) X)) w.1 w.2 (.of_abs am.nef (abs_of_nonneg w.1).le) E.cx
  grw [le, chi_shift, abs_le, ← add_smul] at e
  rw [← E.hilbert_eq (g := t • (convex P).polar h) (Divisors.smul_mem o.1 h.2), ← E.hilbert_eq (g := (t + δ) • (convex P).polar h) (Divisors.smul_mem (add_nonneg o.1 w.1) h.2)]
  change E.cx.obj.chi _ ≤ E.cx.obj.chi _ + _; linarith only [e]

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_covered (N : ℕ) (late : 1 ≤ t) : ∃ C : ℝ≥0, ∀ η > (0 : ℝ≥0), ∃ ω > 0, ∀ m : ℝ≥0, ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∃ M, ∃ δ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ {P κ : Type} [Divisors P] {X : Model P d} {Y : X.Over} {h} (E : Y.Sheaf h) {T : Test (X.self.all.axes h)} {g : κ → Deg h}, letI p := (convex P).polar h
      X.IsBig h → T.IsPlain ∧ T.γ = p → size p E.cx ≤ m → E.thin p θ ≤ ω → (∀ j, 0 ≤ (g j).1 ∧ Model.Over.Kills E.M (g j)) → ∃ (r : ℝ) (pos : 0 < r) (Z : _),
        (Native.free Y pos).Quotient T g N δ M η (C * m) (fun D => Free.rows Y pos ↑(D + t • p)) Z (∑ a ∈ T.t.support, T.t a * E.hilbert (a + (3 * d + t + 1) • p)) ∧
          ∀ D : Deg h, IsConvex (D + t • p).1 → 𝔤 (Free.rows Y pos ↑(D + t • p)) (Z D) ≤ .ofReal (E.size (D + t • p + p)) := by
  obtain ⟨n, far⟩ := exists_nat_ge (N + 3 * d + t + 2)
  have c := cost_twist_constant_pos d n; have := d.cast_nonneg (α := ℝ); have := N.cast_nonneg (α := ℝ)
  refine ⟨(cost d n).toNNReal, fun η pη => ?_⟩
  obtain ⟨e, pe, third⟩ := exists_pos_mul_lt (show 0 < η / 3 by positivity) (2 ^ (d + 1) * (3 * d + 5) * (d + 1) ^ (d * n))
  rw [mul_assoc] at third
  have error := (le_mul_of_one_le_left' (one_le_mul (one_le_pow₀ one_le_two) (le_add_left (by norm_num)))).trans third.le
  have part : η / 3 ≤ η := div_le_self η.2 (by norm_num)
  refine ⟨e / 2, by positivity, fun m θ ⟨pθ, one⟩ => ?_⟩
  obtain ⟨R, pR, many⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_nhds (x := cost d n * m * (cost d n * m))).div_atTop (tendsto_id.atTop_mul_const (pow_pos pθ d))).eventually_le_const
    (show (0 : ℝ) < e / 2 by positivity))).exists
  have tiny {f : ℝ → ℝ} (c : Continuous f) (z : f 0 = 0) := (c.tendsto' 0 0 z).eventually_le_const (show (0 : ℝ) < η / 3 by positivity)
  obtain ⟨δ, pδ, narrow, slow, flat⟩ := ((eventually_le_nhds one_pos).and ((tiny (continuous_const_mul (cost d n * Frame.slope d * m)) (mul_zero _)).and ((Finset.Icc 1 N).eventually_all.2
    fun k _ => tiny (f := fun δ => R * (k + δ + t) ^ d - R * (k + t) ^ d) (by fun_prop) (by simp)))).exists_gt
  refine ⟨(R * (N + t) ^ d).toNNReal, δ, ⟨pδ, narrow⟩, fun {P κ _ X Y h} E T g big plain bound thin kills => ?_⟩
  have pos := div_pos pR big.3
  have vol {s : ℝ} (p : 0 ≤ s) : R / X.vol h * X.vol (s • h.1) = R * s ^ d := by have := big.3; rw [X.vol_smul h.2 p]; field_simp
  obtain ⟨Z, k⟩ := exists_presents E (η := e) big pos pθ (by
    have u := cost_size_smul_polar_le E bound (t := 1) (k := n) ⟨zero_le_one, by linarith⟩
    have v := cost_size_smul_polar_le E bound (t := 1 + θ) (k := n) ⟨by positivity, by linarith⟩
    simp only [add_smul, one_smul] at u v
    rw [vol pθ.le]; exact (add_le_add thin (le_trans (div_le_div_of_nonneg_right (mul_le_mul u v ENNReal.toReal_nonneg (by positivity)) (by positivity)) many)).trans (add_halves _).le)
  have has {s : ℝ} (x : t ≤ s) (y : s ≤ 3 * d + t) := k.has (T := T) (t := s) (b := N) (n := n) plain.1 (plain.2 ▸ big.nonneg) (by linarith) (by linarith)
  obtain ⟨⟨_, u, v⟩, a, u', v'⟩ := And.intro (has le_rfl (by linarith)) (has (by linarith) le_rfl)
  have len {s : ℝ} (p : 0 ≤ s) := (k.size (a := s • (convex P).polar h) (Divisors.smul_mem p h.2)).trans (congrArg _ (vol p))
  have quot {s : ℝ} (p : 0 ≤ s) := k.quot (a := s • (convex P).polar h) (Divisors.smul_mem p h.2)
  have up {V} (l : (Native.free Y pos).Lattice V) (j : ℕ) := l.mono (a := (j + t) • (convex P).polar h) (c := (j + δ + t) • (convex P).polar h) (smul_le_smul_of_nonneg_right (by linarith) big.nonneg)
  have growth (j) (o : j ∈ Finset.Icc 1 N) := gauge_sub (x := η / 3) (y := 0) (up k.top j) (a := .ofReal (R * (j + t) ^ d)) (by
    grw [len (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add_le]; exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 (flat j o))) (le_add_right (len (by positivity)).ge)
  refine ⟨_, pos, fun D => Z (D + t • (convex P).polar h), ⟨⟨a - ∑ a ∈ T.t.support, T.t a * E.hilbert (a + (3 * d + t + 1) • (convex P).polar h),
    ⟨k.top.twist _, (u.isNearlyRegularLattice_of_has (k.top.twist _).keeps).mono le_rfl (by simp), ?_, fun j o => ?_, ?_⟩,
    k.bot.twist _, (v.isNearlyRegularLattice_of_has (k.bot.twist _).keeps).mono le_rfl (third.le.trans part), ?_, fun j o => ?_, ?_⟩, fun _ => k.le _,
    fun j D => k.kills (kills j).1 (kills j).2 (le_of_eq (by push_cast; abel)), fun j o => ?_⟩, fun _ => k.quot⟩
  · simpa only [add_sub_cancel, add_smul, add_assoc] using u'.mono le_rfl (bot_le (a := η))
  · simp only [← add_smul]; exact (growth j o).trans (ENNReal.coe_le_coe.2 (by rwa [add_zero]))
  · simp only [← add_smul]; exact (len (by positivity)).le
  · simpa only [add_smul, one_smul, add_assoc] using v'.mono le_rfl (error.trans part)
  · have l := Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Icc.1 o).2
    have later := ENNReal.ofReal_le_ofReal ((size_smul_polar_le_size_add E bound (t := j + t + 1) (k := n) ⟨by positivity, by linarith⟩ ⟨pδ.le, narrow⟩).trans (add_le_add le_rfl slow))
    rw [show j + t + 1 + δ = j + δ + t + 1 by ring, add_smul _ 1, add_smul _ 1, one_smul] at later
    simp only [← add_smul]
    refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (k.top.finite ((j + δ + t) • (convex P).polar h)) (QuaternionForms.Gauge.anti_right 𝔤 (bot_le (a := Z ((j + δ + t) • (convex P).polar h))))) ?_
    rw [QuaternionForms.Gauge.add_of_le _ (k.le _) (up k.bot j)]
    refine (QuaternionForms.Gauge.triangle ..).trans ((add_le_add (growth j o) (((quot (by positivity)).trans later).trans (ENNReal.ofReal_add_le.trans (add_le_add ((k.onto (n := n) (by linarith [j.cast_nonneg (α := ℝ)])
      (by linarith)).trans (add_le_add le_rfl (ENNReal.coe_le_coe.2 error))) (ENNReal.ofReal_coe_nnreal (p := η / 3)).le)))).trans ?_)
    rw [add_zero, add_assoc, add_left_comm, ← ENNReal.coe_add, ← ENNReal.coe_add, ← add_assoc, add_thirds]
  · simp only [← add_smul]; exact (QuaternionForms.Gauge.mono_left _ (k.le _)).trans (len (by positivity)).le
  simp only [← add_smul]
  refine (quot (by positivity)).trans (ENNReal.ofReal_le_of_le_toReal ?_)
  simpa [add_smul _ (1 : ℝ), c.le] using cost_size_smul_polar_le E bound (t := j + t + 1) (k := n) ⟨by positivity, by linarith [Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Icc.1 o).2]⟩

end FormsAsCovers.Summit.Diagonal
