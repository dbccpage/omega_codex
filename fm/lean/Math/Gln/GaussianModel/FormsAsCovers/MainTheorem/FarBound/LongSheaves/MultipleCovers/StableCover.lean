import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.FreeCoverStability
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.DeepModuleBound

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open CategoryTheory Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology PartialClassEmbedding Transport Transport.Frame Tests.Filtration
open Robustness.Covers (IsDeep In Cvx deepModuleThinness)
open Summit.Model (dim)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H h : (convex P).Convex} {m t k r δ θ : ℝ}

local notation "𝐡" => Tests.Space.polar H

variable (X) in
set_option maxHeartbeats 2400000 in
theorem exists_steady_covered [Nonempty P] (N o : ℕ) : ∃ C > (0 : ℝ≥0), ∀ᶠ K : ℝ in atTop, ∀ {ω}, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ m : ℝ≥0, ∀ η > (0 : ℝ≥0), ∃ M, ∃ δ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ {Y : X.Over} {h 𝒵} (E : Y.Cx h), letI p := (convex P).polar h
      X.IsBig h → IsLarge h.1 → IsFine 𝒵 (K • p) E → HasModulus p ω m E → AreSmall X.self 𝒵 p → ∃ (r : ℝ) (pos : 0 < r) (Z : Deg h → (Native.free Y pos).Sub),
        1 ≤ r * X.vol h ∧ ∀ t ∈ Nat.cast (R := ℝ) '' Set.Icc 2 o,
        (∀ ⦃G : Deg h⦄, 0 ≤ G.1 → IsConvex G.1 → IsFine 𝒵 (K • (p + G)) E → ∀ ⦃a : Deg h⦄, IsConvex a.1 → IsConvex ((N + 3 * d + 1 : ℝ) • p - a).1 →
          Far.Double.equationDefect (A := Native.free Y pos) (fun D : Deg h => Free.rows Y pos ↑(D + t • p)) (fun D => Z (D + t • p)) G a ≤
            .ofReal (C * Transport.loss p G (Y.all.of G 1) E) + ↑(η / 3)) ∧
        ∀ {κ : Type} {T : PartialClassEmbedding.Test (X.self.all.axes h)} {g : κ → Deg h}, T.IsPlain ∧ T.γ = p → (∀ j, ∃ z : Deg h, z.1 ∈ 𝒵 ∧ z.1 ≤ g j) →
          (Native.free Y pos).Quotient T g N δ M η (C * m) (fun D => Free.rows Y pos ↑(D + t • p)) (fun D => Z (D + t • p))
            (∑ a ∈ T.t.support, T.t a * E.obj.chi (a + (3 * d + t + 1) • p)) := by
  obtain ⟨n, far⟩ := exists_nat_ge (N + 3 * d + o + 2 : ℝ)
  have := o.cast_nonneg (α := ℝ)
  have c := cost_twist_constant_pos d n; have := d.cast_nonneg (α := ℝ); have := N.cast_nonneg (α := ℝ)
  obtain ⟨A, A1, shows⟩ := shows_relations d (X := X) N n
  obtain ⟨K, shows, wide, wider⟩ := (tendsto_natCast_atTop_atTop.eventually (shows.and ((eventually_ge_atTop (d + 2 : ℝ)).and (eventually_ge_atTop (d * n + n + 2 : ℝ))))).exists
  have K0 : (0 : ℝ) < K := by linarith
  refine ⟨(cost d n).toNNReal, Real.toNNReal_pos.2 c, ((Robustness.Covers.Wide.exists_deep_wide X (K := 676 * (2 * K)) (by positivity)).and
    (eventually_ge_atTop (n + 1 : ℝ))).mono fun K' ⟨deep, long⟩ ω old m => ?_⟩
  have lim : Tendsto (m * ω ·) (𝓝[>] 0) (𝓝 0) := by simpa using old.const_mul (m : ℝ)
  intro η pη
  obtain ⟨e, pe, third⟩ := exists_pos_mul_lt (show 0 < η / 3 by positivity) (2 ^ (d + 1) * (3 * d + 5) * (A * (d + 1) ^ (d * K)))
  rw [mul_assoc, mul_assoc A] at third
  have error := (le_mul_of_one_le_left' (one_le_mul (one_le_pow₀ one_le_two) (le_add_left (by norm_num)))).trans third.le
  have part : η / 3 ≤ η := div_le_self η.2 (by norm_num)
  obtain ⟨θ, thin, pθ, one⟩ := (((Robustness.Covers.tendsto_deepModuleThinness lim d K m).eventually_le_const (show (0 : ℝ) < e / 4 by positivity)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨R, ⟨pR, R1⟩, many⟩ := (((eventually_gt_atTop 0).and (eventually_ge_atTop 1)).and (((tendsto_const_nhds (x := cost d K * m * (cost d K * m))).div_atTop (tendsto_id.atTop_mul_const (pow_pos pθ d))).eventually_le_const
    (show (0 : ℝ) < e / 2 by positivity))).exists
  have tiny {f : ℝ → ℝ} (c : Continuous f) (z : f 0 = 0) := (c.tendsto' 0 0 z).eventually_le_const (show (0 : ℝ) < η / 3 by positivity)
  obtain ⟨δ, pδ, narrow, slow, flat⟩ := ((eventually_le_nhds one_pos).and ((tiny (continuous_const_mul (cost d n * Frame.slope d * m)) (mul_zero _)).and (
    ((Set.finite_Icc 2 o).image (Nat.cast (R := ℝ))).eventually_all.2 fun t _ => (Finset.Icc 1 N).eventually_all.2
    fun k _ => tiny (f := fun δ => R * (k + δ + t) ^ d - R * (k + t) ^ d) (by fun_prop) (by simp)))).exists_gt
  refine ⟨(R * (N + o) ^ d).toNNReal, δ, ⟨pδ, narrow⟩, fun {Y h 𝒵} E big large fine mod small => ?_⟩
  have bound := mod.size
  have pos := div_pos pR big.3
  have vol {s : ℝ} (p : 0 ≤ s) : R / X.vol h * X.vol (s • h.1) = R * s ^ d := by have := big.3; rw [X.vol_smul h.2 p]; field_simp
  obtain ⟨M, deep, same, less, loss⟩ := deep big .polar fine mod old
  obtain ⟨W, φ, next, eq, reach, onto⟩ := exists_reaching (e := e) pos big deep wide lim ⟨pθ, one⟩ thin (by rwa [vol pθ.le])
  obtain ⟨χ, eχ⟩ : ∃ χ : Grand.PolyFun (Deg h), ⇑χ = E.obj.chi := ⟨Grand.GradedComplexes.hilbert E, rfl⟩
  have k := shows pos (χ := χ) big large ‹_› next (Robustness.Covers.tendsto_slower lim _) (areSmall_flat small)
    (fun a x => (eq a).trans ((same a (x.mono h.2 (by linarith))).trans (congrFun eχ a).symm)) φ onto
  rw [eχ] at k
  refine ⟨_, pos, relations φ 𝒵, R1.trans (div_mul_cancel₀ _ big.3.ne').ge, fun t mem => ?_⟩
  replace flat := flat t mem
  obtain ⟨strict, early⟩ : 1 < t ∧ t ≤ o := by obtain ⟨t, k, rfl⟩ := mem; exact ⟨Nat.one_lt_cast.2 k.1, Nat.cast_le.2 k.2⟩
  have late := strict.le
  replace far : N + 3 * d + t + 2 ≤ n := by linarith only [far, early]
  have lasts ⦃G : Deg h⦄ (up : 0 ≤ G.1) (cv : IsConvex G.1) (fine : IsFine 𝒵 (K' • ((convex P).polar h + G)) E) ⦃a : Deg h⦄ (x : IsConvex a.1)
      (y : IsConvex ((N + 3 * d + 1 : ℝ) • (convex P).polar h - a).1) : Far.Double.equationDefect (A := Native.free Y pos) (fun D : Deg h => Free.rows Y pos ↑(D + t • (convex P).polar h))
      (fun D => relations φ 𝒵 (D + t • (convex P).polar h)) G a ≤ .ofReal ((cost d n).toNNReal * Transport.loss ((convex P).polar h) G (Y.all.of G 1) E) + ↑(η / 3) := by
    have := free_cover_bound_of_cone φ (n := n) (a := a + t • (convex P).polar h) (K := K) next (areSmall_flat small) wider long up (.of cv) fine
      (fun a b z => (reach a b z).trans_le (less a b))
      (fun a i => by rw [eq, eq, reach _ _ (by simpa)]; exact loss a (i.mono h.2 (by linarith)) G)
      (sub_pos.2 strict) (Cvx.of x).congr ((Cvx.of y).add (Cvx.polar.smul (sub_nonneg.2 far))).congr
    rw [Real.coe_toNNReal _ c.le]
    refine le_trans (le_of_eq ?_) (this.trans (add_le_add le_rfl ((mul_le_mul_right (onto 1 ⟨le_rfl, by linarith⟩) _).trans ?_)))
    · simp only [Far.Double.equationDefect, add_right_comm a G]
    refine le_trans ?_ (ENNReal.coe_le_coe.2 third.le)
    rw [ENNReal.coe_mul (2 ^ _ * _)]
    exact mul_le_mul' (by norm_cast; nlinarith [Nat.one_le_two_pow (n := d + 1)]) (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' A1))
  refine ⟨lasts, fun {κ T g} plain kills => ?_⟩
  generalize relations φ 𝒵 = Z at k lasts
  have has {s : ℝ} (x : t ≤ s) (y : s ≤ 3 * d + t) := k.has (T := T) (t := s) plain (by linarith) (by linarith)
  obtain ⟨⟨_, u, v⟩, a, u', v'⟩ := And.intro (has le_rfl (by linarith)) (has (by linarith) le_rfl)
  have len {s : ℝ} (p : 0 ≤ s) := (k.size (a := s • (convex P).polar h) (Divisors.smul_mem p h.2)).trans (congrArg _ (vol p))
  have quot := @k.quot
  have up {V} (l : (Native.free Y pos).Lattice V) (j : ℕ) := l.mono (a := (j + t) • (convex P).polar h) (c := (j + δ + t) • (convex P).polar h) (smul_le_smul_of_nonneg_right (by linarith) big.nonneg)
  have growth (j) (o : j ∈ Finset.Icc 1 N) := gauge_sub (x := η / 3) (y := 0) (up k.top j) (a := .ofReal (R * (j + t) ^ d)) (by
    grw [len (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add_le]; exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 (flat j o))) (le_add_right (len (by positivity)).ge)
  refine ⟨⟨a - ∑ a ∈ T.t.support, T.t a * E.obj.chi (a + (3 * d + t + 1) • (convex P).polar h),
    ⟨k.top.twist _, (u.isNearlyRegularLattice_of_has (k.top.twist _).keeps).mono le_rfl (by simp), ?_, fun j o => ?_, ?_⟩,
    k.bot.twist _, (v.isNearlyRegularLattice_of_has (k.bot.twist _).keeps).mono le_rfl (third.le.trans part), ?_, fun j o => ?_, ?_⟩, fun _ => k.le _,
    fun j D => let ⟨z, m, l⟩ := kills j; le_trans (k.top.mono (a := D - g j + t • (convex P).polar h) (c := D + t • (convex P).polar h - z)
      ((sub_add_eq_add_sub ..).trans_le (sub_le_sub_left l _))) (k.kills m _), fun j o => ?_⟩
  · simpa only [add_sub_cancel, add_smul, add_assoc] using u'.mono le_rfl (bot_le (a := η))
  · simp only [← add_smul]; exact (growth j o).trans (ENNReal.coe_le_coe.2 (by rwa [add_zero]))
  · simp only [← add_smul]; exact (len (by positivity)).trans_le (ENNReal.ofReal_le_ofReal (by gcongr))
  · simpa only [add_smul, one_smul, add_assoc] using v'.mono le_rfl (error.trans part)
  · have l := Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Icc.1 o).2
    have later := ENNReal.ofReal_le_ofReal ((chi_le_chi_add_of_size_le E bound (t := j + t + 1) (k := n) ⟨by positivity, by linarith⟩ ⟨pδ.le, narrow⟩).trans (add_le_add le_rfl slow))
    rw [show j + t + 1 + δ = j + δ + t + 1 by ring, add_smul _ 1, add_smul _ 1, one_smul] at later
    simp only [← add_smul]
    refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (k.top.finite ((j + δ + t) • (convex P).polar h)) (QuaternionForms.Gauge.anti_right 𝔤 (bot_le (a := Z ((j + δ + t) • (convex P).polar h))))) ?_
    rw [QuaternionForms.Gauge.add_of_le _ (k.le _) (up k.bot j)]
    refine (QuaternionForms.Gauge.triangle ..).trans ((add_le_add (growth j o) (((quot (by linarith [j.cast_nonneg (α := ℝ)]) (by linarith)).trans later).trans (ENNReal.ofReal_add_le.trans (add_le_add ((k.onto (by linarith [j.cast_nonneg (α := ℝ)])
      (by linarith)).trans (add_le_add le_rfl (ENNReal.coe_le_coe.2 error))) (ENNReal.ofReal_coe_nnreal (p := η / 3)).le)))).trans ?_)
    rw [add_zero, add_assoc, add_left_comm, ← ENNReal.coe_add, ← ENNReal.coe_add, ← add_assoc, add_thirds]
  · simp only [← add_smul]; exact (QuaternionForms.Gauge.mono_left _ (k.le _)).trans ((len (by positivity)).trans_le (ENNReal.ofReal_le_ofReal (by gcongr)))
  simp only [← add_smul]
  refine (quot (by linarith [j.cast_nonneg (α := ℝ)]) (by linarith [Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Icc.1 o).2])).trans (ENNReal.ofReal_le_of_le_toReal ?_)
  simpa [add_smul _ (1 : ℝ), c.le] using cost_chi_le_mul_of_size_le E bound (t := j + t + 1) (k := n) ⟨by positivity, by linarith [Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Icc.1 o).2]⟩

end FormsAsCovers.Summit.Diagonal
