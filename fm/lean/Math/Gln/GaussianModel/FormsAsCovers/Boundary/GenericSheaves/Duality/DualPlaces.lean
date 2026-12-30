import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.Defs
import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.MirrorCoordinates

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.𝔸 Grand.Chain Grand.Limit FormsAsCovers.Graph Filter Topology NumberField MeasureTheory
open Tube (position)
open Bars (Whole)
open scoped Matrix ContDiff

variable {n : ℕ} [HasField n] {P : Type} {ψ : ℝ → ℝ}

theorem isFinite_fmirror {c : Chain n} : Graph.IsFinite c.fieldMirror ↔ Graph.IsFinite c := by
  rw [Graph.IsFinite, ← fieldMirror_z, fmirror_fmirror, fieldMirror_z, and_comm]; rfl

theorem isChains_fmirror [Divisors P] {c : P → Chain n} (h : IsChains c) : IsChains fun p => (c p).fieldMirror :=
  have u := hasUnits_fmirror (c := c) ⟨h.2, h.3⟩
  ⟨(h.1 · |>.isFixed_fieldMirror), u.1, u.2⟩

theorem whole_fmirror {c : Chain n} (h : Whole c) : Whole c.fieldMirror := h.mirror.smul _

@[reducible] def reflected (I : PairPlaces n P) : PairPlaces n P where
  toMeets := I.toMeets
  pair p := ⟨(pair p).chain.fieldMirror, (pair p).det.fieldMirror, (pair p).fixed.isFixed_fieldMirror, (pair p).det_fixed.isFixed_fieldMirror, (pair p).second,
    by simpa only [Chain.fmirror_fmirror] using (pair p).first⟩
  chains := isChains_fmirror (PairPlaces.chains P)
  dets := isChains_fmirror (PairPlaces.dets P)
  exists_exponent m := let ⟨φ, e⟩ := PairPlaces.exists_exponent m; ⟨(φ.1.exponentFieldMirror, φ.2.exponentFieldMirror), fun p => by
    simp only [e, Pair.val, AddMonoidHom.coprod_apply, ← Chain.fieldMirror_val, Chain.fmirror_fmirror]⟩
  size conv := by
    obtain ⟨C, le⟩ := PairPlaces.size conv
    have act (g : GL (Fin (base n)) 𝔸) : ∃ D ≥ 0, ∀ φ : Test (Fin (base n)) ℝ, (g • φ).chebNorm ≤ D * φ.chebNorm := (Operator.act g).bound
    obtain ⟨D, _, a⟩ := act (twist _)
    obtain ⟨E, _, b : ∀ φ : Test _ ℝ, (Test.mirror φ).chebNorm ≤ _⟩ := (Operator.mirror (n := base n)).bound
    refine ⟨|C| * (D * E), fun φ => ?_⟩
    have : φ.exponentFieldMirror.val.chebNorm ≤ D * (E * φ.val.chebNorm) := by
      grw [show φ.exponentFieldMirror.val = twist (base n) • Test.mirror φ.val from Test.fmirror_eq φ.val, a, b]
    simpa only [Chain.fieldMirror_val, mul_assoc] using (le φ.exponentFieldMirror).trans (mul_le_mul (le_abs_self C) this (Test.chebNorm_nonneg _) (abs_nonneg C))

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

section
variable [RankOne n] {c : Chain n} (f : c.IsFixed)
include f

theorem graph_fmirror (σ) : graph c.fieldMirror (-σ) = σ.exp * graph c σ := by
  have key {c : Chain n} {σ} (f : c.IsFixed) (z : graph c σ ≠ 0) : graph c.fieldMirror (-σ) = σ.exp * graph c σ := by
    obtain ⟨h, m, rfl, s⟩ := exists_frame f z
    obtain ⟨h', m', e, s', d, -⟩ := Tube.exists_mirror_frame m s
    rw [show -position h = position h' by simp [position, e], graph_position f.isFixed_fieldMirror m' s', graph_position f m s, ← d, position, Real.exp_neg,
      Real.exp_log (absDet_pos h), inv_mul_cancel_left₀ (absDet_pos h).ne']
  by_cases z : graph c σ = 0
  swap; · exact key f z
  rw [z, mul_zero]
  exact by_contra fun ne => by simpa [z, ne, Chain.fmirror_fmirror] using key f.isFixed_fieldMirror ne

theorem band_dual_profile (ψ) : band c.fieldMirror (profile ψ) = band c ψ := by
  rw [band, ← tsum_comp_neg]
  refine tsum_congr fun σ => ?_
  rw [graph_fmirror f, profile, neg_neg, Real.exp_neg]; field_simp

theorem summable_graph_mul [IsGauss (Fld n)] [NeZero n] (k : Continuous ψ) (s : HasCompactSupport ψ) : Summable fun σ => graph c σ * ψ σ := by
  obtain ⟨C, b⟩ := (s.mul_right (f' := fun σ => (-(σ / 2)).exp)).exists_bound_of_continuous (by fun_prop)
  exact summable_graph f (C := C) fun σ => by simpa [Real.exp_neg, mul_inv_le_iff₀, Real.exp_pos] using b σ

end

variable [IsGauss (Fld n)]

def IsLocal (Ω : Set P) (c : P → Chain n) (d : P → Chain (base n)) : Prop := ∀ g (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → 0 ≤ ψ →
  0 < ψ (-RamanujanBound.Change.detPos g) → ∃ ε > 0, ∃ R, ∀ p ∈ Ω, ∀ x, Bars.Long ((ratGL (Lower.squares n).mat * resGL n g) • c p) ε 2 x → x ≤ R * band (d p) ψ

variable (P) [PairPlaces n P] [NeZero n] (two : 2 ≤ frank n) (whole : ∀ᶠ p in almost P, Whole (pair p).chain)
include two whole

open Lower in
theorem bar_le_bump (Q : Square n) {σ : ℝ} (b : ContDiffBump σ) : ∀ᶠ p in almost P,
    ∀ a ∈ {a : GL (Fin n) 𝔸 × GL (Fin n) ℝ | a.1 ∈ linearGL n ∧ a.2 ∈ interior {g | Q.Near g} ∧ position (a.1⁻¹ * up a.2) ∈ Metric.ball σ b.rIn},
      (pair p).chain.z = 0 → Tri ((ratGL Q.mat * a.1) • (pair p).chain) a.2 → ∀ ρ, Bar ((up a.2)⁻¹ • (ratGL Q.mat * a.1) • (pair p).chain) ρ → ρ ≤ band (pair p).det b := by
  refine eventually_of_nhds fun ⟨h, g⟩ ⟨lin, near, lt⟩ => ?_
  obtain ⟨f, ef⟩ : ∃ f : GL (Fin n) 𝔸 × GL (Fin n) ℝ → _, f = fun a => ratGL Q.mat * h * (ratGL Q.mat * a.1)⁻¹ * up a.2 := ⟨_, rfl⟩
  have cf : Tendsto f (𝓝 (h, g)) (𝓝 (up g)) := ef ▸ Continuous.tendsto' (by fun_prop) _ _ (by group)
  have real (g : GL (Fin n) ℝ) : realGL (up g) = g := realGL_joinGL g 1
  have cr := (continuous_realGL.tendsto' _ _ (real g)).comp cf
  have cu := (continuous_up.tendsto g).comp cr
  have ck := cu.inv.mul cf
  rw [inv_mul_cancel] at ck
  refine ⟨_, (cr.eventually (isOpen_interior.mem_nhds near)).and <|
    ((((continuous_absDet.tendsto _).comp (cu.const_mul h⁻¹)).log (absDet_pos _).ne').neg.eventually (Metric.isOpen_ball.mem_nhds lt)).and <|
    ck.eventually (eventually_unseen.and ((continuous_inv.tendsto' 1 1 inv_one).eventually eventually_unseen)), ?_⟩
  filter_upwards [bar_le_flat P Q (τ := fun p => band (pair p).det b) two whole lin
    (let ⟨H, K, x, y, e⟩ := (PairPlaces.dets P).flatOn_finite_band b.contDiff b.hasCompactSupport; ⟨H, K, x, y, fun p m => e p ((pair p).isFinite_det.2 m)⟩)
    (fun _ => band_nonneg _ b.nonneg') (Metric.isOpen_ball (x := σ) (ε := b.rIn)) fun s m p => by
      simpa [b.one_of_mem_closedBall (Metric.ball_subset_closedBall m)] using!
        (summable_graph_mul (pair p).det_fixed b.continuous b.hasCompactSupport).le_tsum s fun _ _ => mul_nonneg (graph_nonneg ..) b.nonneg]
    with p H a ⟨near, lt, u, v⟩ z t ρ bar
  have := t.unseen bar (v (by simp [real])) (by rw [inv_inv]; exact u (by simp [real]))
  simp only [Function.comp] at this
  rw [show ((up (realGL (f a)))⁻¹ * f a)⁻¹⁻¹ • (up a.2)⁻¹ • (ratGL Q.mat * a.1) • (pair p).chain = (up (realGL (f a)))⁻¹ • (ratGL Q.mat * h) • (pair p).chain by
    generalize realGL (f a) = g; simp only [smul_smul, ef]; congr 1; group] at this
  exact H _ ⟨near, lt⟩ (by simpa) this.1 ρ this.2

open Lower in
theorem exists_isLocal : ∃ U ∈ almost P, IsLocal {p ∈ U | (pair p).chain.z = 0} (fun p => (pair p).chain) fun p => (pair p).det := by
  unfold IsLocal
  generalize squares n = Q
  let b (σ : ℚ) (j : ℕ) : ContDiffBump (σ : ℝ) := ⟨1 / (j + 1), 2 * (1 / (j + 1)), by positivity, lt_two_mul_self (by positivity)⟩
  refine ⟨_, whole.and (eventually_countable_forall.2 fun σ => eventually_countable_forall.2 fun j => bar_le_bump P two whole Q (b σ j)), fun h ψ k s o pos => ?_⟩
  rw [show -RamanujanBound.Change.detPos h = position (resGL n h)⁻¹ by simp [position, absDet_restrictScalarsGL, ← Grand.Cusp.log_detNorm, Grand.Cusp.detNorm_apply]] at pos
  have lin := restrictScalarsGL_mem n h
  generalize resGL n h = h at *
  obtain ⟨r, pr, big⟩ := Metric.eventually_nhds_iff.1 (k.continuous.continuousAt.eventually_const_lt (half_lt_self pos))
  obtain ⟨j, lj⟩ := exists_nat_one_div_lt (div_pos pr three_pos)
  obtain ⟨σ, lσ⟩ := exists_rat_near (position h⁻¹) (Nat.one_div_pos_of_nat (n := j))
  obtain ⟨C, zC, compare⟩ := exists_compare (cube_nonneg (n := n)) cube_zero
  have small : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, position (h⁻¹ * up g) ∈ Metric.ball (σ : ℝ) (b σ j).rIn :=
    (((continuous_absDet.comp (continuous_up.const_mul h⁻¹)).tendsto _).log (absDet_pos _).ne').neg.eventually
      (Metric.isOpen_ball.mem_nhds (by simpa only [Function.comp, map_one, mul_one] using! lσ))
  obtain ⟨ε, zε, -, std⟩ := exists_standard (inter_mem (interior_mem_nhds.2 Q.eventually_near) (small.and (eventually_inv compare)))
  refine ⟨ε, zε, C * (ψ (position h⁻¹) / 2)⁻¹, fun p ⟨⟨w, a⟩, sharp⟩ ρ ⟨t, y, d, bars, long⟩ => ?_⟩
  obtain ⟨-, g, m, -, T, born⟩ := std bars (w.smul _) (by simpa)
  rw [mul_assoc, ← div_le_iff₀' zC, band, ← tsum_mul_left]
  refine (a σ j (h, g) ⟨lin, m.1, m.2.1⟩ sharp T _ fun k =>
    ⟨_, _, (bars.lt k).le, (born k).1, (born k).2, (div_le_iff₀' zC).2 ((long k).trans (le_trans ?_ (m.2.2 _ (bars.lt k).le)))⟩).trans <|
    Summable.tsum_le_tsum (fun x => ?_) (summable_graph_mul (pair p).det_fixed (b σ j).continuous (b σ j).hasCompactSupport) ((summable_graph_mul (pair p).det_fixed k.continuous s).mul_left _)
  · rw [map_inv, inv_inv, smul_inv_smul]
    exact measureReal_mono (fun x m => ⟨integral_iff.2 m.2, fun j => (Bars.abs_real_le x j).trans m.1⟩) (isCompact_brick 1).measure_ne_top
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (graph_nonneg ..)
  obtain far | l := le_or_gt (2 * (1 / (j + 1 : ℝ))) (dist x σ)
  · exact ((b σ j).zero_of_le_dist far).trans_le (mul_nonneg (by positivity) (o x))
  exact (b σ j).le_one.trans ((one_le_inv_mul₀ (half_pos pos)).2 (big (by linarith [dist_triangle_right x (position h⁻¹) σ, Real.dist_eq (position h⁻¹) σ])).le)

end FormsAsCovers.Boundary.Long.Mirror
