import Gln.GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.Unfolding

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.Limit FormsAsCovers.Graph Set Filter Topology NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global
open Grand.𝔸 (divisible)
open FormsAsCovers.Tube (view duration Stays Accurate)
open RamanujanBound.Cusp (GA global)
open scoped Matrix Matrix.Norms.Operator
variable {n N k : ℕ} {P : Type} [Divisors P] {S : Support P n} {ι : Type*} {F : Filter ι} [CountableInterFilter F] (A : Family S F) {B H : P → ℝ}

theorem exists_cycle_le (Λ : Type) [PseudoMetricSpace Λ] (k : ℕ) (legs : ∀ N ≠ 0, IsConvex fun p => legs (S.chain p) N) (d : IsDivisor B) (o : 0 ≤ B)
    (v : S.Vertical {B}) (cv : (allPlaces P).ConvexOn {p | 0 < B p} (-B)) (c : IsConvex H) : ∃ (a : ℕ) (C : A.sizes.germs), 0 ≤ C ∧
    ∀ {π : Patch (allPlaces P) k Λ} {ψ Z O g} {L : ℝ}, IsBand S π B ψ Z O → S.Proper {π.e} → 1 ≤ L → π.Bounded (L • H) → g ∈ addressed S π →
    (∀ᶠ p in deep S π.e, |g p| ≤ 1 ∧ (g p ≠ 0 → p ∈ O)) → |cycle A.degree π (ψ * g)| ≤ L ^ a • C := by
  have ⟨⟨X, x⟩, Y, y⟩ := And.intro d A.band
  obtain ⟨K, cK, dB, dτ, up⟩ : ∃ K, IsConvex K ∧ Dominates K B ∧ Dominates K S.band ∧ IsConvex (K - H) := by
    refine ⟨X + Y + H, (x.convex.add y.convex).add c, ⟨((x.1.add y.convex).add c).congr ?_, ((x.2.add y.convex).add c).congr ?_⟩,
      ⟨((x.convex.add y.1).add c).congr ?_, ((x.convex.add y.2).add c).congr ?_⟩, (x.convex.add y.convex).congr ?_⟩ <;> intro <;> dsimp <;> ring
  have ⟨_, cell, R, within⟩ := v
  obtain ⟨M, dies⟩ := A.exists_eventually_dies cell 1
  obtain ⟨C, const⟩ := A.const
  obtain ⟨e, price⟩ := Sheaves.price_exists_degreeNormBound_eq_pow C
  let g (r : ℕ) : ℝ := (2 * r) ^ e * (k * ((2 * r) ^ e) ^ (k - 1) * ((2 * 1) ^ C) ^ 2) * ((2 * r) ^ C + 1) ^ (M * ⌈R⌉₊ + 1)
  refine ⟨e * (k - 1), ⟨_, fun i => g (sizeIn (A.T i) K), ⟨_, ⟨K, cK, rfl⟩, (|g ·|), .of_forall fun _ => le_rfl⟩, rfl⟩,
    Eventually.of_forall fun _ => show 0 ≤ g _ by positivity, fun {π ψ Z O f L} h V one bd add le => ?_⟩
  obtain ⟨t, B', eq, test⟩ := h.exists_test A V legs cv bd add le
  refine (congrArg (fun x : Germ F ℝ => x ⊔ -x) eq.symm).trans_le ?_
  filter_upwards [test, dies (l := {B}) (by simpa [AreEffectiveDivisors] using ⟨d, o⟩) le_rfl within (Nat.le_succ _), const, A.rich.eventually (eventually_size cK), A.nef up,
    A.eff A.band S.band_nonneg, A.eff d o, A.eventually_twistMassLeCost cK d (.of_dominates dB (by simpa using .zero)), A.eventually_twistMassLeCost cK A.band (.of_dominates dτ (by simpa using .zero)),
    A.rich.eventually (Space.Dominates.eventually (Y := allPlaces P) (H := K) (u := B) ⟨dB.1, dB.2⟩)] with i ⟨on, test⟩ dies const ⟨big, nef⟩ up eτ eB cB cτ dom
  have big : (1 : ℝ) ≤ sizeIn (A.T i) K := mod_cast big
  have x := (Sheaves.normLE_todd_log big (dom _ nef)).1 (Sheaves.thick_liesOn B') <| test (L * sizeIn (A.T i) K) (one_le_mul_of_one_le_of_one_le one big) <| by
    convert (A.T i).Nef.smul_mem (zero_le_one.trans one) (add_mem nef up) using 1; module
  refine (x.le on).trans ((mul_le_mul_of_nonneg_left (((A.sheaf i).mass dies).trans
    ((A.sheaf i).mass_obj_le_pow eτ (by unfold Objects.cost; positivity) cτ (A.mass i) _ (by simpa using ⟨eB, cB⟩))) x.nonneg).trans_eq ?_)
  simp only [price _ const, Objects.cost, const, g, Multiset.card_singleton, Function.comp, smul_eq_mul]; ring

theorem continuous_bump [NeZero n] [NeZero N] {δ : ℝ} (p : 0 < δ) (h : Marked n N) : Continuous fun x : Global.Frame n => Global.bump δ h (span N x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨C, le⟩ := bump_lipschitz p h (mark N x)
  have lim : Tendsto (fun y : Global.Frame n => ‖(x.1⁻¹ * y.1).1 - 1‖) (𝓝 x) (𝓝 0) :=
    ((Units.continuous_val.comp (continuous_const.mul continuous_fst)).sub continuous_const).norm.tendsto' _ _ (by simp)
  have same (i j) : ∀ᶠ y : Global.Frame n in 𝓝 x, (x.2.1 i j).1 - (y.2.1 i j).1 ∈ 𝔸.multiples N :=
    ((𝔸.isOpen_multiples (NeZero.ne _)).preimage (f := fun y : Global.Frame n => (x.2.1 i j).1 - (y.2.1 i j).1) (by fun_prop)).mem_nhds (by simp)
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (mul_zero C ▸ lim.const_mul C))
  filter_upwards [lim.eventually_le_const (u := 2⁻¹) (by simp), eventually_all.2 fun i => eventually_all.2 (same i)] with y near same
  have a := le _ 1 near
  have b := le 1 (x.1⁻¹ * y.1) (by simp)
  simp only [show (mark N x).1 = x.1 from rfl, mul_inv_cancel_left, mul_one, Units.val_one, norm_sub_rev (1 : Matrix _ _ ℝ)] at a b
  rw [span, ← (Tests.Cusp.mark_eq (x := (y.1, x.2)) (y := y)).2 ⟨rfl, same⟩]
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 a, sub_le_iff_le_add'.2 b⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {U : Set (GL (Fin n) ℝ)} {τ : P → ℝ → ℝ} {δ ε ρ w : ℝ}

structure Tight (U : Set (GL (Fin n) ℝ)) (ρ : ℝ) : Prop extends NearlyFixesDualBasis U where
  small : ∀ a ∈ U, ‖a.1 - 1‖ ≤ 5⁻¹
  linear : ∀ a ∈ U, ∀ y ∈ frames n, ∀ γ, a = y.1 * intCastGL ℝ γ → (a, 1) ∈ frames n
  spot : ∀ a ∈ U, |Real.log (|a.1.det|)| ≤ ρ

variable (n) in
theorem exists_tight (p : 0 < ρ) : ∃ r > 0, ∃ U : Set (GL (Fin n) ℝ), Tight U ρ ∧ ∀ g, ‖g.1 - 1‖ ≤ r → U ∈ 𝓝 g := by
  obtain ⟨r, q, U, s, nhd⟩ := exists_nearlyFixesDualBasis n
  have a : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, ‖g.1 - 1‖ < 5⁻¹ := (Units.continuous_val.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by simp)
  have b : ∀ᶠ g : GL (Fin n) ℝ in 𝓝 1, |Real.log (|g.1.det|)| < ρ :=
    (Units.continuous_val.matrix_det.abs.continuousAt.log (by simp)).abs.eventually_lt continuousAt_const (by simpa)
  obtain ⟨V, m, c, sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem (nhd 1 (by simpa using q.le)) (a.and (eventually_linear.and b)))
  obtain ⟨r, p, l⟩ := ((Metric.nhds_basis_closedBall (x := (1 : Matrix (Fin n) (Fin n) ℝ))).comap Units.val).mem_iff.1
    ((Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℝ)).nhds_eq_comap 1 |>.ge (eventually_mem_nhds_iff.2 m))
  exact ⟨r, p, V, ⟨⟨s.1.of_isClosed_subset c fun _ m => (sub m).1, fun _ m => s.2 _ (sub m).1, fun _ m => s.3 _ (sub m).1⟩, fun _ m => (sub m).2.1.le,
    fun _ m => (sub m).2.2.1, fun _ m => (sub m).2.2.2.le⟩, fun g b => l (mem_closedBall_iff_norm.2 b)⟩

variable [NeZero n] [NeZero N] (K : Atlas (allPlaces P) (frank n) (Flat.Label n) (frames n) (Lattices n N))

variable (S U τ δ ε ρ) in
structure IsAtlas : Prop where
  isChart (h) : IsChart (fun p => view (S.chain p) 1) τ N δ ε h.1 (K.patch h)
  point (h p) : K.point h p = span N (move h.1 ((K.patch h).label p))
  core {h z} : z ∈ K.core h → ∃ g : GL (Fin n) ℝ, span N (h.1 * (g, 1)) = z ∧ ‖g.1 - 1‖ ≤ δ
  units : HasUnits S.chain
  fixed (p : P) : (S.chain p).IsFixed
  sharp (p : P) : (S.chain p).fieldMirror.z = 0
  tight : Tight U ρ
  sub {g : GL (Fin n) ℝ} : ‖g.1 - 1‖ ≤ max δ ε → U ∈ 𝓝 g

namespace IsAtlas
variable {K} (a : IsAtlas S U τ δ ε ρ K) {h y : frames n}
include a

theorem chart (p : 0 < w) (nar : Narrow w {g | h.1.1⁻¹ * g ∈ U}) : Chart N S U h.1 (K.patch h) τ δ ε w :=
  ⟨a.isChart h, a.units, a.fixed, a.sharp, NeZero.ne N, h.2, a.tight.1, fun _ l => mem_of_mem_nhds (a.sub (le_max_of_le_right l)), p, nar⟩

theorem of_core {x : Global.Frame n} (m : span N x ∈ K.core h) (u : h.1.1⁻¹ * x.1 ∈ U) :
    span N x = span N (h.1 * (h.1.1⁻¹ * x.1, 1)) ∧ ‖(h.1.1⁻¹ * x.1).1 - 1‖ ≤ δ := by
  obtain ⟨g, e, l⟩ := a.core m
  obtain ⟨γ, (eq : x.1 = h.1.1 * g * _), -⟩ := span_eq.1 e
  rw [mul_assoc, ← inv_mul_eq_iff_eq_mul] at eq
  obtain rfl : γ = 1 := eq_of_near (g := g) (eq ▸ a.tight.small _ u) (by simpa using a.tight.small _ (mem_of_mem_nhds (a.sub (le_max_of_le_left l))))
  rw [eq, map_one, mul_one]; exact ⟨e.symm, l⟩

theorem whole {x : Global.Frame n} {p} (m : span N x ∈ K.core h) (u : h.1.1⁻¹ * x.1 ∈ U) (s : Stays (sight (S.chain p) x)) (acc : Accurate (sight (S.chain p) x) N)
    (l : (S.chain p).zp N < duration (sight (S.chain p) x)) : basis h.1 (K.patch h) p = x.1 ∧ (K.patch h).e p = duration (sight (S.chain p) x) - (S.chain p).zp N := by
  obtain ⟨e, near⟩ := a.of_core m u
  obtain ⟨s, acc, d⟩ := same_tube e s acc
  obtain ⟨f, e⟩ := (a.isChart h).core near s acc (by simpa [d])
  exact ⟨by rw [basis, f, mul_inv_cancel_left], by simpa [d] using e⟩

theorem inner {b : Lattices n N → ℝ} (c : Continuous fun x => b (span N x)) (sub : b.support ⊆ K.core h) (ne : b (span N y.1) ≠ 0) (u : h.1.1⁻¹ * y.1.1 ∈ U) :
    Inner N S U h.1 (K.patch h) y.1 := ⟨y.2, by
  filter_upwards [((continuous_const_mul h.1.1⁻¹).comp (continuous_const_mul y.1.1)).tendsto' 1 _ (by simp) (a.sub (le_max_of_le_left (a.of_core (sub ne) u).2)),
    (c.comp (continuous_const.mul (continuous_id.prodMk continuous_const)) : Continuous fun g => b (span N (y.1 * (g, 1)))).continuousAt.eventually_ne
      (show b (span N (y.1 * 1)) ≠ 0 by rwa [mul_one])] with g (u : h.1.1⁻¹ * _ ∈ U) ne
  exact ⟨u, fun _ => a.whole (x := y.1 * (g, 1)) (sub ne) u⟩⟩

theorem reach {x} (m : lat N x ∈ K.core h) : ∃ γ, ∃ y : frames n, h.1.1⁻¹ * y.1.1 ∈ U ∧ coframe y = global γ * x := by
  obtain ⟨g, e, l⟩ := a.core m
  have u := mem_of_mem_nhds (a.sub (le_max_of_le_left l))
  obtain ⟨z, mem, eq, -⟩ := (Tests.Cusp.exists_size n N).choose_spec.2 x⁻¹
  obtain ⟨γ, (k : h.1.1 * g = _), -⟩ := span_eq.1 (eq.trans e.symm)
  obtain ⟨γ, y, b, eq⟩ := exists_coframe (x := ⟨_, mul_mem h.2 (a.tight.linear g u _ (mul_mem (inv_mem h.2) mem) γ
    ((eq_inv_mul_of_mul_eq k).trans (mul_assoc ..).symm))⟩) e.symm
  exact ⟨γ, y, by simpa [b], eq⟩

theorem span_frameAt : ∀ᶠ M in divisible, ∀ᶠ p in deep S (K.patch h).e, span N (frameAt S h.1 (K.patch h) M p) = K.point h p := by
  obtain ⟨w, nar, p⟩ := (((eventually_narrow (a.tight.about h.1)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  have C := a.chart p nar
  filter_upwards [𝔸.divisible_dvd (NeZero.ne N), 𝔸.divisible_ne_zero] with M d z
  filter_upwards [C.frameAt_spec z, deep_gt .zero, deep_gt (small_primeOrder C.level).1] with p f q l
  rw [a.point]
  exact (span_unique (C.stays q) (same_real (y := frameAt S h.1 (K.patch h) M p) (C.stays q) rfl).1 (C.accurate q) (f.2.mono d)
    (zp_auxiliary_chain_eq.trans_lt (l.trans_le (C.le_duration q))) (by simp [spot_span, frameAt, basis, Global.move]; positivity)).symm

theorem duration_eq {p} (q : 0 < (K.patch h).e p) (m : K.point h p ∈ K.core h) : duration (tube S h.1 (K.patch h) p) = (K.patch h).e p + (S.chain p).zp N :=
  have C := a.isChart h
  sub_eq_iff_eq_add.1 (a.whole (a.point h p ▸ m) (by simpa [Global.move] using mem_of_mem_nhds (a.sub (le_max_of_le_right (C.near q)))) (C.stays q) (C.accurate q)
    (by simpa using q.trans_le (C.le q))).2.symm

theorem spot_near {p z} (q : 0 < (K.patch h).e p) (m : z ∈ K.core h) : dist (spot (K.point h p)) (spot z) ≤ 2 * ρ := by
  obtain ⟨g, rfl, l⟩ := a.core m
  rw [a.point, Global.move, spot_mul, spot_mul, dist_add_left, spot_span, spot_span, dist_neg_neg, two_mul]
  exact (abs_sub ..).trans (add_le_add (a.tight.spot _ (mem_of_mem_nhds (a.sub (le_max_of_le_right ((a.isChart h).near q)))))
    (a.tight.spot _ (mem_of_mem_nhds (a.sub (le_max_of_le_left l)))))

theorem spot_point (p) : spot (K.point h p) = Real.log (density (basis h.1 (K.patch h) p)) := by rw [a.point, spot_span, ← Real.log_inv]; rfl

end IsAtlas

variable (S τ) in
structure IsProfile (B : P → ℝ) (ψ : ℝ → ℝ) (J : Set ℝ) : Prop where
  div : IsDivisor B
  nonneg : 0 ≤ B
  vertical : S.Vertical {B}
  concave : (allPlaces P).ConvexOn {p | 0 < B p} (-B)
  smooth : ContDiff ℝ 1 ψ
  compact : IsCompact J
  mem : ∀ s ∈ J, ψ s ∈ Ioc 0 1
  eq {h p} : 0 < (K.patch h).e p → spot (K.point h p) ∈ J →
    0 ≤ (K.patch h).main p ∧ B p = max (τ p (spot (K.point h p)) * ψ (spot (K.point h p)) - (S.chain p).zp N) 0

namespace IsProfile
variable {K} {ψ : ℝ → ℝ} {J : Set ℝ} (b : IsProfile S τ K B ψ J) (a : IsAtlas S U τ δ ε ρ K) {h : frames n}
include a b

theorem isBand (C : Chart N S U h.1 (K.patch h) τ δ ε w) (act : ∀ p, 0 < (K.patch h).e p → spot (K.point h p) ∈ J) :
    IsBand S (K.patch h) B (onPatch h.1 (K.patch h) ((ψ ∘ Real.log) ∘ density)) (fun p => (S.chain p).zp N)
      {p | duration (tube S h.1 (K.patch h) p) = (K.patch h).e p + (S.chain p).zp N} := by
  have (p) (q : 0 < (K.patch h).e p) : ∃ x ∈ Ioc 0 1, onPatch h.1 (K.patch h) ((ψ ∘ Real.log) ∘ density) p = x ∧ 0 ≤ (K.patch h).main p ∧
      B p = max (((K.patch h).main p + duration (tube S h.1 (K.patch h) p)) * x - (S.chain p).zp N) 0 :=
    ⟨_, b.mem _ (act p q), by simp [onPatch, q, a.spot_point], (b.eq q (act p q)).imp_right fun e => by rw [e, C.main q, sub_add_cancel, a.point, spot_span]⟩
  have z (p) := (S.chain p).fibreWeight_nonneg N
  refine ⟨b.div, b.nonneg, b.vertical, C.labelled_density fun x p => b.smooth.contDiffAt.comp x (Real.contDiffAt_log.2 p.ne'), fun p => ?_, (small_primeOrder C.level).1,
    fun p => ?_, fun p (d : _ = _) q => ?_⟩
  · by_cases q : 0 < (K.patch h).e p
    exacts [have ⟨_, m, e, _⟩ := this p q; e ▸ Ioc_subset_Icc_self m, by simp [onPatch, q]]
  · by_cases q : 0 < (K.patch h).e p
    · obtain ⟨x, m, e, o, eq⟩ := this p q
      grw [e, eq, ← le_max_left]; nlinarith [m.1, C.le_duration q]
    · simpa [onPatch, q] using add_nonneg (b.nonneg p) (z p)
  obtain ⟨x, m, e, o, eq⟩ := this p q
  rw [e, eq, d, max_le_iff]; constructor <;> nlinarith [m.1, m.2, z p]

end IsProfile

section
variable {Λ : Type} [PseudoMetricSpace Λ] {π : Patch (allPlaces P) k Λ} {ψ Z g : P → ℝ} {O : Set P} {m : ℝ} (band : IsBand S π B ψ Z O) (pm : 0 < m)
  (low : ∀ p, 0 < π.e p → m ≤ ψ p)
include band pm low

theorem IsBand.proper : S.Proper {π.e} := by
  refine ⟨by simpa using on_e.1, Support.isLower_vertical (Half.vertical_of_le (l' := {m • π.e}) band.vertical band.small ?_)
    ((Under.rfl (l := 0)).cons m⁻¹ (by simp [abs_of_pos pm, pm.ne']))⟩
  simp only [Multiset.mem_singleton, forall_eq, exists_eq_left]
  refine fun p => (abs_of_nonneg (mul_nonneg pm.le (π.isLabel.nonneg p))).trans_le (le_trans ?_ ((band.ge p).trans (add_le_add (le_abs_self _) (le_abs_self _))))
  obtain q | q := (show 0 ≤ π.e p from π.isLabel.nonneg p).eq_or_lt
  exacts [by simp [← q], by grw [low p q]]

theorem IsBand.exists_inv : ∃ u ∈ labelled π, ∀ p, 0 < π.e p → u p = (ψ p)⁻¹ := by
  obtain ⟨-, v, eq⟩ := band.weight
  have l : LipschitzWith (m⁻¹ * m⁻¹).toNNReal fun x : ℝ => (max x m)⁻¹ := .of_dist_le' fun x y => by
    have a := le_max_right x m
    have b := le_max_right y m
    rw [dist_inv_inv₀ (by positivity) (by positivity), ← mul_inv, inv_mul_eq_div]
    exact div_le_div₀ dist_nonneg (abs_max_sub_max_le_abs ..) (by positivity) (mul_le_mul (a.trans (le_abs_self _)) (b.trans (le_abs_self _)) pm.le (abs_nonneg _))
  exact ⟨_, ofWeight_mem π (.mk _ (l.locallyLipschitz.comp v.lipschitz)), fun p q => by simp [ofWeight, ← eq p q, q, low p q]⟩

set_option backward.isDefEq.respectTransparency true in
theorem IsBand.cycle_le {E : Type*} [Values E] (I : Degree S E) {D : E} {s : ℝ}
    (le : ∀ {g}, g ∈ addressed S π → (∀ᶠ p in deep S π.e, |g p| ≤ 1 ∧ (g p ≠ 0 → p ∈ O)) → |cycle I π (ψ * g)| ≤ D) (add : g ∈ addressed S π)
    (core : ∀ᶠ p in deep S π.e, g p ≠ 0 → p ∈ O) (ps : 0 < s) (small : ∀ᶠ p in deep S π.e, |g p| ≤ s) : |cycle I π g| ≤ s • m⁻¹ • D := by
  have V := band.proper pm low
  obtain ⟨u, lab, val⟩ := band.exists_inv pm low
  have pos : 0 < m / s := div_pos pm ps
  have mem : (m / s) • (u * g) ∈ addressed S π := (addressed S π).smul_mem ((addressed S π).mul_mem (addressed_of_labelled lab) add) _
  have x := le mem <| by
    filter_upwards [core, small, deep_gt .zero] with p core small q
    have l := low p q
    have := pm.trans_le l
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, val p q, ← mul_assoc]
    refine ⟨?_, fun ne => core (right_ne_zero_of_mul ne)⟩
    rw [abs_mul, abs_of_pos (mul_pos pos (inv_pos.2 this))]
    exact le_of_le_of_eq (b := m / s * m⁻¹ * s) (by gcongr) (by field_simp)
  have t := tame_of_addressed add
  have t' := (tame S π).smul_mem (m / s) t
  have e : ψ * (m / s) • (u * g) =ᶠ[deep S π.e] (m / s) • g := by
    filter_upwards [deep_gt .zero] with p q
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, val p q, mul_left_comm (ψ p) (m / s), mul_inv_cancel_left₀ (pm.trans_le (low p q)).ne']
  have b : ψ * (m / s) • (u * g) ∈ addressed S π := mul_mem (addressed_of_labelled band.weight) mem
  have z := small_of_eq (g := ψ * (m / s) • (u * g)) b.1 t' e
  rw [cycle_congr (v := ψ * (m / s) • (u * g)) (u := (m / s) • g) I V t' z, cycle_smul I V add] at x
  generalize cycle I π g = c at x ⊢
  have y := (Values.abs_smul_le (m / s)⁻¹ ((m / s) • c)).trans (smul_le_smul_of_nonneg_left x (abs_nonneg (m / s)⁻¹))
  rwa [inv_smul_smul₀ pos.ne', abs_of_pos (inv_pos.2 pos), inv_div, div_eq_mul_inv, mul_smul] at y

end

variable {K} in
theorem IsProfile.exists_norms {ψ J} (b : IsProfile S τ K B ψ J) (a : IsAtlas S U τ δ ε ρ K) (legs : ∀ N ≠ 0, IsConvex fun p => legs (S.chain p) N) (c : IsConvex H) :
    ∃ (e : ℕ) (D : A.sizes.germs), 0 ≤ D ∧ ∀ {h : frames n} {w} {L : ℝ}, Chart N S U h.1 (K.patch h) τ δ ε w → (∀ p, 0 < (K.patch h).e p → spot (K.point h p) ∈ J) →
    1 ≤ L → (K.patch h).Bounded (L • H) → S.Proper {(K.patch h).e} ∧ CycleLE N A.degree h.1 (K.patch h) (L ^ e • D) := by
  obtain ⟨e, D, pos, le⟩ := exists_cycle_le A (Flat.Label n) (frank n) legs b.div b.nonneg b.vertical b.concave c
  obtain ⟨m, pm, low⟩ := b.compact.exists_forall_le' b.smooth.continuous.continuousOn (b.mem · · |>.1)
  refine ⟨e, m⁻¹ • D, smul_nonneg (inv_pos.2 pm).le pos, fun {h w L} C act one bd => ?_⟩
  have band := b.isBand a C act
  have l (p) (q : 0 < (K.patch h).e p) : m ≤ onPatch h.1 (K.patch h) ((ψ ∘ Real.log) ∘ density) p := by simpa [onPatch, q, a.spot_point] using low _ (act p q)
  rw [smul_comm]
  exact ⟨band.proper pm l, fun _ add core _ => band.cycle_le pm l A.degree (le band (band.proper pm l) one bd) add core⟩

end FormsAsCovers.Boundary.FinitePlaceVanishing
