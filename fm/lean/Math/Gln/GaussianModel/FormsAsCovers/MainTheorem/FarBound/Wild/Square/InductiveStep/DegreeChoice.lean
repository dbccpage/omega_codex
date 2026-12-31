import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.ThetaUnits

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting
open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit Filter Topology Far.Halves Set Covers Polytopes
open Grand.Variety (late)
open Summit.Transport (IsAmple)
open scoped Grand.Volume
variable {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} (D : Data X c) (H : (convex P).Convex)

structure Data.IsLargeIndex (j : ℕ) : Prop where
  big : ∃ k ≥ (0 : ℝ), D.total.IsBig (c.Θ.Q D.χ j + k • legs D.χ)
  close (m : ℕ) : D.half.Below (D.π (c.Θ.Q D.χ m)) ((2 : ℝ) • D.π (c.Θ.Q D.χ j))
  below ⦃A : P → ℝ⦄ : IsConvex A → ∃ C > (0 : ℝ), D.half.Below A (C • D.π (c.Θ.Q D.χ j))

theorem Data.eventually_isLargeIndex : ∀ᶠ j in atTop, D.IsLargeIndex j := by
  filter_upwards [eventually_big D.shtukas c.Θ, D.hosts.close 2 one_lt_two, D.eventually_below] with j a b k using ⟨a, b, k.1⟩

structure Data.IsWide : Prop where
  deg (j : ℕ) : D.π (c.Θ.Q D.χ j) ∈ Deg H ∧ D.hosts.Z.W j ∈ Deg H
  first : X.first ∈ Deg H
  own : D.π majorant ∈ Deg H
  unit (i : ℕ) : D.unit i ∈ Deg H
  sup (m j : ℕ) (κ r : ℚ) (i : ℕ) : letI A := c.Θ.polar D.χ 1 j κ ((r : ℝ) • majorant) i; IsConvex A → D.π (c.Θ.Q D.χ m ⊔ A) ∈ Deg H

omit [NeZero d] in
theorem Data.eventually_wide : ∀ᶠ H in Summit.Fibres.polars P, D.IsWide H := by
  have mem {u} (k : IsConvex u) := Summit.Fibres.polars_mem (P := P) (u := u) (Submodule.subset_span k)
  filter_upwards [D.eventually_deg, mem X.isConvex_first, mem (D.half.pull Divisors.majorant_mem), eventually_countable_forall.2 fun i => mem (one_smul ℝ (D.unit i) ▸ D.flat_unit i 1),
    eventually_countable_forall.2 fun x : ℕ × ℕ × ℚ × ℚ × ℕ => eventually_imp_distrib_left.2 fun h : IsConvex (c.Θ.polar D.χ 1 x.2.1 x.2.2.1 ((x.2.2.2.1 : ℝ) • majorant) x.2.2.2.2) =>
      mem (D.half.pull (Divisors.sup_mem (D.hosts.convex x.1) h))] with H a b e f k using ⟨a, b, e, f, fun m j κ r i => k (m, j, κ, r, i)⟩

structure PolarisationChoice where
  (j : ℕ) (κ r : ℚ)
  (h R Z : Deg H)
  rest : R.1 = D.rest
  wide : D.IsWide H
  big : X.IsBig H
  isLate : D.IsLargeIndex j
  ample : IsAmple (X.self.all.rich H) h
  base : Z.1 ∈ D.bases
  mem : (κ : ℝ) ∈ Ioo 0 1 ∧ (0 : ℝ) ≤ r
  slack : (r : ℝ) ∈ Ioc 0 (1 / 2)
  le : h.1 ∈ Icc 0 (D.π ((r : ℝ) • majorant) + ((r / 2 : ℝ) • R.1 + Z))
  late : D.total.ExcessTendstoZero (legs D.χ) atTop (c.Θ.polar D.χ 1 j κ ((r : ℝ) • majorant)) fun _ => c.Θ.Q D.χ j

namespace PolarisationChoice
variable {D H} (p : PolarisationChoice D H) (S : Scales)

abbrev Q : Deg H := ⟨_, (p.wide.deg p.j).1⟩
abbrev ϑ (i : ℕ) : Deg H := ⟨_, p.wide.unit i⟩

theorem cQ : Cvx p.Q := D.half.pull (D.hosts.convex _)
theorem cZ : Cvx p.Z := p.base.1.convex

theorem polar_eq (u i) : c.Θ.polar D.χ 1 p.j p.κ u i = (1 - p.κ : ℝ) • (c.Θ.Q D.χ p.j + u) + (p.κ : ℝ) • fun v => (D.χ v).G (c.Θ.γ 0 - c.Θ.γ i) := by
  rw [Thetas.polar, one_smul _ (c.Θ.γ i)]; congr 4; exact (Set.image_congr fun _ _ => one_smul ..).trans (Set.image_id _)

theorem convex_polar (i) : IsConvex (c.Θ.polar D.χ 1 p.j p.κ ((p.r : ℝ) • majorant) i) := p.polar_eq .. ▸
  Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 p.mem.1.2.le) (Divisors.add_mem (D.hosts.convex _) (Divisors.smul_mem p.mem.2 Divisors.majorant_mem)))
    (Divisors.unit_mem (Submodule.smul_mem _ _ (D.shtukas.units.unit _)))

theorem cR : Cvx p.R := (congrArg IsConvex p.rest).mpr (D.half.convex D.rest_mem)

theorem R0 : 0 ≤ p.R.1 := p.rest ▸ D.rest_nonneg

theorem order {k U A} (o : Order X k (U + D.footed.size)) (cU : IsConvex U) (z : 0 ≤ U) (cA : IsConvex A) {M : ℝ} (le : A ≤ M • (U + p.Z.1)) : Order X k A := by
  obtain ⟨a, one, l⟩ := ((eventually_ge_atTop 1).and (Data.eventually_le D.size_mem p.base.1)).exists
  exact order_of_le o cA (Divisors.add_mem cU D.footed.comes_size.convex) (one_le_mul_of_one_le_of_one_le (le_max_right M 1) one) (le.trans ((smul_le_smul' (le_max_left M 1)
    ((add_le_add (le_smul_of_one_le_left z one) l).trans (smul_add ..).ge) (by positivity) (add_nonneg z (Data.nonneg p.base))).trans (mul_smul ..).ge))

theorem vol_pos : ∃ v > 0, ∀ᶠ N : ℝ in atTop, v ≤ X.vol ↑(p.Q + (p.R + p.Z) + N • p.Z) / N ^ D.footed.ready.B.e := by
  let B := D.footed.ready.B
  obtain ⟨C, z, l⟩ := p.isLate.below D.slow.isConvex_first
  obtain ⟨E, m, one⟩ := l 1 one_pos
  obtain ⟨⟨x, x0, two⟩, ⟨u, comes, le⟩, v, v0, big⟩ := And.intro (Data.deep p.base E m) (And.intro (D.chart_le B.isPolytope_cube) B.big)
  obtain ⟨a, large, box⟩ := ((eventually_ge_atTop (C + x)).and (Data.eventually_le p.base (comes.add comes))).exists
  have a0 : 0 < a := by linarith only [large, z, x0]
  refine ⟨v / a ^ d, by positivity, (eventually_ge_atTop 1).mono fun N N1 => ?_⟩
  have cv := (p.cQ.add (p.cR.add p.cZ)).add (p.cZ.smul (zero_le_one.trans N1))
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (X.vol _), ← X.vol_smul cv a0.le]
  refine le_trans (by gcongr; exact Nat.le_ceil N) ((big ⌈N⌉₊).trans (Summit.Model.Effective.vol_le (X := X) (((one.add two).add (.of_convex
    ((p.cQ.smul (x := a - C) (by linarith only [large, x0])).add ((p.cR.add p.cZ).smul (x := a - x) (by linarith only [large, z]))))).mono fun q => ?_)
    (Divisors.add_mem D.slow.isConvex_first (B.isConvex_Z _)) (cv.smul a0.le)))
  have small : 2 * B.Z q ≤ a * p.Z.1 q := by 
    have : B.Z q ≤ u q := le_of_eq_of_le (by simp [Diagonal.Fibration.Z, Toric.seg, B]) (le q)
    exact (two_mul _).trans_le ((add_le_add this this).trans (box q))
  rw [← p.rest]; dsimp [LinearMap.funLeft]
  linarith! only [mul_le_mul_of_nonneg_left small (zero_le_one.trans N1),
    mul_le_mul_of_nonneg_right (show (⌈N⌉₊ : ℝ) ≤ 2 * N by linarith only [Nat.ceil_lt_add_one (zero_le_one.trans N1), N1]) (B.Z_nonneg q)]

abbrev net : Net D.half (c.Θ.Q D.χ) H where
  Z := p.Z
  mem := D.mem_cone p.base.1
  nonneg := Data.nonneg p.base
  polytope _ h _ := Data.mem_under p.base (D.comes_polytope h)
  h i := (1 - p.κ : ℝ) • (p.Q + p.h) + (p.κ : ℝ) • p.ϑ i.1 - ((p.r : ℝ) • p.R + p.Z)
  ω i := ⟨_, p.wide.sup i.2 p.j p.κ p.r i.1 (p.convex_polar _)⟩
  ray q := p.R + S.N q • p.Z
  ample q := ample_of p.ample (sub_pos.2 p.mem.1.2) (((p.cQ.smul (sub_nonneg.2 p.mem.1.2.le)).add (.of (a := (p.κ : ℝ) • p.ϑ q.1.1) (D.flat_unit ..))).add
    ((p.cR.smul (x := 1 - p.r) (by linarith only [p.slack.2])).add (p.cZ.smul (sub_nonneg.2 (one_le_two.trans (S.two q)))))).congr _
  big := p.big
  own _ := ⟨_, Divisors.sup_mem (D.hosts.convex _) (p.convex_polar _), rfl⟩
  le i := ⟨fun _ => le_max_of_le_left (c.Θ.Q_nonneg D.χ _ _), fun _ => le_max_left .., fun v => le_max_of_le_right <| by
    have x := mul_le_mul_of_nonneg_left (p.le.2 v) (sub_nonneg.2 p.mem.1.2.le); have y := mul_nonneg p.mem.1.1.le (Data.nonneg p.base v)
    rw [polar_eq]
    dsimp [Data.unit, LinearMap.funLeft] at x ⊢; linarith only [x, y, mul_nonneg (mul_nonneg p.mem.2 (add_nonneg zero_le_one p.mem.1.1.le)) (p.R0 v)]⟩
  below a one := by
    obtain ⟨_, k0, big⟩ := p.isLate.big
    have r := map_levels ▸ runs
    filter_upwards [(r.term.mono_right Nat.hyperfilter_le_atTop).eventually (eventually_below D.half D.toModel p.late p.convex_polar (D.hosts.convex _) D.shtukas.convex_legs
      (legs_nonneg D.χ) (D.mem_cone D.comes_legs) k0 big one), r.later fun _ => p.j] with i b l
    refine ⟨i.2, (Half.Below.of_le fun v => ?_).trans ((b.add (.of_le (le_refl (D.π (c.Θ.Q D.χ i.2 - c.Θ.Q D.χ p.j))))).trans (.of_le fun v => ?_))⟩
    all_goals have : c.Θ.Q D.χ p.j (D.pr v) ≤ c.Θ.Q D.χ i.2 (D.pr v) := c.Θ.Q_mono D.χ l _
    · exact (by grind : ∀ x y z : ℝ, z ≤ x → max x y ≤ max y z + (x - z)) _ _ _ this
    · exact (fun x z l => by nlinarith only [l, one] : ∀ x z : ℝ, z ≤ x → a * z + (x - z) ≤ a * x) _ _ this
  margin q := ⌊√(S.N q - 1)⌋₊
  top i := tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ (S.top i)))

abbrev plane : Plane (2 * frank n - 2) (p.net S) where
  rest := p.R + p.Z
  scale q := S.N q - 1
  eq _ := by module
  mem := ⟨add_mem (p.rest ▸ D.rest_mem : p.R.1 ∈ _) (D.mem_cone p.base.1), add_nonneg p.R0 (Data.nonneg p.base)⟩
  large q := by linarith only [S.two q]
  margin i θ z := ((Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ (-1) (S.top i))).const_mul_atTop z |>.eventually_ge_atTop 1).mono fun m l =>
    (Nat.floor_le (Real.sqrt_nonneg _)).trans ((le_mul_of_one_le_left (Real.sqrt_nonneg _) l).trans_eq
      ((mul_assoc ..).trans (congrArg _ (Real.mul_self_sqrt (by linarith only [S.two (i, m)])))))
  covers := let ⟨a, z, l⟩ := Data.exists_size p.base
    ⟨_, Divisors.majorant_mem, a, by positivity, D.majorant_le.trans (add_le_add le_rfl (l.trans (smul_le_smul_of_nonneg_left
      (le_add_of_le_of_nonneg (add_le_add p.rest.ge le_rfl) (Data.nonneg p.base)) (by positivity))))⟩
  other := D.other
  low := D.footed.ready.B.e
  pos := ⟨D.dim.2⟩
  dim := D.dim.1
  base := p.order (U := 0) (M := 1) (by simpa using D.orders.1) .zero le_rfl p.cZ (by simp)
  one _ h := let ⟨C, l⟩ := Divisors.exists_le h
    p.order (M := max C 1) D.orders.2.1 (D.half.pull Divisors.majorant_mem) (fun _ => (majorant_pos _).le) (Divisors.add_mem (D.half.pull h) p.cZ) fun v =>
      (add_le_add ((le_of_abs_le (l (D.pr v))).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (majorant_pos _).le))
        (le_mul_of_one_le_left (Data.nonneg p.base v) (le_max_right C 1))).trans (mul_add ..).ge
  two := p.order (M := 2) D.orders.2.2 (D.half.convex D.rest_mem) D.rest_nonneg ((p.cR.add p.cZ).add p.cZ)
    ((le_add_of_nonneg_right p.R0).trans_eq (by rw [← p.rest]; push_cast; module))
  deg _ h := let ⟨C, l⟩ := Divisors.exists_le h
    ⟨_, Divisors.smul_mem (abs_nonneg C) Divisors.majorant_mem, Submodule.smul_mem _ |C| p.wide.own,
      fun v => (le_of_abs_le (l v)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (majorant_pos v).le)⟩
  big := ⟨p.j, p.Q.2, D.hosts.convex _, p.vol_pos⟩

theorem grows (S : Scales) : ∃ U, IsConvex U ∧ X.vol U < X.vol (U + p.Q) := by
  obtain ⟨⟨u, lim⟩, v, z, big⟩ := And.intro (exists_volume (a := p.Q) D.dim.1 p.cZ (p.cR.add p.cZ) p.cQ (p.plane S).base ((p.plane S).one (D.hosts.convex _)) (p.plane S).two) p.vol_pos
  obtain ⟨N, lt, big, N0⟩ := (((lim 0 le_rfl 1 one_pos 1 one_pos 0).eventually_lt_const (u := v) (by simpa [NeZero.ne])).and (big.and (eventually_gt_atTop 0))).exists
  exact ⟨_, (p.cR.add p.cZ).add (p.cZ.smul N0.le), by convert (div_lt_div_iff_of_pos_right (by positivity)).1 (lt.trans_le big) using 2 <;> push_cast <;> module⟩

abbrev geometry {b : Numbers} (half : b.T ≤ 1 / 3) (two : 2 ≤ b.K) : (p.plane S).Geometry D.hosts (2 * b.K) b.T (3 * b.T) where
  deep E m := (Data.deep p.base E m).imp fun _ k => ⟨k.1, k.2.mono (sub_le_sub_right (smul_le_smul_of_nonneg_left (le_add_of_le_of_nonneg
    (p.rest ▸ le_smul_of_one_le_left (add_nonneg p.R0 (Data.nonneg p.base)) (by linarith only [two])) (Data.nonneg p.base)) k.1) _)⟩
  deg := p.wide.deg
  own := D.owns
  j₀ := p.j
  close := p.isLate.close
  grows := p.grows S
  w i := (i.2 + 1 : ℝ)⁻¹ • p.h
  ample i := ⟨ample_of p.ample (T := (i.2 + 1 : ℝ)⁻¹) (by positivity) (Cvx.zero.congr (sub_self _).symm) _, smul_nonneg (by positivity) p.le.1⟩
  small ε z := by
    obtain ⟨M, -, l⟩ := Data.exists_small (A := p.h.1) p.base p.ample.nef
    have pos := add_nonneg p.R0 (Data.nonneg p.base)
    refine ((map_levels ▸ runs).later fun _ => ⌈M / ε⌉₊).mono fun i (k : _ ≤ i.2) => (smul_le_smul_of_nonneg_left (l i.2) (by positivity)).trans ?_
    rw [smul_smul, ← p.rest]
    exact smul_le_smul' ((inv_mul_le_iff₀ (by positivity)).2 (by linarith only [(div_le_iff₀ z).1 (Nat.ceil_le.1 k), z]))
      (add_le_add le_rfl (le_smul_of_one_le_left pos (by linarith only [two]))) z.le (add_nonneg (D.hosts.Z.nonneg _) pos)
  p q := p.Q + p.h + (2 * b.K) • (p.R + S.N q • p.Z)
  le q := ((cvx p.ample).smul (sub_nonneg.2 (inv_le_one_of_one_le₀ (le_add_of_nonneg_left q.1.2.cast_nonneg)))).congr
  pos := by positivity
  near := ⟨⟨b.mem.1.le, b.mem.2⟩, by linarith only [b.mem.1], by linarith only [half]⟩

end PolarisationChoice

theorem Data.exists_degree_choice : ∀ᶠ κ : ℚ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ r : ℚ in 𝓝[>] 0, ∀ ⦃H⦄ ⦃h R Z : Deg H⦄, R.1 = D.rest → D.IsWide H → X.IsBig H → IsAmple (X.self.all.rich H) h → 0 ≤ h.1 → Z.1 ∈ D.bases →
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∃ p : PolarisationChoice D H, p.j = j ∧ p.κ = κ ∧ p.r = r ∧ p.h = x • h ∧ p.R = R ∧ p.Z = Z := by
  obtain ⟨C, C0, _, -, close⟩ := D.shtukas.polar_close c.Θ
  obtain ⟨M, M0, low⟩ := D.low (A := majorant) (IsConvex.isDivisor Divisors.majorant_mem)
  have small {y : ℝ} (z : 0 < y) : ∀ᶠ κ : ℚ in 𝓝[>] 0, (κ : ℝ) ∈ Ioo 0 y := (eventually_mem_nhdsWithin.mono fun _ => Rat.cast_pos.2).and
    (nhdsWithin_le_nhds ((Rat.continuous_coe_real.tendsto 0).eventually_lt_const (by simpa)))
  filter_upwards [small one_pos, small (inv_pos.2 C0)] with κ m l
  filter_upwards [close 1 one_pos, D.eventually_isLargeIndex] with j close late
  filter_upwards [small (div_pos (div_pos m.1 C0) M0), small one_half_pos] with r k half H h R Z rest wide big am pos base
  replace low := low.self_of_nhds 1 (by simp) (κ / C / M) (k.1.trans k.2).le
  rw [div_mul_cancel₀ _ M0.ne'] at low
  replace close := (close κ ⟨m.1, m.2.le⟩ (by grw [l.2, mul_inv_cancel₀ C0.ne']) ((r : ℝ) • majorant) (IsConvex.isDivisor (Divisors.smul_mem k.1.le Divisors.majorant_mem))
    (fun v => (mul_pos k.1 (majorant_pos v)).le) (low.mono fun v => le_trans (by simpa using mul_le_mul_of_nonneg_right k.2.le (majorant_pos v).le))).1
  obtain ⟨⟨B, le⟩, a, -, size⟩ := And.intro (Divisors.exists_le (u := h.1) am.nef) base.2
  have tiny (t : ℝ) {y : ℝ} (z : 0 < y) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x * t ≤ y := nhdsWithin_le_nhds (((continuous_mul_const t).tendsto 0).eventually_le_const (by simpa))
  filter_upwards [self_mem_nhdsWithin, tiny |B| (half_pos k.1), tiny (|B| * a) one_pos] with x (x0 : 0 < x) one two
  refine ⟨⟨j, κ, r, x • h, R, Z, rest, wide, big, late, ample_of am x0 (Cvx.zero.congr (sub_self _).symm) _, base, ⟨m, k.1.le⟩, Ioo_subset_Ioc_self half,
    ⟨smul_nonneg x0.le pos, fun v => ?_⟩, close⟩, by simp⟩
  have up : majorant v ≤ majorant (D.pr v) + (D.rest v + a * Z.1 v) := (D.majorant_le v).trans (add_le_add le_rfl (add_le_add le_rfl (size v)))
  have := majorant_pos v; have z := majorant_pos (D.pr v)
  change x * h.1 v ≤ r * majorant (D.pr v) + (r / 2 * R.1 v + Z.1 v)
  grw [le_of_abs_le (le v), le_abs_self B, up, rest]
  linarith only [mul_le_of_le_one_left (Data.nonneg base v) two, mul_le_mul_of_nonneg_right one (add_nonneg z.le (D.rest_nonneg v)), mul_pos k.1 z]

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
