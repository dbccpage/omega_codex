import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.GeometricData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Far.Halves Polytopes Covers
open Grand.Variety (emb late)
open Summit.Model (Effective)
open scoped Grand.Volume

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n}
  (D : Data X c) {H : (convex P).Convex} {Z u A : P → ℝ}

theorem shift_fn {g} (m : g ∈ D.labels) (s) : X.self.fn ((D.shift m).ring s) = Diagonal.Seeds.twice (D.label g) (D.slow.self.fn s) :=
  (sub_eq_zero.1 ((map_sub (UltraPower.mk late) ..).symm.trans ((UltraPower.mk_eq_zero late).2 (tendsto_const_nhds.congr'
    (Nat.hyperfilter_le_atTop ((D.shift_ring m).mono fun _ e => (sub_eq_zero.2 (e s)).symm)))))).trans (UltraPower.map_mk ..).symm

theorem size_mem : D.footed.size ∈ D.bases := ⟨D.footed.comes_size, 1, one_pos, (one_smul ..).ge⟩

theorem eventually_deg : ∀ᶠ H in Summit.Fibres.polars P, ∀ j, D.π (c.Θ.Q D.χ j) ∈ Deg H ∧ D.hosts.Z.W j ∈ Deg H :=
  have mem {u} (k : IsConvex u) := Summit.Fibres.polars_mem (P := P) (u := u) (Submodule.subset_span k)
  eventually_countable_forall.2 fun j => (mem (D.half.pull (D.hosts.convex j))).and (mem (D.hosts.Z.convex j))

theorem eventually_below : ∀ᶠ j in atTop, (∀ ⦃A⦄, IsConvex A → ∃ C > (0 : ℝ), D.half.Below A (C • D.π (c.Θ.Q D.χ j))) ∧
    ∀ ⦃U V⦄, D.total.AtMost (legs D.χ) U V → ∀ a > (0 : ℝ), D.half.Below (D.π U) (D.π V + a • D.π (c.Θ.Q D.χ j)) := (eventually_big D.shtukas c.Θ).mono fun _ ⟨_, z, big⟩ =>
  have mem := D.mem_cone (D.comes_legs.smul z)
  ⟨fun _ => D.half.exists_below D.toModel big mem le_rfl, fun _ _ l _ => D.half.below D.toModel big mem le_rfl l (legs_nonneg _) (D.mem_cone D.comes_legs)⟩

def unit (i : ℕ) : P → ℝ := D.π fun p => (D.χ p).G (c.Θ.γ 0 - c.Θ.γ i)

theorem flat_unit (i) (t : ℝ) : IsConvex (t • D.unit i) := D.toModel.isPull.convex (.of_unit (Submodule.smul_mem _ t (D.shtukas.units.unit (c.Θ.γ 0 - c.Θ.γ i))))

theorem sub_unit (j i) : D.π (c.Θ.Q D.χ j) - D.unit i = D.π (c.Θ.div D.χ j i) := by rw [c.Θ.div_eq D.χ j i]; ext; simp [unit]; ring

theorem eventually_unit (i) : ∀ᶠ j in atTop, D.unit i ≤ D.π (c.Θ.Q D.χ j) :=
  let ⟨k, m⟩ := mem_iUnion.1 (c.exhausts.ge ⟨(c.γ i).2, c.mem i⟩)
  (eventually_ge_atTop k).mono fun j l p => (map_sub ..).trans_le (Polytopes.le_hull (c.Θ.finite j) (c.terms i ▸ c.Θ.mono l m) _ (D.pr p))

theorem unit_mem (i) (a : ℚ) : D.hosts.fn (c.M.x (a • c.γ i)) ∈ X.self.secs ((a : ℝ) • D.unit i) := by
  obtain ⟨m, φ, eq, val⟩ := D.scalar D.labels.one_mem (c.mem i)
  have := scalar_mem (X := X) (a • φ)
  rw [eq, D.label_one] at this
  exact Summit.Model.Over.IsCleared.sections_le_of_le (fun p => by simp [map_rat_smul, val, unit, c.terms i, Rat.smul_def]) this

variable {D} (m : Z ∈ D.bases)
include m

theorem nonneg : 0 ≤ Z := let ⟨_, p, l⟩ := m.2; nonneg_of_smul_nonneg_of_pos_left (D.footed.size_nonneg.trans l) p

theorem eventually_le (h : D.footed.Comes u) : ∀ᶠ t : ℝ in atTop, u ≤ t • Z :=
  let ⟨⟨M, l⟩, a, _, k⟩ := And.intro h.exists_le m.2
  (eventually_ge_atTop (|M| * a)).mono fun _ i => l.trans ((smul_le_smul' (le_abs_self M) k (abs_nonneg M) D.footed.size_nonneg).trans
    ((mul_smul ..).ge.trans (smul_le_smul_of_nonneg_right i (nonneg m))))

theorem mem_under (h : D.footed.Comes u) : u ∈ under D.half Z :=
  ⟨D.mem_cone h, (tendsto_natCast_atTop_atTop.eventually (eventually_le m h)).exists.imp fun _ l => l.trans_eq (Nat.cast_smul_eq_nsmul ..)⟩

theorem negligible (X : Summit.Model P d) (h : D.footed.Comes u) : X.Negligible Z u :=
  let ⟨_, l⟩ := (eventually_le m h).exists; .of_le (nonneg m) (.of_nonneg (sub_nonneg.2 l))

theorem tendsto_deep {I : Type} {l : Filter I} {N : I → ℝ} (top : Tendsto N l atTop) {E : I → D.footed.map.base.cone} (e : ∀ i, E i = N i • Z) : Tendsto E l D.footed.map.base.deep :=
  tendsto_atTop.2 fun u => (top.eventually (eventually_le m (Diagonal.True.Footed.mem_cone.1 u.2).1)).mono fun i k => k.trans (e i).ge

theorem exists_size : ∃ a ≥ (1 : ℝ), D.rest + D.footed.size ≤ a • (D.rest + Z) := ((eventually_ge_atTop 1).and (eventually_le m D.footed.comes_size)).exists.imp fun _ h =>
  ⟨h.1, (add_le_add (le_smul_of_one_le_left D.rest_nonneg h.1) h.2).trans (smul_add ..).ge⟩

theorem exists_small (cv : IsConvex A) : ∃ M > (0 : ℝ), ∀ j, A ≤ M • (D.hosts.Z.W j + (D.rest + Z)) := by
  obtain ⟨⟨M, l⟩, a, one, k⟩ := And.intro (Divisors.exists_le cv) (exists_size m)
  refine ⟨max M 1 * a, by positivity, fun j p => (le_of_abs_le (l p)).trans ((mul_le_mul (le_max_left M 1) ?_ (majorant_pos p).le (by positivity)).trans (mul_assoc ..).ge)⟩
  exact (D.majorant_le p).trans ((add_le_add ((D.wide j p).trans (le_mul_of_one_le_left (D.hosts.Z.nonneg j p) one)) (k p)).trans (mul_add ..).ge)

theorem deep (E) (h : E ∈ D.half.cone) : ∃ x ≥ (0 : ℝ), X.Effective (x • (D.rest + Z) - E) :=
  let ⟨⟨_, z, k⟩, _, p, l⟩ := And.intro (D.effective E h) (exists_size m)
  ⟨_, mul_nonneg z (zero_le_one.trans p), k.mono (sub_le_sub_right ((smul_le_smul_of_nonneg_left l z).trans (mul_smul ..).ge) _)⟩

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data
