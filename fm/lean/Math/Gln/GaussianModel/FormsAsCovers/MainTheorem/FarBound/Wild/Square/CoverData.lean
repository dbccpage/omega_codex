import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RowPlane
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.CoefficientField

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Covers.Plane

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open GaussianFoundations.Galois
open scoped Grand.Volume
open scoped ENNReal
open Robustness.Whole (Net levels pairs)

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n} {P₀ P : Type} [Divisors P₀] [Divisors P] {d₀ d : ℕ}
  [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Far.Halves.Half X₀ X π} {Q : ℕ → P₀ → ℝ} {H : (convex P).Convex}
  {R : Net half Q H} (𝔭 : Plane (2 * frank n - 2) R) (B : half.AveragingModelData 𝔠.M.X Q true)

local notation "𝐐" => Robustness.Whole.Level

variable (half) in
abbrev others : Set X.F := .range (emb half.B.L (Far.Halves.moved X₀ X half.change).F)

structure Geometry (k x y : ℝ) where
  deep : ∀ E ∈ half.cone, ∃ x ≥ (0 : ℝ), X.Effective (x • (k • 𝔭.rest + R.Z).1 - E)
  deg (j : ℕ) : π (Q j) ∈ Deg H ∧ B.Z.W j ∈ Deg H
  own (j : ℕ) : ∃ D, IsConvex D ∧ B.Z.W j = π D
  j₀ : ℕ
  close (m : ℕ) : half.Below (π (Q m)) ((2 : ℝ) • π (Q j₀))
  grows : ∃ U, IsConvex U ∧ X.vol U < X.vol (U + π (Q j₀))
  w : ℕ × ℕ → Deg H
  ample (i : ℕ × ℕ) : IsAmple (X.self.all.rich H) (w i) ∧ 0 ≤ (w i).1
  small : ∀ ε > (0 : ℝ), ∀ᶠ i in pairs, (w i).1 ≤ ε • (B.Z.W i.2 + (k • 𝔭.rest).1)
  p : 𝐐 → Deg H
  le (q : 𝐐) : Cvx (p q - (⟨_, (deg j₀).1⟩ + k • R.ray q + w q.1))
  pos : 0 < k
  near : x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1

include 𝔭 in
omit [NeZero d] [NeZero (2 * frank n - 2)] in
theorem ray_mem (q) : (R.ray q).1 ∈ half.cone ∧ 𝔭.rest.1 + R.Z ≤ R.ray q := 𝔭.eq q ▸
  ⟨add_mem 𝔭.mem.1 (half.cone.smul_mem (zero_le_one.trans (𝔭.large q)) R.mem), add_le_add le_rfl (le_smul_of_one_le_left R.nonneg (𝔭.large q))⟩

omit [NeZero d] in
theorem mem_limits {i D φ} (c : IsConvex D) : φ ∈ Far.Halves.within X (B.nearlyExactPairing i).base D → φ ∈ limits (others half) D := .imp fun _ => .imp_left fun h =>
  tendsto_inf.2 ⟨tendsto_comap_iff.2 ((Far.Halves.tendsto_singleton c).1 h.1), tendsto_principal.2 (h.2.mono fun _ m => (B.weaves i).base.le m)⟩

include 𝔭 in
omit [NeZero d] [NeZero (2 * frank n - 2)] in
theorem eventually_le (i) {θ : ℝ} (p : 0 < θ) : ∀ᶠ m in late, R.margin (i, m) • R.Z.1 ≤ θ • (R.ray (i, m)).1 := (𝔭.margin i θ p).mono fun m l x => by
  rw [𝔭.eq, ← Nat.cast_smul_eq_nsmul ℝ]
  dsimp; linarith [mul_le_mul_of_nonneg_right l (R.nonneg x), mul_nonneg p.le (𝔭.mem.2 x)]

include 𝔭 in
omit [NeZero d] in
theorem between_subset (i) {θ : ℝ} (p : 0 < θ) :
    ∀ᶠ m in late, ∀ ⦃E φ⦄, φ ∈ R.between B E (i, m) → ∃ U, IsConvex U ∧ U ≤ θ • (R.ray (i, m)).1 + E ∧ φ ∈ limits (others half) U := (𝔭.eventually_le i p).mono fun m l _ _ k =>
  have c := half.convex (add_mem (nsmul_mem R.mem (R.margin (i, m))) k.2)
  ⟨_, c, add_le_add l le_rfl, mem_limits B c k.1⟩

namespace Geometry

variable {𝔭 B} {k x y : ℝ} (G : Geometry 𝔭 B k x y) (q : 𝐐)

omit [NeZero d] in
theorem cQ : Cvx (⟨_, (G.deg G.j₀).1⟩ : Deg H) := half.pull (B.convex _)

include G in
omit [NeZero d] in
theorem cZ : Cvx (k • R.ray q) := Divisors.smul_mem G.pos.le (half.convex (𝔭.ray_mem q).1)

abbrev degrees : Degrees X H where
  p := G.p q
  u := ⟨_, (G.deg G.j₀).1⟩ + k • R.ray q + G.w q.1
  h := -(x • ⟨_, (G.deg G.j₀).1⟩ + (y • k • R.ray q + G.w q.1))
  big := R.big
  ample := ample_of (G.ample q.1).1 one_pos (G.cQ.add (G.cZ q)).congr _
  le := G.le q
  near := ⟨(((G.le q).add (G.cQ.smul (sub_nonneg.2 G.near.1.2))).add ((G.cZ q).smul (sub_nonneg.2 G.near.2.2))).congr,
    ((((G.le q).add (G.cQ.smul (add_nonneg zero_le_one G.near.1.1))).add ((G.cZ q).smul (add_nonneg zero_le_one G.near.2.1))).add ((cvx (G.ample q.1).1).smul two_pos.le)).congr⟩

abbrev ray : Ray (G.degrees q) := ⟨_, _, _, G.cQ, G.cZ q, (G.ample q.1).1,
  ⟨B.holds.nonneg _, smul_nonneg G.pos.le ((add_nonneg 𝔭.mem.2 R.nonneg).trans (𝔭.ray_mem q).2), (G.ample _).2⟩, rfl, G.grows⟩

set_option maxHeartbeats 800000 in
theorem volumes {b : ℝ × ℝ} {y K : ℝ} (b0 : 0 < b.1 ∧ 0 < b.2) (le : b.1 ≤ K ∧ b.2 ≤ K) (one : 1 ≤ K) (y0 : 0 < y) {D : 𝐐 → Deg H}
    (eq : ∀ q, D q = k • 𝔭.row b q + y • G.w q.1) :
    ∃ μ ≤ (2 * K) ^ d, HasVolumes (2 * frank n - 2) B.Z (π ∘ Q) Robustness.Whole.pairLevelIndexing.fst levels (D · |>.1) (X.vol <| G.degrees · |>.u) μ := by
  have k0 := G.pos
  have cR : Cvx 𝔭.rest := half.convex 𝔭.mem.1
  have cZ : Cvx R.Z := half.convex R.mem
  have below {a b : Deg H} (h : half.Below a b) : Polarises.GenericFibreLe X (k • 𝔭.rest + R.Z) a b := fun t p =>
    let ⟨E, m, h⟩ := h t p; (G.deep E m).imp fun _ => .imp_right fun k => (h.add k).mono (le_of_eq (by push_cast; module))
  obtain ⟨j, mem, cv, v, z, big⟩ := 𝔭.big
  obtain ⟨u, lim⟩ := Far.Halves.exists_volume (a := ⟨_, mem⟩) 𝔭.dim cZ cR (half.pull cv) 𝔭.base (𝔭.one cv) 𝔭.two
  have u0 : 0 < u := z.trans_le (ge_of_tendsto (by simpa only [one_pow, one_mul, one_smul, add_zero] using! lim 1 zero_le_one 1 one_pos 1 one_pos 0) big)
  obtain ⟨μ, small, vol⟩ := Far.Halves.hasVolumes (Q := π ∘ Q) (N := (k * 𝔭.scale ·)) G.deg (fun j => half.pull (B.convex j)) B.holds.mono 𝔭.dim cZ (cR.smul k0.le)
    (smul_nonneg k0.le 𝔭.mem.2) 𝔭.base (fun j t a ε b => let ⟨_, c, e⟩ := G.own j
      by simpa [e] using 𝔭.one (Divisors.add_mem (Divisors.smul_mem a (B.convex j)) (Divisors.smul_mem b c)))
    (order_of_le 𝔭.two ((cR.smul k0.le).add cZ) (cR.add cZ) (le_add_of_nonneg_right k0.le) fun p => by dsimp; linarith [mul_nonneg k0.le (R.nonneg p), show 0 ≤ 𝔭.rest.1 p from 𝔭.mem.2 p])
    ⟨j, k ^ 𝔭.other * u / 2, by positivity, Tendsto.eventually_const_le (half_lt_self (by positivity))
      (by simpa only [one_pow, one_mul, one_smul, add_zero] using! lim 1 zero_le_one k k0 1 one_pos 0)⟩ (below <| G.close ·)
    (B.narrow.imp fun _ => .imp_right fun h m => (h m).imp fun _ => below) Robustness.Whole.runs (fun _ h => Robustness.Whole.eventually_levels.2 (Robustness.Whole.map_levels ▸ h))
    (fun i => (𝔭.top i).const_mul_atTop k0) (fun i => (G.ample i).imp_left cvx) (Robustness.Whole.map_levels ▸ G.small) b0 y0
  refine ⟨μ, small.trans ?_, by convert vol using 3 with q; rw [eq]; module; simp only [𝔭.eq, Function.comp]; push_cast; module⟩
  have := b0.1; have := b0.2
  grw [Far.Halves.weight, le.1, le.2, ← pow_add, mul_pow, pow_le_pow_right₀ one (show 𝔭.low + 𝔭.other ≤ d by have := 𝔭.dim; omega)]

variable (F : 𝐐 → Type) [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] (U : Set (X.self.all.Alg H)) (Z : 𝐐 → Set (RamanujanBound.Axes.Form (X.self.all.deg H))) {N : ℕ}

def coefficients (𝓑 : R.Rows N) (level) : letI := B.consts; Coefficients (R.scene B F U Z G.own 𝓑) (others half) (fun q => ↑(k • R.ray q)) level := by
  letI := B.consts
  have k0 := G.pos
  refine ⟨fun _ => .id _, fun _ _ => rfl, fun _ => (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun c => ⟨_, tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_,
    tendsto_principal.2 (.of_forall fun q => half.B.ground_le ⟨c q, rfl⟩)⟩, (emb_mk c).symm⟩, fun i D m _ => mem_limits B (half.convex m.1),
    fun q D ⟨_, x, l⟩ => ⟨x / k, by positivity, ?_⟩, fun i D ⟨_, x, l⟩ θ p => ((𝔭.eventually_le i (mul_pos p k0)).and ((R.top i).eventually_ge_atTop x)).mono fun _ h =>
      l.trans ((nsmul_le_nsmul_left R.nonneg h.2).trans (h.1.trans (mul_smul ..).le)), fun _ _ _ _ => False.elim⟩
  · exact (nearby_sec (Y := X.self) (.of_forall fun q => X.self.const_mem_sec fun _ => UltraPower.diag late (c q))).congr fun q =>
      (fn_const ..).trans (X.self.full.change.const (c q)).symm
  rw [Submodule.coe_smul, smul_smul, div_mul_cancel₀ _ k0.ne', Nat.cast_smul_eq_nsmul]
  exact l.trans (nsmul_le_nsmul_right ((le_add_of_nonneg_left 𝔭.mem.2).trans (𝔭.ray_mem q).2) x)

include G in
omit [NeZero d] in
theorem bases {A} (c : IsConvex A) : ∃ W, ∃ x ≥ (0 : ℝ), (B.nearlyExactPairing q.1.1).pairing.HasBases (UltraPower X.k tripleUltrafilter) (Far.Halves.within X (B.nearlyExactPairing q.1.1).base W) A 1 ∧
    ∀ φ ∈ Far.Halves.within X (B.nearlyExactPairing q.1.1).base W, φ ∈ limits (others half) (x • (k • R.ray q).1) := by
  obtain ⟨⟨D, cv, x, z, le⟩, k0⟩ := And.intro 𝔭.covers G.pos
  have mem := half.cone.smul_mem z (add_mem 𝔭.mem.1 R.mem)
  obtain ⟨W, ⟨m, t, z, l⟩, h⟩ := (Far.Halves.Half.hasSlopes_of (𝓔 := {E ∈ half.cone | ∃ t ≥ (0 : ℝ), E ≤ t • (𝔭.rest.1 + R.Z)}) B.weaves cv mem le fun b b0 c c0 =>
    let ⟨m, j, l⟩ := R.box_mem b b0
    ⟨add_mem m (half.cone.smul_mem c0 mem), j + c * x, by positivity, by
      rw [add_smul, mul_smul, Nat.cast_smul_eq_nsmul]; exact add_le_add (l.trans (nsmul_le_nsmul_right (le_add_of_nonneg_left 𝔭.mem.2) j)) le_rfl⟩).bases q.1.1 c trivial one_pos
  refine ⟨W, t / k, by positivity, h, fun φ i => limits_mono _ ?_ (mem_limits B (half.convex m) i)⟩
  rw [Submodule.coe_smul, smul_smul, div_mul_cancel₀ _ k0.ne']
  exact l.trans (smul_le_smul_of_nonneg_left (𝔭.ray_mem q).2 z)

include G in
omit [NeZero d] in
theorem step (s : ℝ) (a b : ℝ × ℝ) : (min b.1 b.2 / k + s - (min a.1 a.2 / k + s)) • k • R.ray q + 𝔭.row (b.1 - min b.1 b.2, b.2 - min b.1 b.2) q -
    𝔭.row (a.1 - min a.1 a.2, a.2 - min a.1 a.2) q = 𝔭.row b q - 𝔭.row a q := by
  have := G.pos
  simp only [𝔭.eq]; match_scalars <;> field_simp <;> ring

variable (N0 : 0 < N) {𝓑 : Finset (ℝ × ℝ)} (allows : 𝔭.Allows 𝓑) (mem : ∀ t ∈ Finset.Icc 1 N, ((t : ℝ), (t : ℝ)) ∈ 𝓑)

set_option maxHeartbeats 1600000 in
abbrev setting {c : Numbers} {T : ℚ} {l 𝓣 ε s} {J : Site ↪ Site} {Y Y' : 𝐐 → X.Over} {𝒵 : 𝐐 → _} {M : ∀ q, Bool → (Y q).Mod H}
    {Rel : ∀ q a, Submodule (Y q).Cᵐᵒᵖ ((total (M q)).obj a)} (S : ∀ q, Presented (G.degrees q) c (c.step d) (𝒵 q) (Rel q) (Y' q)) (eqT : T = c.T) (small : c.T ≤ 1 / 2)
    (one : 1 ≤ c.K) {z : Fin l → 𝐐 → Deg H} (kills : ∀ i q, (G.ray q).Kills c.T (𝒵 q) (z i q))
    (range : ∀ b ∈ 𝓑, 3 * c.T ≤ min b.1 b.2 / k + s ∧ max b.1 b.2 / k + s ≤ c.K ∧ max b.1 b.2 - min b.1 b.2 ≤ k / 2)
    (rows : ∀ t ∈ (𝓣 : Finset ℚ), (2 * c.T ≤ t ∧ t ≤ c.K) ∧ ∀ b ∈ 𝓑, b.1 = b.2) (off : (Robustness.Bridge.placed Middle.taken)ᶜ ⊆ .range J)
    (alike : ∀ q, Alike (G.p q) (G.ray q).Q (G.ray q).Z (fun e => nearIn (others half) (e • (G.ray q).Z.1)) (J.trans third) ((fun t : ℚ => t - x) '' 𝓣)
      (.Icc (2 * c.T - y) (c.K - y)) ε (M q) (Rel q)) (stretch : ℚ := 1) : letI := B.consts; Setting (R.scene B F U Z G.own (𝔭.rows N0 allows mem)) H c T l 𝓣 ε :=
  letI := B.consts
  haveI k0 := G.pos
  haveI low (b : 𝓑) {t} (l : min b.1.1 b.1.2 ≤ t) : 0 < t / k + s := lt_of_lt_of_le (by linarith [c.mem.1]) ((range _ b.2).1.trans (by gcongr))
  haveI high (b : 𝓑) {t} (l : t ≤ max b.1.1 b.1.2) : t / k + s ≤ c.K := le_trans (by gcongr) (range _ b.2).2.1
  { Y, Y', 𝒵, M, S, eqT, one, z, kills, off, x, y, alike, stretch
    g := G.degrees
    r := G.ray
    R := Rel
    half := small
    level (b : 𝓑) := min b.1.1 b.1.2 / k + s
    mem b := ⟨(range _ b.2).1, high b min_le_max⟩
    rows t m := (rows t m).1
    𝓐 := others half
    copy _ := Set.forall_mem_range.2 fun a => ⟨_, Transport.hom_move (emb half.B.L (Far.Halves.moved X₀ X half.change).F) _ a⟩
    sites := J
    coeff := G.coefficients F U Z _ _
    polarisation_eq_neg_row _ := rfl
    hosts := hosts_freeLatticeLimit B
    deg := G.deg
    j₀ := G.j₀
    eqQ _ := rfl
    dom i := by
      obtain ⟨⟨t, z, am : Cvx (G.w i - t • Tests.Space.polar H)⟩, m, l⟩ := And.intro (G.ample i).1 (Tests.Space.eventually_convex (-⟨_, (G.deg i.2).1⟩ : Deg H)).exists
      have p : 0 ≤ m / t := by positivity
      exact ⟨_, p, fun n => show Cvx ((m / t) • (G.degrees (i, n)).u - ⟨_, (G.deg i.2).1⟩) from
        ((((G.cQ.add (G.cZ (i, n))).add am).smul p).add (.of l)).congr (by match_scalars <;> field_simp <;> ring)⟩
    volumes b m _ y := G.volumes (b := (b, b)) ⟨m.1, m.1⟩ ⟨m.2, m.2⟩ one y.1 fun q => by simp only [𝔭.eq]; module
    extra (b : 𝓑) := 𝔭.row (b.1.1 - min b.1.1 b.1.2, b.1.2 - min b.1.1 b.1.2)
    aside (b : 𝓑) := (em (b.1.1 = b.1.2)).imp (fun e => funext (by simp [row, e])) fun ne => ⟨fun m => by
      obtain ⟨t, -, rfl⟩ := (@Finset.mem_image _ _ (_) ..).1 m; exact ne rfl, fun q =>
      ⟨Cvx.congr (a := _ - _) (half.convex (𝔭.gap_mem (a := (_, _)) (b := b.1) ⟨min_le_left _ b.1.2, min_le_right b.1.1 _⟩ q)),
        Cvx.congr (a := _ - _) (half.convex (𝔭.gap_mem (a := (b.1.1 - min b.1.1 b.1.2, b.1.2 - min b.1.1 b.1.2)) (b := ((1 - c.T) * k, (1 - c.T) * k))
          (by constructor <;> dsimp only <;> nlinarith [(range _ b.2).2.2, le_max_left b.1.1 b.1.2, le_max_right b.1.1 b.1.2]) q)) (by simp only [𝔭.eq]; module)⟩⟩
    shifts (b : 𝓑) := .inr (G.volumes (b := (b.1.1 / k + s, b.1.2 / k + s)) ⟨low b (min_le_left ..), low b (min_le_right ..)⟩
      ⟨high b (le_max_left ..), high b (le_max_right ..)⟩ one one_pos fun q => by simp only [𝔭.eq]; match_scalars <;> field_simp <;> ring)
    plain := .inr fun _ _ _ => rfl
    rows_interchanged _ (a b : 𝓑) i θ p := by
      filter_upwards [𝔭.between_subset B i (mul_pos p k0), eventually_imp_distrib_left.2 fun no => 𝔭.empty allows (a := a) (b := b) no (Divisors.unit_mem (zero_mem _)) i]
        with m sub empty φ mem
      refine ⟨fun ⟨t, m⟩ => ⟨?_, by simp only [(rows t m).2 _ a.2, (rows t m).2 _ b.2, min_self, sub_self]⟩,
        (sub mem).imp fun _ => .imp_right (.imp_left (le_of_le_of_eq · (by simp only [𝔭.eq]; push_cast; match_scalars <;> field_simp <;> ring)))⟩
      obtain ⟨_, _⟩ : a.1 ≤ b.1 := by_contra fun no => let ⟨z, m, u, _⟩ := Free.exists_scalar X.self (half.convex mem.2)
        (u.map X.self.fn).ne_zero ((empty no).le ⟨z, by simpa only [map_zero, zero_add] using! m, rfl⟩)
      gcongr
    bases _ q _ := G.bases q }

end Geometry

end FormsAsCovers.Summit.Robustness.Covers.Plane
