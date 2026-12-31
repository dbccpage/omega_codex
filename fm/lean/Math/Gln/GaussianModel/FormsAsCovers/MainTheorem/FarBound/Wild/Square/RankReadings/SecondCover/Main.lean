import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SecondCover.InteriorRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SecondCover.InteriorComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SecondCover.RayTranslate

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Polytopes
open Covers (Cvx In cvx Turning Numbers freeCoverPerm RayWindowData)
open Summit.Transport (Dom IsAmple cost)
open FormsAsCovers.Cover.Model (Special)
open Diagonal (IsLarge flatGroundFieldEmbedding)
open Robustness.Whole.Data (large_smul exists_fixed)
open scoped Pointwise NNReal Grand.Volume

variable {P I : Type} [Divisors P] {d n N k K : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex} [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn]

theorem exists_ratio (p : PolarisationChoice D H) : ∃ κ, ∀ {N far k b T 𝓣 ε} {E : Middle.Scene c.toSetup X N far} {A : Covers.Setting E H b T k 𝓣 ε} {M}, IsRun p A M →
    ∀ᶠ q in E.T.𝒰, X.vol (A.g q).p ≤ κ * X.vol (A.g q).u := by
  obtain ⟨C, z, l⟩ := p.isLate.below (A := p.h.1) p.ample.nef
  obtain ⟨U, m, one⟩ := l 1 one_pos
  obtain ⟨x, x0, two⟩ := Data.deep p.base U m
  refine ⟨(1 + C + x) ^ d, fun {_ _ _ b _ _ _ _ A S} h => (h.large 1).mono fun q (l : 1 ≤ S q) => ?_⟩
  rw [← X.vol_smul (A.g q).cu (by positivity)]
  refine Summit.Model.Effective.vol_le (((one.add two).add (.of_convex (((((p.cQ.add (p.cR.smul (x := 2 * b.K - 1) (by linarith only [A.one]))).add
    (p.cZ.smul (x := 2 * b.K * S q - 1) (by nlinarith only [A.one, l]))).smul x0).add ((A.r q).cZ.smul z.le)).add
    ((cvx (A.r q).ample).smul (x := 1 + C + x) (by positivity))))).mono (le_of_eq ?_)) (A.g q).cp ((A.g q).cu.smul (by positivity))
  rw [h.polar, (A.r q).eq, h.Q, h.Z, ← p.rest]; push_cast; module

section
variable {far : Bool} {T : ℚ} {𝓣 : Finset ℚ} {ε l κ : ℝ} {b : Numbers} {E : Middle.Scene c.toSetup X N far} {A : Covers.Setting E H b T k 𝓣 ε} {p : PolarisationChoice D H} {M : E.I × ℕ → ℝ}
  (run : IsRun p A M) (two : ∀ q, 2 ≤ M q) (large : IsLarge p.h.1) (ml : l ∈ Ioc 0 (1 / 2)) (vol : ∀ᶠ q in E.T.𝒰, X.vol (A.g q).p ≤ κ * X.vol (A.g q).u)

theorem window_q (q) : (run.window q).q = p.Q + (2 * b.K) • (p.R + M q • p.Z) := congrArg₂ (· + ·) (run.Q q) (run.Z q)

theorem window_e (q) : (run.window q).e = p.Q - p.ϑ (E.clock.term q.1) := congrArg (· - _) (run.Q q)

variable (p) in
omit [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] in
theorem convex_smul_theta (i) (t : ℝ) : Cvx (t • p.ϑ i) := D.flat_unit ..

abbrev aimOfRun : RayWindowData κ A where
  window := run.window
  R := l • p.R
  rest := ⟨p.cR.smul ml.1.le, smul_nonneg ml.1.le p.R0⟩
  room q := (((p.cR.smul (x := 2 * b.K - l) (by linarith only [A.one, ml.2])).add ((p.cZ.smul (zero_le_two.trans (two q))).smul (x := 2 * b.K) (by linarith only [A.one]))).add
    (convex_smul_theta p (E.clock.term q.1) 1)).congr (by rw [window_q, window_e]; module)
  p q := p.Q + p.h + p.R + M q • p.Z
  ample q := Covers.ample_of p.ample one_pos ((p.cQ.add p.cR).add (p.cZ.smul (zero_le_two.trans (two q)))).congr _
  large q := (large_ray p large (zero_le_two.trans (two q))).2
  edge q := ((((cvx p.ample).add (p.cR.smul (x := 1 - l) (by linarith only [ml.2]))).add (p.cZ.smul (zero_le_two.trans (two q)))).add
    (convex_smul_theta p (E.clock.term q.1) 1)).congr (by rw [window_e]; module)
  le q := ((p.cR.add (p.cZ.smul (zero_le_two.trans (two q)))).smul (x := 2 * b.K - 1) (by linarith only [A.one])).congr (by rw [run.polar]; module)
  above := ⟨2 * b.K, by linarith only [A.one], fun q => (le_add_of_nonneg_right (add_nonneg (smul_nonneg (a := 2 * b.K - 1) (by linarith only [A.one]) (A.r q).nonneg.1)
    (smul_nonneg (a := 2 * b.K) (by linarith only [A.one]) p.le.1))).trans_eq (by rw [window_q, run.Q]; push_cast; module)⟩
  vol := vol

theorem widens (j ξ) : D.Widens E.T.𝒰 (A.cover run.window j) ((aimOfRun run two large ml vol).covers j ξ) p.Z (E.clock.term ·.1) p.j l :=
  ⟨⟨_, _, run.isPolar j⟩, p.base, fun q => congrArg ((run.window q).e.1 + l • ·) p.rest, (aimOfRun run two large ml vol).above⟩

variable {run two large ml vol}

set_option maxHeartbeats 800000 in
theorem isReady {γ j} {x a δ ε₀ : ℝ} (i : Fin k) (m : γ ∈ D.labels) (e : Turning X D.slow H (D.turn γ)) {ray υ : E.I × ℕ → Deg H} (val : ∀ q, ray q = fibre p + (M q - 1) • p.Z)
    (unit : ∀ q (t : ℝ), Cvx (t • υ q)) (flat : ∀ q, Dom (X.self.all.rich H) 0 (e.deg (ray q) - e.deg (ray q + υ q))) (x0 : 0 < x) (narrow : 40 * (K * x) ≤ a)
    (small : K * δ ≤ (1 : ℝ) ∧ δ ≤ 32⁻¹) (long : K + 1 ≤ b.K) (le : ε₀ ≤ δ / 16) (little : ∀ᶠ q in E.T.𝒰, In (ε₀ * M q) p.Z (A.z i q)) :
    letI V := aimOfRun run two large ml vol; letI u q := e.deg (ray q + υ q); letI o q := e.deg ((1 - p.κ : ℝ) • p.Q + υ q)
    (∀ ξ, Inner.IsInner K δ a E.T.𝒰 (V.covers j ξ) ∧ Inner.IsCover E.T.𝒰 (A.covers V.window j ξ) K (δ / 3)) → InteriorAlongRays.Close E.T.𝒰 (V.covers j A.still) x V.p u →
    Inner.Slight E.T.𝒰 (V.covers j A.still) (fun q => |(o q).1 - (A.r q).Q.1| - x • (V.W q).e.1) → V.IsReady j K δ a x (e.deg <| ray ·) u o (M · • p.Z) (A.z i) := by
  intro inner close polytope
  have eq (q) : e.deg (ray q) = e.deg (fibre p) + (M q - 1) • p.Z := val q ▸ deg_ray p e _ _
  have am : IsAmple (X.self.all.rich H) (e.deg (fibre p)) := Values.ample_turn (e := e.shift) e.same (ample_fibre p)
  have pos (q) := sub_nonneg.2 (one_le_two.trans (two q))
  have pull {a : Deg H} (h : Cvx a) : Cvx (e.deg a) := e.shift.isPull.convex h
  have own := p.cQ.smul (sub_nonneg.2 p.mem.1.2.le)
  have rest (q) {t : ℝ} (le : t ≤ 1 / 2) := (((cvx p.ample).smul (sub_nonneg.2 p.mem.1.2.le)).add (p.cR.smul (x := 1 - p.r - t) (by linarith only [le, p.slack.2]))).add (p.cZ.smul (pos q))
  have dom (q) : In 1 (ray q) ((1 - p.κ : ℝ) • p.Q + υ q) :=
    ⟨(((rest q one_half_pos.le).add (own.add own)).add (unit q 1)).congr (b := _ + _) (by rw [val]; module), ((rest q one_half_pos.le).add (unit q (-1))).congr (b := _ - _) (by rw [val]; module)⟩
  exact
  { flat, close, polytope, narrow, small, long
    pos := x0
    ample q := eq q ▸ am.add (p.cZ.smul (pos q))
    unit q := by
      rw [show (A.r q).Q - (run.window q).e = p.ϑ (E.clock.term q.1) from sub_sub_cancel ..]
      exact ⟨(convex_smul_theta p (E.clock.term q.1) 1).nef, (convex_smul_theta p (E.clock.term q.1) (-1)).nef⟩
    side q := by simpa only [map_sub, map_smul, deg_rest] using pull (a := ray q - l • p.R) (((rest q ml.2).add own).congr (by rw [val]; module))
    cover := (inner _).2
    own q := ⟨pull (dom q).1, pull (dom q).2⟩
    base q := ⟨⟨p.cZ.smul (zero_le_two.trans (two q)), smul_nonneg (zero_le_two.trans (two q)) (nonneg p.base)⟩,
      (((cvx am).smul two_pos.le).add (p.cZ.smul (sub_nonneg.2 (two q)))).congr (by rw [eq]; module), ((p.cQ.add (cvx p.ample)).add p.cR).congr (add_sub_cancel_right ..).symm⟩
    inner ξ := (inner ξ).1
    fixed := (exists_fixed am p.cZ (p.Q + p.h + p.R)).imp fun _ => .imp_right fun k => .of_forall fun q => eq q ▸ k _ (two q) _ le_rfl
    large q := D.large_turn m (val q ▸ (large_ray p large (pos q)).1)
    mem q := ⟨(A.kills i q).mem, (A.kills i q).nonneg⟩
    little := little.mono fun q k => In.mono (by simpa only [In, mul_smul] using k) (p.cZ.smul (zero_le_two.trans (two q))) le }

end

def HasSides (p : PolarisationChoice D H) (S : Robustness.Scale I H) (b : Numbers) (cell : Set (GL (Fin n) 𝔸)) (K N₁ R r : ℕ) (l w x θ ξ B s : ℝ) (δ δ' η : ℝ≥0) (bound : ℝ → ℝ≥0) : Prop :=
  ∀ ⦃N far k T 𝓣 ε⦄ ⦃E : Middle.Scene c.toSetup X N far⦄ ⦃A : Covers.Setting E H b T k 𝓣 ε⦄ ⦃M⦄ (run : IsRun p A M) (z : Fin k) ⦃i : E.I × ℕ → I⦄ ⦃ray : E.I × ℕ → Deg H⦄
    ⦃Y : E.I × ℕ → X.Over⦄ ⦃F : ∀ q, (Y q).Cx H⦄ ⦃j w' ξ' am⦄ ⦃σ : Bool → _⦄ ⦃C v⦄ ⦃a : ℚ⦄, letI 𝕋 q := Values.slowCopier (flatGroundFieldEmbedding (A.Y' q)) D.slower
  Tendsto i E.T.𝒰 S.l → (∀ q, M q = S.N (i q) ∧ 2 ≤ M q ∧ S.𝒵 (i q) = {(A.z z q).1} ∧ ray q = fibre p + (M q - 1) • p.Z) →
  A.IsClose run.window D.unit K w' x ξ' → Inner.IsInner K (δ / 3) a E.T.𝒰 (A.cover run.window j) →
  (∀ q g, Cvx g → Cvx (b.K • (A.g q).p - (g + l • p.R)) → Summit.Model.dim ((A.S q).N j) g ≤ Summit.Model.reach ((A.S q).N j) g (g + l • p.R) 1 + δ / 3) → 40 * (K * x) ≤ a →
  (∀ q g, In (b.range d) (A.g q).p g → Summit.Model.dim (A.M q j) g = (F q).obj.chi g) → Tendsto (fun q => w * S.t (i q) (F q).obj.chi) E.T.𝒰 (𝓝 v) →
  Values.Governs (H := fun _ => H) (𝕋 := 𝕋) (h := ray) N₁ E.T.𝒰 am (S.𝒵 <| i ·) (fun q => w • S.t (i q)) C (σ true) (σ false) →
  ∀ ⦃𝓑⦄ ⦃level : E.β → ℚ⦄, (∀ t ∈ 𝓑, A.extra t = 0 ∧ A.level t - A.y = level t / (2 * b.K)) → ∀ (m : ℕ) (g : c.𝔾), g.1 ∈ cell → ∀ ⦃υ : E.I × ℕ → Deg H⦄,
  (∀ q, (υ q).1 = D.tilt p.κ (E.clock.term q.1) g) → ∀ e : ℚ, (e : ℝ) ∈ Icc 0 (δ / 12 : ℝ) →
    (A.input freeCoverPerm).HasSide 𝓑 level r j a e η (X₁ := D.slow) (Diagonal.Seeds.twice (D.label (D.lift g⁻¹))).toRingHom D.origin (fun t q => (t : ℝ) • ray q + (t : ℝ) • υ q)
      (Covers.IsShown E.T.𝒰 𝕋 am (S.𝒵 <| i ·) σ m R r θ ξ B s v δ' η bound)

set_option maxHeartbeats 3200000 in
variable (D) in
theorem exists_sides (slack : ℝ) (N₁ r : ℕ) {R : ℕ} (R0 : 0 < R) : ∀ᶠ K : ℕ in atTop, ∃ Λ > (0 : ℝ≥0), ∃ s : ℝ≥0, ∀ m > (0 : ℝ), ∀ a > (0 : ℝ), ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0,
    ∀ᶠ ε₀ in 𝓝[>] 0, ∀ β ∈ (D.slowFactor slack).moves, ∃ cell ∈ 𝓝 1, ∀ l ∈ Ioc (0 : ℝ) (1 / 2), ∀ x > (0 : ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
    ∀ᶠ H in Summit.Fibres.polars P, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᶠ Δ in 𝓝[>] 0, ∀ {h : Deg H} (p : PolarisationChoice D H), majorant ≤ H.1 → (∀ g ∈ D.labels, D.turn g ∈ β → SameDegrees H H (D.turn g)) →
    IsAmple (X.self.all.rich H) h → IsLarge h.1 → h.1 ∈ Icc 0 (m • majorant) → p.j = j ∧ p.κ = κ ∧ p.r = ρ ∧ p.h = y • h →
    ∀ {I : Type} {S : Robustness.Scale I H}, (D.slowFactor slack).IsGood S h p.Z β a Δ ε₀ → ∀ᶠ η in 𝓝[>] 0,
    ∀ b : Numbers, K + d + 5 ≤ b.K → b.T ≤ δ / 12 → b.η ≤ η → cost d 1 * b.s ≤ 1 → cost d 1 * (cost d 1 * b.s) ≤ 1 → ∃ ξ > 0, ∃ B bound, ∀ δ' > (0 : ℝ≥0), ∀ᶠ θ in 𝓝[>] 0,
      HasSides p S b cell K N₁ R r l w x θ ξ B s δ δ' (Λ * δ) bound := by
  obtain ⟨N₀, N0, shown⟩ := RayWindowData.exists_shown (𝔠 := c.toSetup) X N₁ r R0
  rw [← map_add_atTop_eq_nat 1, eventually_map, map_add_atTop_eq_nat]
  filter_upwards [shown, D.exists_feeds slack N₀ N0, eventually_ge_atTop (r + 3)] with K ⟨Λ', L, s, shown⟩ feeds long
  obtain ⟨Λ, ⟨shown, has⟩, Λ0⟩ := ((shown.and (RayWindowData.eventually_hasSide (𝔠 := c.toSetup) X K)).and (eventually_gt_atTop 0)).exists
  refine ⟨Λ, Λ0, s, fun m m0 a a0 => (feeds m m0 a a0).mono fun w feeds => ?_⟩
  have tiny (f : ℝ → ℝ) (b) (l : f 0 < b) (k : Continuous f := by fun_prop) : ∀ᶠ x in 𝓝[>] 0, f x ≤ b := nhdsWithin_le_nhds ((k.tendsto 0).eventually_le_const l)
  filter_upwards [Ioc_mem_nhdsGT (show 0 < (1 / (K + 32) : ℝ≥0) by positivity)] with δ ⟨(δ0 : (0 : ℝ) < δ), (le : (δ : ℝ) ≤ 1 / (K + 32))⟩
  have small : (K * δ : ℝ) ≤ 1 ∧ (δ : ℝ) ≤ 32⁻¹ := by
    rw [le_div_iff₀ (by positivity)] at le; constructor <;> linarith only [le, δ0, mul_nonneg K.cast_nonneg δ0.le]
  filter_upwards [feeds δ δ0, Ioc_mem_nhdsGT (show (0 : ℝ) < δ / 16 by positivity)] with ε₀ ⟨β₁, near₁, feeds⟩ mε β moves
  obtain ⟨β₂, near₂, under⟩ := D.exists_under
  have still : (1 : Special n) ∈ β₂ := let ⟨_, k, l⟩ := mem_inf_principal.1 near₂; l (by simpa using mem_of_mem_nhds k) (one_mem _)
  obtain ⟨cell, near, sub⟩ := mem_inf_principal.1 (inter_mem (inter_mem near₁ near₂) moves)
  refine ⟨cell⁻¹, inv_mem_nhds_one _ near, fun l ml x x0 => ?_⟩
  obtain ⟨r₀, pos, feeds⟩ := feeds l ml.1 x x0
  filter_upwards [feeds, under l ml.1 x x0] with κ feeds under
  filter_upwards [feeds, under] with j feeds under
  filter_upwards [Icc_mem_nhdsGT pos] with ρ gap
  filter_upwards [feeds] with H feeds
  filter_upwards [feeds, under (Divisors.smul_mem m0.le Divisors.majorant_mem), self_mem_nhdsWithin] with y feeds round (y0 : 0 < y)
  filter_upwards [feeds] with Δ feeds h p top same am large mem ⟨ej, eκ, eρ, eh⟩ I S good
  subst ej eκ eρ
  replace large : IsLarge p.h.1 := eh ▸ large_smul y0 large
  have faster {β'} (sub : β' ⊆ β) (k) := D.good_faster (β := β') { good with moved := fun ρ m => good.moved ρ (sub m), steady := fun ρ m => good.steady ρ (sub m) } am k p.cZ
  obtain ⟨⟨⟨b₀, full₀⟩, b₁, full₁⟩, ⟨k₁, -, fixed₁⟩, κ, vol⟩ := And.intro (And.intro good.full (faster (empty_subset β) nofun).full)
    (And.intro (exists_fixed (v := p.Q + p.h + p.R) (Covers.ample_of p.ample one_pos (p.cQ.add p.cR).congr X.self) p.cZ h) (exists_ratio p))
  filter_upwards [RayWindowData.eventually_inner (𝔠 := c.toSetup) X K δ0, tiny id δ δ0, tiny (|Λ' * (1 + |w| * |b₁| * cost d k₁)| * ·) δ (by simpa using δ0)] with η fits lη lη' b far low le size size'
  replace far : K + d + 6 ≤ b.K := by push_cast at far; linarith only [far]
  have d0 := d.cast_nonneg (α := ℝ)
  obtain ⟨ξ, ⟨under, thin⟩, mξ⟩ := (((under (ample_fibre p).nef).and ((Covers.tendsto_deepModuleThinness b.lim d (b.range d) b.s).eventually_le_const δ0)).and (Ioc_mem_nhdsGT δ0)).exists
  let B := Covers.Setting.bound b d (RayWindowData.extent b d K κ L)
  refine ⟨ξ, mξ.1, B (d + 2), (B · |>.toNNReal), fun δ' pos => ?_⟩
  filter_upwards [Icc_mem_nhdsGT (show (0 : ℝ) < 16⁻¹ by simp), tiny (fun θ => ((1 + 64 * θ) ^ d - 1) * B (2 * (r + R : ℕ) + 2)) δ' (by simpa using pos)] with θ mθ jump
  intro _ _ _ _ _ _ E A M run z i ray Y F j _ _ am' σ C v a₀ lim val close inner even narrow chi value governs 𝓑 level rows k g near υ tilt e me
  choose eM two eZ eray using val
  obtain ⟨⟨γ, label⟩, eγ⟩ : ∃ γ, D.lift g⁻¹ = γ := ⟨_, rfl⟩
  have res : resGL n γ.toGL = g.1⁻¹ := by simpa only [eγ] using! D.res_lift g⁻¹
  obtain ⟨⟨in₁, in₂⟩, moves⟩ := sub (show resGL n γ.toGL ∈ cell from res ▸ near) label
  let τ := D.turning label (same γ label moves)
  let V := aimOfRun run two large ml (vol run)
  have wide := widens run two large ml (vol run) j
  have relabel : ExactTestTheory.relabel (D.turn γ) = τ.deg := funext fun a => dite_eq_left (τ.deg a).2
  have ample {v} (am : IsAmple (X.self.all.rich H) v) : IsAmple (X.self.all.rich H) (τ.deg v) := Values.ample_turn (e := τ.shift) τ.same am
  have one : (S.𝒵 <| i ·) = fun q => {(A.z z q).1} := funext eZ
  have unit (q) (t : ℝ) : Cvx (t • υ q) := show IsConvex (t • (υ q).1) from tilt q ▸ D.flat_tilt p.κ _ g t
  have flat (q) : Dom (X.self.all.rich H) 0 (τ.deg (ray q) - τ.deg (ray q + υ q)) := by
    have k (t : ℝ) : Cvx (t • τ.deg (υ q)) := τ.shift.isPull.convex (unit q t)
    rw [map_add]; exact ⟨(k (-1)).nef, (k 1).nef⟩
  replace feeds (ξ) := feeds (faster (singleton_subset_iff.2 moves) (forall_eq.2 (relabel ▸ ample am))) p.big am mem gap γ in₁ rfl (τ.deg h).2 (relabel ▸ ample am)
    (C := V.covers j ξ) (t := fun q => w • S.t (i q)) (t' := fun q => ExactTestTheory.moved (D.turn γ) (w • S.t (i q))) (v := (τ.deg <| ray ·)) (u := fun q => τ.deg (ray q + υ q))
    lim (wide ξ) (fun _ => rfl) (fun _ => .rfl) (fun _ => .rfl) fun q => by
      refine ⟨eM q ▸ one_le_two.trans (two q), rfl, show (p.Q + p.h + p.R + M q • p.Z).1 = _ by rw [← p.rest, eh, eM]; rfl, flat q, ?_⟩
      rw [← D.polar_turn res, ← D.turn_base p.base γ, ← D.rest_turn γ, ← p.rest, ← tilt, ← eM]
      exact congrArg (·.1 ∘ D.turn γ) (show ray q + υ q = (1 - p.κ : ℝ) • p.Q + υ q + ((1 - p.κ) * y) • h + (1 - p.r : ℝ) • p.R + (M q - 1) • p.Z by rw [eray, fibre, eh]; module)
  rw [one] at feeds governs ⊢
  obtain ⟨polytope, under⟩ := under γ in₂ (wide A.still)
  have ready := isReady z label τ eray unit flat x0 (by push_cast at narrow; linarith only [narrow, x0]) small (by linarith only [far, d0]) mε.2 ((lim.eventually good.small).mono fun q k => by
      obtain ⟨-, z, e, dom⟩ := k.2 _ ((eZ q).ge rfl)
      rw [eM, ← Subtype.ext e]; exact dom) (fits V inner even (small.2.trans (by norm_num)) le size size' far) ((feeds A.still).choose_spec.near _ (.tail _ (.head _))).2
    (polytope.le fun q _ => by rw [← D.polar_turn res, ← tilt, run.Q]; rfl)
  have my : (e + A.x : ℝ) ∈ Icc 0 (δ / 6 : ℝ) := by rw [run.x]; constructor <;> linarith only [me.1, me.2, low, b.mem.1]
  obtain ⟨k₂, -, fixed₂⟩ := exists_fixed (ample (ample_fibre p)) p.cZ (τ.deg h)
  rw [eγ]
  refine has (l := 2 * b.K) τ ready close even (by linarith only [A.one]) ((round 1 still (wide A.still)).2.le fun q v => sub_le_sub_right ?_ _) ⟨long, K.le_succ⟩
    ⟨le.trans lη, by linarith only [low, small.2]⟩ ⟨Rat.cast_nonneg.1 me.1, my.2⟩ rows D.origin_unit (fun t q => (congrArg τ.deg (smul_add ..).symm).trans (map_smul ..))
    (shown τ (b := |w| * |b₁| * cost d k₁) (b' := |w| * |b₀| * cost d k₂) (D.isTurn label) ((eventually_ge_atTop 1).and
      (IsLarge.eventually_le ⟨1, one_pos, by rwa [one_smul]⟩ (τ.shift.isPull.convex H.2))).exists ready my feeds ?_ governs chi value ?_
      ((mul_le_mul (le_abs_self _) le b.η0.le (abs_nonneg _)).trans lη') mξ thin (under.le fun q z => sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ mξ.1.le) _) k mθ jump)
  · rw [show V.p q - ((A.r q).Q + (2 * b.K)⁻¹ • (A.r q).Z) = y • h by rw [run.Q, run.Z, inv_smul_smul₀ (by linarith only [A.one]), ← eh]; dsimp only [V]; module, D.turn_one]
    exact (abs_of_nonneg (mul_nonneg y0.le (mem.1 v))).trans_le (mul_le_mul_of_nonneg_left (mem.2 v) y0.le)
  · refine (lim.eventually ((full₁.hasNorm w k₁).and (((D.shift label).full (fun _ => τ.same) full₀).hasNorm w k₂))).mono fun q k =>
      ⟨k.1 (V.ample q) (V.large q) ?_, k.2 (ample (am' q)) (ready.large q) ?_⟩
    · rw [← eM]; exact fixed₁ _ (two q) _ (sub_le_self _ zero_le_one)
    beta_reduce
    rw [relabel, eray, deg_ray, deg_ray, ← eM]; exact fixed₂ _ (two q) _ le_rfl
  · refine (lim.eventually good.few.choose_spec).mono fun q k => ⟨eray q ▸ (large_ray p large (sub_nonneg.2 (one_le_two.trans (two q)))).1.nonneg, funext fun z => ?_⟩
    have := congrFun (D.turn_base (k.2 _ ((eZ q).ge rfl)).1 γ) z
    rw [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, show p.Z.1 (D.turn γ z) = _ from congrFun (D.turn_base p.base γ) z] at this
    exact sub_right_injective this
  rw [eray, deg_ray]
  change (fibre p).1 (D.turn γ z) + (M q - 1) * p.Z.1 z - (p.Q.1 z + p.h.1 z + p.R.1 z + M q * p.Z.1 z) ≤ (fibre p).1 (D.turn γ z)
  linarith only [show 0 ≤ p.Q.1 z + p.h.1 z + p.R.1 z + 1 * p.Z.1 z from (large_ray p large zero_le_one).2.nonneg z]

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data
