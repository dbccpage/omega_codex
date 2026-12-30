import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.GoodTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.OddModuleShortness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.RankWeight
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.RowPlane
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SecondCover.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology
open Summit.Transport (Dom IsAmple AreSmall cost)
open Covers (Cvx cvx freeCoverPerm)
open Join (height height_pos height_eq le_height tendsto_cast dom_of good_mono slower)
open Diagonal (IsLarge)
open Set (Icc Ioc)
open scoped Grand.Volume NNReal

variable {P I : Type} [Divisors P] {d n N : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n]
  [NeZero (2 * frank n - 2)] {c : Polytopes.Ready Ω n} (D : Data X c)

theorem reweighted_mono [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far T m} {E : Middle.Scene c.toSetup X N far} {U : Middle.Input E T m} {σ ρ R K Good v cell u x a b C t}
    (h : WeighsForRank U σ ρ K Good v cell u x a C t) (le : a ≤ b) (few : R ≤ K) : WeighsForRank U σ ρ R Good v cell u x b C t := fun j good S B e l r z k =>
  (h j good S B e (le.trans l) r z ⟨k.1, k.2, k.3, k.4, k.le.imp fun _ => .imp_right fun k σ s rank sum near =>
    k σ s rank (sum.trans le) fun g m M alike e o i => (near g m M alike e o i).trans le⟩).imp_right fun h i m => h i (Finset.Icc_subset_Icc_right few m)

theorem hasSide_mono [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far T m r} {X₁ : Summit.Model P d} {E : Middle.Scene c.toSetup X N far} {U : Middle.Input E T m}
    {𝓑 level j a e η p v deg Good Good'} (h : U.HasSide (X₁ := X₁) (H := H) 𝓑 level r j a e η p v deg Good) (le : Good ≤ Good') : U.HasSide 𝓑 level r j a e η p v deg Good' :=
  h.imp fun _ => .imp fun _ => .imp_right (.imp_left (le _))

set_option maxHeartbeats 3200000 in
theorem Data.hasReads (rich : D.IsInscribed) (lone : D.other ≠ 0 ∨ D.rest = 0) (slack : ℝ) : D.HasReads slack := by
  intro R₀
  let := D.hosts.consts
  obtain ⟨N₁, governs, enough, N0⟩ := ((Join.eventually_governs d).and ((eventually_ge_atTop (Join.dial d).K).and (eventually_gt_atTop R₀))).exists
  obtain ⟨k, R, r, rows, C₀, C0, C, weighs⟩ := exists_weighs D N₁
  obtain ⟨K, ⟨Λ, Λ0, s, sides⟩, long⟩ := ((D.exists_sides slack N₁ r R.succ_pos).and (eventually_ge_atTop (2 * r + d + 3 + 3))).exists
  refine ⟨2 * r + d + 3, K, C, by omega, long, fun m a => ?_⟩
  obtain ⟨B, settled, sides, B0⟩ := ((exists_settled D slack m a (Join.lag d)).and ((tendsto_inv_atTop_nhdsGT_zero.eventually
    (sides (max m 1) (by positivity) (max a 1) (by positivity))).and (eventually_gt_atTop 0))).exists
  refine ⟨B, B0, fun ε pos => ?_⟩
  have real := (NNReal.continuous_coe.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨δ, sides, δ0 : 0 < δ, δ1, cheap⟩ := (sides.and (eventually_mem_nhdsWithin.and ((real.eventually_le_const (u := 8⁻¹) (by simp)).and
    (((real.const_mul (Λ : ℝ)).const_mul C₀).eventually_le_const (u := ε) (by simpa))))).exists
  obtain ⟨u, u0, twist⟩ := exists_pos_rat_lt (show (0 : ℝ) < δ / 12 by positivity)
  refine ⟨δ / 3, ⟨by positivity, by linarith only [δ1]⟩, u, u0, ?_⟩
  have := pos_of_gt N0
  filter_upwards [sides, settled, Ioc_mem_nhdsGT (show (0 : ℝ) < min 1 (min (N₁ : ℝ)⁻¹ (k + 1 : ℝ)⁻¹) / 2 by positivity)] with ε₀ sides settled ⟨ε0, tiny⟩ β moves
  simp only [le_div_iff₀' (two_pos (α := ℝ)), le_min_iff] at tiny
  obtain ⟨_, near, sides⟩ := sides β moves
  obtain ⟨cell, compact, inside, near⟩ := Join.exists_cell c near
  refine ⟨_, near, fun l ml x x0 => ?_⟩
  have x1 : 0 < min (x / 5) K := lt_min (by positivity) (Nat.cast_pos.2 (by omega))
  obtain ⟨ξ, ξ0, close⟩ := SquareSetting.exists_close K D ⟨x1, min_le_right ..⟩ one_pos
  refine ⟨min (min ξ (δ / 12)) ((2 * (K + d + 5 : ℝ))⁻¹ / 2), by positivity, ?_⟩
  filter_upwards [tendsto_cast.eventually (sides l ml _ x1), tendsto_cast.eventually (Ioc_mem_nhdsGT one_half_pos)] with κ sides half
  filter_upwards [sides, settled, close, eventually_margin D rich] with j sides settled close margin
  filter_upwards [margin κ (Rat.cast_pos.1 half.1), tendsto_cast.eventually sides] with ρ margin sides
  filter_upwards [settled, sides] with H settled sides major same h ample mem
  have large : IsLarge h.1 := ⟨1, one_pos, mem.1.trans (one_smul ..).ge⟩
  filter_upwards [sides, eventually_mem_nhdsWithin] with y sides (y0 : 0 < y)
  filter_upwards [sides, settled large mem.2 y y0] with Δ sides settled
  rintro p ⟨ej, rfl, er, eh, base⟩ I S good finite z ez
  have wide : IsLarge p.h.1 := let ⟨t, z, l⟩ := large; ⟨t / y, div_pos z y0, by rwa [eh, Submodule.coe_smul, smul_smul, div_mul_cancel₀ _ y0.ne']⟩
  obtain ⟨deep, settles⟩ := settled p ej half.2 eh base S good finite z ez
  obtain ⟨full, norm⟩ := exists_norm good wide y0 eh B⁻¹
  refine ⟨deep, (slowFrame S wide).proper, ?_⟩
  filter_upwards [sides p major (fun _ _ => same _) ample large ⟨large.nonneg, mem.2.trans (smul_le_smul_of_nonneg_right (le_max_left ..) (majorant_pos · |>.le))⟩
    ⟨ej, rfl, congrArg _ er, eh⟩ (good_mono good (le_max_left ..) le_rfl), Ioc_mem_nhdsGT ξ0] with η sides small b eK short eη size once twice e
  have narrows : 2 * b.T ≤ (2 * b.K)⁻¹ := by rw [eK]; linarith only [short.trans (min_le_right ..)]
  replace short := short.trans (min_le_left ..)
  obtain ⟨step, step0, bed, bound, sides⟩ := sides b eK.ge (short.trans (min_le_right ..)) eη.le once twice
  obtain ⟨δ₂, δ₂0, weighs⟩ := weighs p S wide ez (margin p ej rfl er) settles (eventually_small good ε0.le tiny.2.2) compact (mul_pos Λ0 δ0) step0
  obtain ⟨L, lip⟩ := Covers.Setting.exists_slope (X := X) (𝔠 := c.toSetup) (k := e) (c := b)
  refine ⟨fun a₀ t => ∀ (𝓑 : Heights (2 * r + d + 3) D b) (U V) ⦃scales T⦄ (W : Covering p scales b T e) (s top eq) ⦃Y : Level → X.Over⦄ (E : ∀ q, (Y q).Cx H) (o v) (σ : Bool → _) (f),
    letI A := W.setting 𝓑 U V; letI Γ := W.course (S := S) 𝓑 U V s top eq
    (∀ q, W.z o q = z (s q)) → (∀ q g, Covers.In (b.range d) ((p.geometry scales W.half W.two).p q) g → Summit.Model.dim (W.M q true) g = (E q).obj.chi g) →
    (∀ q g, Cvx g → Cvx (b.K • (p.geometry scales W.half W.two).p q - (g + l • p.R)) →
      Summit.Model.dim ((W.covers q).N true) g ≤ Summit.Model.reach ((W.covers q).N true) g (g + l • p.R) 1 + δ / 3) →
    Tendsto (fun q => B⁻¹ * S.t (s q) (E q).obj.chi) levels (𝓝 v) → Join.Reads levels Γ.level Γ.copier (fun q => (B⁻¹ • S.t) (s q)) σ →
    Values.Governs (H := fun _ => H) (𝕋 := Γ.copier) (h := Γ.polar) N₁ levels (Γ.level · |>.ample) (S.𝒵 <| s ·) (fun q => B⁻¹ • S.t (s q)) f (σ true) (σ false) →
    (∀ x ∈ t.𝓛, ∀ y ∈ t.𝓛, D.other ≠ 0 ∨ x = y → ((x : ℝ), (y : ℝ)) ∈ 𝓑.𝓑) →
      WeighsForRank (A.input freeCoverPerm) (fun M => σ true fun q => (slower H D.same).res (M q)) (fun j M => Ranks.irr (L := Γ.stage) levels j fun q => (slower H D.same).res (M q)) R₀
        (fun j => j = true ∧ Inner.IsInner K (δ / 3) a₀ levels (A.cover (W.isRun 𝓑 U V).window true)) (fun _ => v) {g | g.1 ∈ Subtype.val '' cell} u a₀ ε C t, fun a₀ high => ?_, ?_⟩
  swap
  · rintro 𝓑 U V scales T W s top eq Y E ⟨o, kills⟩ chi ⟨_, _, fine⟩ even
    let Γ := W.course (S := S) 𝓑 U V s top eq
    have along := Whole.tendsto_levels top
    have few := along.eventually (eventually_small good ε0.le tiny.2.1)
    obtain ⟨v, lim⟩ := exists_limit good wide y0 eh B⁻¹ along fine
    obtain ⟨σ, reads⟩ := Join.exists_reads (L := Γ.level) (t := fun q => (B⁻¹ • S.t) (s q)) Γ.copier enough few (Fine.deep_comp deep along fun _ => le_rfl)
    replace governs := governs (b := full) reads ((few.and (along.eventually norm)).mono fun q h => ⟨(slowFrame S wide).proper _, h⟩)
    exact ⟨v, σ, by simpa only [mul_inv_cancel_left₀ B0.ne'] using lim.const_mul B, reads, Bool.rec (governs.right.mono (by omega)) (governs.left.mono (by omega)),
      fun _ _ k => k 𝓑 U V W s top eq E o v σ _ kills chi even lim reads governs⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℚ) < 1 / 32 by norm_num)] with w narrow
  refine ⟨r + 1 + a₀, ↑(δ₂ / 100), by positivity, fun K₂ η₂ η0 => ?_⟩
  have five : Tendsto (5 * · : ℝ → ℝ) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (b := (5 : ℝ)) (by norm_num) (tendsto_id (x := 𝓝[>] 0))
  obtain ⟨θ, sides, 𝓐, 𝓛, range, dense, weighs⟩ := ((five.eventually (sides _ (half_pos δ₂0))).and
    (weighs (b.thickness d e c.M.X.tower.v).toNNReal K₂ L s bed bound η₂ η0 a₀ (Rat.cast_nonneg.1 (high.trans' (by positivity))) w narrow)).exists
  refine ⟨𝓐, 𝓛, fun x m => (show 1 / 16 ≤ x ∧ x ≤ (2 * r + 3 : ℚ) by rify; exact range x m).imp_right (·.trans (mod_cast by omega)), ?_⟩
  intro 𝓑 U V scales T W s top eq Y E o v σ f kills chi even lim reads governs has
  let Γ := W.course (S := S) 𝓑 U V s top eq
  have along := Whole.tendsto_levels top
  have run := W.isRun 𝓑 U V
  have ruled := W.isRuled (S := S) 𝓑 U V s top eq lone le_rfl range dense has (lip _)
  replace close := (close run ej (short.trans (min_le_left ..)) (eη.trans_le small.2) size (by linarith only [eK]) (by omega)).1 (2 * b.T) ⟨le_rfl, narrows⟩
  refine reweighted_mono (weighs Γ (fun g q => ⟨_, tilt_mem D p.κ q.1.1 g⟩) reads (Bool.rec governs.right governs.left) (fun _ _ => rfl) (U := (W.setting 𝓑 U V).input freeCoverPerm)
    ⟨(⟨W.isOdd 𝓑 _ _ ·⟩), fun i m => ?_⟩ ruled.1 ruled.2.choose_spec u (by rify; linarith only [twist, δ1]) ?_) cheap N0.le
  · simpa only [kills] using! W.clears 𝓑 U V (R := R) m.1 (by linarith only [m.2, rows.1]) (by omega) o
      ((along.eventually (eventually_comes good (by linarith only [tiny.1]))).mono fun q h => by rw [eq, kills]; exact h _ ((ez _).ge rfl))
  refine Bool.rec (fun h => Bool.noConfusion h.1) fun inner g m t i => ?_
  exact hasSide_mono (sides run o (i := s) (ray := Γ.polar) (F := E) along (fun q => ⟨eq q, scales.two q, (ez _).trans (congrArg ({·.1}) (kills q).symm),
    congrArg (fibre p + · • p.Z) (Γ.height_eq q)⟩) close inner.2 even (high.trans' (by grw [min_le_left]; linarith only)) chi lim governs (W.diagonal 𝓑 U V) k g (inside m)
    (υ := fun q => ⟨_, tilt_mem D p.κ q.1.1 g⟩) (fun _ => rfl) t ⟨Rat.cast_nonneg.2 i.1, (Rat.cast_le.2 i.2).trans twist.le⟩) fun _ k => ⟨k.1, k.2, k.3, k.4, k.5⟩

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
