import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.GoodTestBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.TestStabilisation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetRelations.CauchyUnits

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology
open Summit.Transport (Dom IsAmple AreSmall cost)
open Covers (Cvx cvx freeCoverPerm)
open Join (height height_pos height_eq le_height tendsto_cast dom_of)
open Diagonal (IsLarge)
open Set (Icc Ioc)
open scoped Grand.Volume NNReal

variable {P I : Type} [Divisors P] {d n N : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n]
  [NeZero (2 * frank n - 2)] {c : Polytopes.Ready Ω n} (D : Data X c)
  {S : Robustness.Scale I H} {h : Deg H} {β : Set (P → P)} {a b Δ ε slack y : ℝ}

theorem eventually_margin (rich : D.IsInscribed) : ∀ᶠ j in atTop, ∀ κ > (0 : ℚ), ∀ᶠ r in 𝓝[>] 0, ∀ {H} (p : PolarisationChoice D H), p.j = j → p.κ = κ → p.r = r → D.HasMargin (fibre p) D.rest p.κ := by
  obtain ⟨⟨C, C0, margin⟩, M, M0, low⟩ := And.intro (D.exists_margin rich) (D.low (A := majorant) (IsConvex.isDivisor Divisors.majorant_mem))
  refine margin.mono fun j margin κ κ0 => (tendsto_cast.eventually (Ioc_mem_nhdsGT (show 0 < κ / C / M by positivity))).mono ?_
  rintro r ⟨r0, le⟩ H p rfl rfl rfl
  replace low := low.self_of_nhds 1 (by simp) (p.κ / C / M) (r0.le.trans le)
  rw [div_mul_cancel₀ _ M0.ne'] at low
  rw [show D.rest = D.others majorant from D.rest_eq]
  refine margin _ κ0 (IsConvex.isDivisor (Divisors.smul_mem r0.le Divisors.majorant_mem))
    (low.mono fun v => le_trans (by simpa using mul_le_mul_of_nonneg_right le (majorant_pos v).le)) p.base.1
    Divisors.majorant_mem ⟨1, one_pos, (one_smul ..).ge⟩ fun v => ?_
  have x := p.le.2 v; have y := mul_nonneg p.mem.1.1.le (p.le.1 v)
  rw [← show p.R.1 = D.others majorant from p.rest.trans D.rest_eq]
  dsimp [LinearMap.funLeft] at x ⊢; linarith only [x, y, mul_nonneg p.mem.2 (p.R0 v)]

theorem tilt_mem (κ k g) : D.tilt κ k g ∈ Deg H := by
  obtain ⟨ψ, e⟩ := D.exists_tilt κ k g
  have neg : D.order (-ψ) = -D.order ψ := funext fun _ => by simp [Whole.Moving.order]
  exact e ▸ ⟨0, by simpa using! (D.x_mem ψ).1, by simpa [neg] using! (D.x_mem (-ψ)).1⟩

variable {D} {p : PolarisationChoice D H} (good : (D.slowFactor slack).IsGood S h p.Z β a Δ ε)
include good

theorem eventually_small (pos : 0 ≤ ε) (le : 2 * ε ≤ b) : ∀ᶠ i in S.l, AreSmall D.slow.self (S.𝒵 i) (b • (slowLevel p S i).p) := good.small.mono fun i k z m =>
  (k.2 z m).imp_right <| .imp fun _ => .imp_right fun dom => dom.mono <| (((cvx (ample_fibre p)).smul (show 0 ≤ b by linarith only [pos, le])).add
    (p.cZ.smul (show 0 ≤ b * height S i - ε * S.N i by nlinarith only [pos, le, le_height S i, height_pos S i]))).congr
      (b := b • (fibre p + height S i • p.Z) - (ε * S.N i) • p.Z)

theorem eventually_comes (lt : ε < 1) : ∀ᶠ i in S.l, ∀ z ∈ S.𝒵 i, D.footed.Comes (S.N i • p.Z.1 - z) := by
  obtain ⟨_, few⟩ := good.few
  filter_upwards [few, S.top.eventually_gt_atTop 0] with i k pos z m
  obtain ⟨⟨u, a, x⟩, v, b, y⟩ := And.intro (k.2 z m).1.1 (D.bases_smul p.base (mul_pos (sub_pos.2 lt) pos)).1
  exact ⟨u + v, Divisors.add_mem a b, (D.footed.map.isPull.linear.map_add u v).trans ((congrArg₂ (· + ·) x y).trans (by module))⟩

omit good in
theorem dom_polar (pos : 0 < y) (eq : p.h = y • h) {i} (N0 : 0 ≤ S.N i) {g : Deg H} (more : Cvx (g - (fibre p + height S i • p.Z))) :
    Dom (X.self.all.rich H) ((((1 - p.κ) * y)⁻¹ + 2) • g) (h + S.N i • p.Z) := by
  have κ := sub_pos.2 p.mem.1.2
  have z := (inv_pos.2 (mul_pos κ pos)).le
  have cv : Cvx h := ((cvx p.ample).smul (inv_pos.2 pos).le).congr (by rw [eq, inv_smul_smul₀ pos.ne'])
  refine dom_of (cv.add (p.cZ.smul N0)) <| (((more.smul (add_nonneg z zero_le_two)).add ((((p.cQ.smul κ.le).add (p.cR.smul (x := 1 - p.r) (by linarith only [p.slack.2]))).add
    (p.cZ.smul (height_pos S i).le)).smul z)).add (((cvx (ample_fibre p)).smul zero_le_two).add (p.cZ.smul (sub_nonneg.2 (le_height S i))))).congr ?_
  rw [fibre, eq]; match_scalars <;> field_simp <;> ring

variable (large : IsLarge p.h.1) (pos : 0 < y) (eq : p.h = y • h) (w : ℝ)
include large pos eq

theorem exists_norm : ∃ b, ∀ᶠ i in S.l, Diagonal.SheafComparison.HasNorm D.slow (w • S.t i) (slowLevel p S i).p b :=
  good.full.elim fun _ full => ⟨_, ((full.hasNorm w _).and (S.top.eventually_ge_atTop 0)).mono fun i k => k.1 (slowLevel p S i).ample
    ((large_fibre large).imp fun _ k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right ((slowFrame S large).base.mem i).1) k.1.le)⟩)
    (dom_polar pos eq k.2 (Cvx.zero.congr (sub_self _).symm))⟩

theorem exists_limit {J : Type} {𝒰 : Ultrafilter J} {s : J → I} (lim : Tendsto s 𝒰 S.l) {Y : J → X.Over} {E : ∀ q, (Y q).Cx H} {g : J → Deg H} {x : ℝ}
    (fine : ∀ q, Cvx (g q - (fibre p + height S (s q) • p.Z)) ∧ Summit.Transport.IsThick (E q) ∧ Summit.Transport.size (g q) (E q) ≤ x) :
    ∃ v, Tendsto (fun q => w * S.t (s q) (E q).obj.chi) 𝒰 (𝓝 v) := by
  obtain ⟨b, full⟩ := good.full
  have same : SameDegrees H H id := ⟨(Tests.Space.polar H).2, 1, one_pos, by simpa using Summit.Transport.convex_zero⟩
  refine (isCompact_closedBall 0 (|w| * (|b| * (cost d (((1 - p.κ) * y)⁻¹ + 2) * x))) |>.ultrafilter_le_nhds (𝒰.map _) (tendsto_principal.2 ?_)).imp fun _ => And.right
  filter_upwards [lim.eventually full, lim.eventually (S.top.eventually_ge_atTop 0)] with q full N0
  have le := full (D.same.isAlong_cx same ((Covers.shift (Y q) (.refl _)).isAlong_cx same (ExactTestTheory.isAlong_of (Y := Y q) (.of_isThick (fine q).2.1 p.ample p.le.1) p.ample large)))
  rw [Summit.Model.Shift.chi_directImage, Summit.Model.Shift.chi_directImage, Summit.Model.Shift.size_directImage, Summit.Model.Shift.size_directImage] at le
  have cv : Cvx (g q) := ((fine q).1.add (cvx (slowLevel p S (s q)).ample)).congr (sub_add_cancel ..)
  exact mem_closedBall_zero_iff.2 ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (le.trans (mul_le_mul (le_abs_self b)
    ((Summit.Transport.size_le (A := (Y q).all.rich H) cv (dom_polar pos eq N0 (fine q).1) (E q)).trans
      (mul_le_mul_of_nonneg_left (fine q).2.2 (Summit.Transport.cost_twist_constant_pos ..).le)) (Summit.Transport.size_nonneg ..) (abs_nonneg b))) (abs_nonneg w)))

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
