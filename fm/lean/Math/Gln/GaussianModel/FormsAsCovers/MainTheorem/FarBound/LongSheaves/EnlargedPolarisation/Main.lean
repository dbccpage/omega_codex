import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.QuotientModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.TestValue

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Wider
open CategoryTheory RamanujanBound Filter Topology Set Transport Transport.Frame GenericFibreTheory.Rational
open Grand.Limit (Divisors IsConvex)
open Robustness.Covers (Cvx In)
open Robustness.Ranks (koszulHomologyLength₃ defect_le_add_of_isoError_le)
open FormsAsCovers.Language.Thick (coh)
open Tame (miss)

def WidensFrom (d : ℕ) (K L c : ℝ) : Prop := ∀ ⦃ω : ℝ → ℝ⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∃ ϖ, Tendsto ϖ (𝓝[>] 0) (𝓝 0) ∧ ∃ η > (0 : ℝ),
  ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃H : (convex P).Convex⦄ ⦃h g k : Deg H⦄ ⦃D : Set _⦄ ⦃t : Test H⦄, X.IsBig H → IsAmple (X.self.all.rich H) h →
    IsConvex g.1 → IsConvex k.1 → IsConvex (K • h - k).1 → g.1 ≤ k → X.Pseudo ↑(g - k + η • h) → D.Finite → AreSmall X.self D (c⁻¹ • h) →
    (∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, IsThick E → |value t E| ≤ size h E) → ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m r⦄, 0 < m → 0 ≤ r → IsFine D (L • h) E → HasModulus h ω m E →
      (∀ ⦃Y' : X.Over⦄ ⦃F : Y'.Cx H⦄, IsFine D (h + g) F → HasModulus (h + g) ϖ (c * m) F → IsWider h g c ε m F E → |value t F| ≤ r) → |value t E| ≤ c * r + ε * m

variable (d : ℕ) [NeZero d] {K : ℝ}

set_option maxHeartbeats 1600000 in
theorem exists_widensFrom (K0 : 0 ≤ K) : ∃ L, ∃ c ≥ 1, WidensFrom d K L c := by
  obtain ⟨A, worth⟩ := (Line.exists_isTestExtension d).exists
  obtain ⟨N, N0, round⟩ := Tame.exists_following d (A + d + 1)
  obtain ⟨B, B1, I, _, w, round⟩ := round 1 0
  obtain ⟨L, C, C0, shadow⟩ := exists_shadow d (J := (A + d + 1 + N) * (1 + K)) (K := 1 + K) (by positivity) (by linarith)
  have d0 := d.cast_nonneg (α := ℝ); have A0 := A.cast_nonneg (α := ℝ); have := Tame.nearRegularLossBoundCost_pos d 0
  obtain ⟨c, four, total, many, first, second⟩ := ((eventually_ge_atTop (4 : ℝ)).and <| (eventually_ge_atTop (∑ i, |w i|)).and <| (eventually_ge_atTop (N : ℝ)).and <|
    (eventually_ge_atTop (B * ((d + 1) * (C + 1)))).and (eventually_ge_atTop (B * (Tame.nearRegularLossBoundCost d 0 * (C + (d + 1) * (C + 1)) + (d + 1) * (C + 1))))).exists
  have c0 : 0 < c := by positivity
  refine ⟨L, c, by linarith, fun ω lim ε ε0 => ?_⟩
  obtain ⟨δ, (δ0 : 0 < δ), l₁, l₂, l₃⟩ := (eventually_mem_nhdsWithin.and <| (Layers.Family.eventually_mul N one_pos).and <|
    (Layers.Family.eventually_mul (A * (3 * N + 2)) ε0).and (Layers.Family.eventually_mul (B * (Tame.nearRegularLossBoundCost d 0 * (4 * N + 1))) ε0)).exists
  obtain ⟨Λ, Λ0, η, η0, shadow⟩ := shadow lim δ δ0
  refine ⟨((6 + 2 * cost d 1) * (B * N) * ((d + 1) * ((1 + (1 + K)) ^ d * ((d * (1 + K) + 1) ^ d * Λ))) / c * ·),
    ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds, η, η0,
    fun P _ X H h g k D t big am (cg : Cvx g) (ck : Cvx k) (top : Cvx _) le near few small norm Y E m r m0 r0 fine mod bound => ?_⟩
  have ch : Cvx h := am.nef; have e0 : 0 ≤ (k - g).1 := sub_nonneg.2 le
  have am₁ : IsAmple (Y.flat.all.rich H) (h + g) := Robustness.Covers.ample_of am one_pos cg.congr _
  have step : Low h (k - g) (1 + K) (h + g) (h + g + (k - g)) := ⟨ch.add cg, ⟨(ch.add ck).congr, top.congr⟩, le_add_of_nonneg_right e0,
    add_le_add le_rfl (le_smul_of_one_le_left e0 (by linarith))⟩
  obtain ⟨_, pos, M, p, epi, vol, s⟩ := shadow (h := h) am₁ big am (Robustness.Covers.ample_of am one_pos ck.congr _) step (near.mono (le_of_eq (by push_cast; abel))) m0 fine mod
  have new {x v} (p : 0 ≤ x) (y : InConvexWindow x h v) : InConvexWindow x (h + g) v := ⟨y.1, (y.2.add (cg.smul p)).congr⟩
  have wide {x v} (p : 0 ≤ x) (y : In x h v) : In x (h + g) v := ⟨(y.1.add (cg.smul p)).congr, (y.2.add (cg.smul p)).congr⟩
  have ray {n : ℕ} (l : n ≤ A + d + 1 + N) := (step.nsmul n).mono ch e0 (K := (A + d + 1 + N) * (1 + K)) (by gcongr; exact mod_cast l)
  obtain ⟨Q, F, good, chi, thick, below, tracks, W, Z, i, u, v, span⟩ := round (𝔸 := am₁.axes) (Free.sheaf Y pos H) _ p epi big am₁ ch few
    (fun z i => (small z i).imp_right (.imp fun _ => .imp_right fun y => wide (by positivity) (In.mono y ch (by gcongr))))
    fun z i n l => s.kill (ray (by omega)) i (small _ i).1 (In.mono (small.dom i) ch (inv_le_one_of_one_le₀ (by linarith)))
  simp only [IsAmple.axes_h, Nat.cast_one, one_smul, zero_smul, add_zero] at good chi below
  have serves {x a b} (low : Low h (k - g) (x * (1 + K)) a b) (win : InConvexWindow x (h + g) a) (l : x ≤ A + d + 1) : Tame.Serves (Y.flat.all.rich H) am₁.axes M (A + d + 1) N (δ * m) a :=
    ⟨win.1, (win.mono step.1 l).2.nef (by rw [IsAmple.axes_h]; module), fun n le => ⟨succ_nsmul' am₁.axes.h n ▸ s.flaw_le (ray (by omega)),
      s.flaw_le ((low.add (step.nsmul n)).mono ch e0 (by grw [← add_mul, l, le]))⟩⟩
  have multiple {h : Deg H} (c : Cvx h) (n : ℕ) : InConvexWindow n h (n • h) := Nat.cast_smul_eq_nsmul ℝ n h ▸ .self c n.cast_nonneg
  have old {x a} (p : 0 ≤ x) (y : InConvexWindow x h a) : Low h (k - g) (x * (1 + K)) a a := (Low.refl y e0 p).mono ch e0 (by nlinarith only [p, K0])
  have row {n} (l : n ≤ d) := serves (step.nsmul n) (multiple step.1 n) (by norm_cast; omega)
  have size : size (h + g) Q ≤ (d + 1) * (C + 1) * m := (size_eq_sum ..).trans_le <| (Finset.sum_le_card_nsmul _ _ ((C + 1) * m) fun n l => by
    replace l := Finset.mem_range_succ_iff.1 l
    have := (tracks (row l)).1
    grw [← le_abs_self, irreg] at this
    linarith only [this, s.len_le (ray (n := n) (by omega)), mul_le_mul_of_nonneg_right l₁.le m0.le]).trans_eq (by simp [mul_assoc])
  have close : |value t E - value t Q| ≤ ε * m := by
    obtain ⟨σ, k⟩ := worth (l := ⟨⟨Y.flat.all.rich H, ⟨Y.flat.Cᵐᵒᵖ⟩⟩, moves _ H, h, am, injective _ H, ∅, ∅⟩) (t := value (Y := Y.flat) t) rfl ⟨nofun, nofun⟩
      (fun _ _ _ e _ _ _ => (congrArg t (funext fun a => GenericFibreTheory.Test.additive_chi a e)).trans (map_add ..)) zero_le_one
      fun Q q => (norm ((isThick_iff (Y := Y.flat) (h := h) am).2 q.1)).trans (one_mul _).ge
    obtain ⟨R, _, _, _, f, g, u', v', thick', same, iso⟩ := s.span
    replace iso n (l : n ∈ Finset.Icc 1 A) := iso ((multiple ch n).mono ch (by grw [(Finset.mem_Icc.1 l).2, ← K0]; linarith [N.cast_nonneg (α := ℝ)]))
    replace span n (l : n ∈ Finset.Icc 1 A) : isoError (i.app (n • h)) ≤ 0 ∧ isoError (u.app (n • h)) ≤ N * (δ * m) ∧ isoError (v.app (n • h)) ≤ N * (δ * m) ∧ irreg Q (n • h) ≤ N * (δ * m) := by
      have := span (serves (old n.cast_nonneg (multiple ch n)) (new n.cast_nonneg (multiple ch n)) (by grw [(Finset.mem_Icc.1 l).2]; linarith))
      and_intros <;> linarith only [this, isoError_nonneg (u.app (n • h)), isoError_nonneg (v.app (n • h)), irreg_nonneg Q (n • h)]
    rw [value, ← same, ← value, abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right l₂.le m0.le, abs_le.1 (k.near f (iso · · |>.1)), abs_le.1 (k.near g (iso · · |>.2.1)), abs_le.1 (k.near u' (iso · · |>.2.2.1)),
      abs_le.1 (k.near v' (iso · · |>.2.2.2.1)), abs_le.1 (k.rows ⟨(isThick_iff (Y := Y.flat) (h := h) am).1 thick', nofun, nofun⟩ (iso · · |>.2.2.2.2.le)),
      abs_le.1 (k.near i (span · · |>.1)), abs_le.1 (k.near u (span · · |>.2.1)), abs_le.1 (k.near v (span · · |>.2.2.1)),
      abs_le.1 (k.rows ⟨(isThick_iff (Y := Y.flat) (h := h) am).1 thick, nofun, nofun⟩ (span · · |>.2.2.2))]
  suffices ∀ i, |value t (F i)| ≤ r by
    grw [← sub_le_iff_le_add', ← close, ← abs_sub_abs_le_abs_sub, sub_le_sub_iff_left, value, show Q.obj.chi = ∑ i, w i • (F i).obj.chi from funext fun a => by simp [chi], map_sum,
      Finset.abs_sum_le_sum_abs, ← total, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by grw [map_smul, smul_eq_mul, abs_mul, ← this i]
  refine fun j => bound (good j).1 ⟨by grw [(good j).2.size, size, ← mul_assoc, first], fun θ i => ?_⟩ ⟨fun θ v i av dom => ?_⟩
  · exact ((good j).2.linear am₁ (by positivity) below (free_le Y pos ch step (by positivity)) i).trans_eq (by rw [vol]; field_simp)
  have θ0 := i.1; have := thin_nonneg (injective Y H) h v E
  have win : InConvexWindow θ h v := ⟨av.nef, dom.2⟩
  have half : InConvexWindow θ h ((2⁻¹ : ℝ) • v) := (win.smul (by norm_num)).mono ch (by linarith)
  have main : thin (injective Y.flat H) (h + g) ((2⁻¹ : ℝ) • v) Q ≤ Tame.nearRegularLossBoundCost d 0 * (C * (thin (injective Y H) h v E + θ * m) + (4 * N + 1) * (δ * m) + θ * Transport.size (h + g) Q) :=
    have := size_nonneg (h + g) Q
    thin_le_units (by positivity) fun x mx ux => (loss_eq_sum ..).ge.trans <| Tame.loss_le_rows (X := Q) (s := Y.flat.all.of ((2⁻¹ : ℝ) • v) x) (K := 0) (x := C * (thin (injective Y H) h v E + θ * m) + (4 * N + 1) * (δ * m)) (a := 0) am₁ i (new θ0 half).dom (.zero (by simp)) fun n l => by
      have next := serves (add_mul (n : ℝ) θ _ ▸ (step.nsmul n).add (old θ0 half)) ((multiple step.1 n).add (new θ0 half)) (by grw [l, i.2]; linarith)
      have a := (tracks (row l)).1; have b := (tracks next).1
      grw [← abs_nonneg] at a b
      rw [add_zero, add_zero]; linarith only [a, b, (tracks (row l)).2 _ (Y.flat.all.of ((2⁻¹ : ℝ) • v) x) next, s.miss_le (ray (n := n) (by omega)) i av win mx ux]
  grw [(good j).2.thin i (win.1.smul (inv_pos.2 c0).le) (sub_smul (2⁻¹ : ℝ) c⁻¹ v ▸ av.smul (sub_pos.2 (by gcongr; linarith))) (new θ0 half).dom, main, size, ← second, ← l₃.le]
  rw [← sub_nonneg]; ring_nf; positivity

theorem exists_widens (K0 : 0 ≤ K) : ∃ c ≥ 1, Widens d K c := by
  obtain ⟨L, a, a1, main⟩ := exists_widensFrom d K0
  obtain ⟨b, longer, b1⟩ := ((exists_longer d L).and (eventually_ge_atTop 1)).exists
  have la : a ≤ 2 * (a * b) := by nlinarith
  refine ⟨2 * (a * b), by linarith, fun ω lim ε ε0 => ?_⟩
  obtain ⟨ϖ, lim', η, η0, main⟩ := main (tendsto_next (d := d) lim) (ε / b / b) (by positivity)
  refine ⟨(ϖ · / 2), by simpa using lim'.div_const 2, η, η0, fun P _ X H h g k D t big am cg ck top le near few small norm Y E m r m0 r0 fine mod bound => ?_⟩
  refine (longer (E := E) (h := h) (r := a * r + ε / b / b * (b * m)) big am (Tame.small_mono (Y := X.self) small am.nef (by gcongr; nlinarith)) fine (by positivity) fun F fine traces => ?_).trans
    (by rw [mul_add, show b * (ε / b / b * (b * m)) = ε * m by field_simp]; linarith [show 0 ≤ a * b * r by positivity])
  have firm := HasModulus₂.traces (v := h) (b := 1) am ⟨m0, mod.size, mod.thin⟩ traces (isUnder_self am) (by positivity) one_pos (by simp) (by simp)
  refine main big am cg ck top le near few (Tame.small_mono small am.nef (by gcongr)) norm (by positivity) r0 fine
    ⟨by simpa using firm.small, by simpa using! firm.thin⟩ fun _ G fine new wider => bound fine ⟨new.size.trans (by nlinarith [show 0 ≤ a * b * m by positivity]),
      fun x i => (new.thin x i).trans_eq (by ring)⟩ ⟨fun θ v i av dom => ?_⟩
  have θ0 := i.1; have := thin_nonneg (injective Y H) h v E
  have less : (2 * b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have win := (InConvexWindow.smul (J := θ) (h := h) (θ := (2 * b)⁻¹) ⟨av.nef, dom.2⟩ (by positivity)).mono am.nef (mul_le_of_le_one_left θ0 less.le)
  obtain ⟨x, x0, c⟩ : ∃ x > (0 : ℝ), Cvx ((1 - (2 * b)⁻¹) • v - x • (convex P).polar H) := av.smul (sub_pos.2 less)
  grw [show (2 * (a * b))⁻¹ = a⁻¹ * (2 * b)⁻¹ by ring, mul_smul, wider.thin (v := (2 * b)⁻¹ • v) i (av.smul (by positivity)) win.dom, traces.thin (g := v) i x0 win.1 (Cvx.congr c) dom, mod.size,
    show ε / b / b * (b * m) ≤ ε * m by field_simp; exact b1]
  linarith [show 0 ≤ a * b * thin (injective Y H) h v E by positivity]

end FormsAsCovers.Summit.Far.Long.Wider
