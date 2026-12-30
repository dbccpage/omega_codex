import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.HodgeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SlowerModelLevels

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit Filter Topology Set
open FormsAsCovers.Summit.Transport (cost cost_twist_constant_pos AreSmall IsAmple Dom)
open Summit.Diagonal (IsLarge)
open Covers (Cvx)
open scoped Pointwise
open Join (height height_pos le_height deep_congr settles_div)
open SquareSetting.Data (nonneg bases_smul cone_of_bases tendsto_deep)

variable {P I : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex}

theorem Data.not_large {Z} (comes : D.footed.Comes Z) : ¬IsLarge Z := fun ⟨k, k0, l⟩ => by
  obtain ⟨y, le, y0⟩ := ((SquareSetting.Data.eventually_le D.size_mem comes).and (eventually_gt_atTop 0)).exists
  have cv := D.footed.comes_size.convex
  have big : X.IsBig D.footed.size := IsLarge.isBig ⟨k * y, by positivity, l.trans (by rw [mul_smul]; gcongr)⟩ cv le_rfl
  obtain ⟨C, order⟩ := D.orders.1 (A := 0) .zero
  obtain ⟨T, one, far⟩ := ((eventually_ge_atTop 1).and (eventually_gt_atTop (C / X.vol D.footed.size))).exists
  specialize order T one
  have := big.3; have := D.dim.1; have := NeZero.pos (2 * frank n - 2)
  grw [zero_add, X.vol_smul cv (zero_le_one.trans one), ← pow_le_pow_right₀ one (show D.footed.ready.B.e + 1 ≤ d by omega), pow_succ, mul_assoc, mul_comm C] at order
  exact ((div_lt_iff₀ big.3).1 far).not_ge (le_of_mul_le_mul_left order (by positivity))

section
variable (p : PolarisationChoice D H) (S : Robustness.Scale I H)

abbrev fibre : Deg H := (1 - p.κ : ℝ) • (p.Q + p.h) + (1 - p.r : ℝ) • p.R

theorem ample_fibre : IsAmple (D.slow.self.all.rich H) (fibre p) :=
  let ⟨δ, z, (l : IsConvex (p.h - δ • (convex P).polar H).1)⟩ := p.ample
  (IsAmple.smul (show IsAmple (D.slow.self.all.rich H) (p.Q + p.h) from ⟨δ, z, show Cvx (p.Q + p.h - δ • (convex P).polar H) from (p.cQ.add (Cvx.of l)).congr⟩) (sub_pos.2 p.mem.1.2)).add
    (p.cR.smul (by linarith only [p.slack.2]))

abbrev slowLevel (i : I) : Compare.Level D.slow D.footed.pull (fibre p).1 :=
  ⟨H, fibre p, height S i • p.Z, ⟨height S i • p.base.1.choose, Divisors.smul_mem (height_pos S i).le p.base.1.choose_spec.1⟩, S.𝒵 i, rfl,
    (congrArg (height S i • ·) p.base.1.choose_spec.2).symm.trans (D.footed.map.isPull.linear.map_smul ..).symm, (ample_fibre p).nef, ⟨p.big.1, p.big.2, p.big.3⟩, (ample_fibre p).add (p.cZ.smul (height_pos S i).le)⟩

variable {p} (large : IsLarge p.h.1)
include large

theorem large_fibre : IsLarge (fibre p).1 :=
  let ⟨a, z, l⟩ := large; have κ := sub_pos.2 p.mem.1.2
  ⟨a / (1 - p.κ), div_pos z κ, l.trans (le_trans (by rw [smul_smul, div_mul_cancel₀ _ κ.ne']) (smul_le_smul_of_nonneg_left (b₁ := (1 - p.κ : ℝ) • p.h.1)
    (le_add_of_le_of_nonneg (smul_le_smul_of_nonneg_left (le_add_of_nonneg_left fun x => c.Θ.Q_nonneg _ _ (D.pr x)) κ.le) (smul_nonneg (by linarith only [p.slack.2]) p.R0)) (div_pos z κ).le))⟩

theorem row_injective (i) : Function.Injective (slowLevel p S i).row := fun a b e => by
  obtain ⟨k, k0, l⟩ := large_fibre large
  have z := height_pos S i
  replace e x : (a.1 - b.1) * (fibre p).1 x = (b.2 - a.2) * height S i * p.Z.1 x := by
    have k : a.1 * (fibre p).1 x + a.2 * (height S i * p.Z.1 x) = b.1 * (fibre p).1 x + b.2 * (height S i * p.Z.1 x) := congrFun (congrArg Subtype.val e) x
    linear_combination k
  have first : a.1 = b.1 := by
    by_contra ne
    obtain ⟨y, y0, le⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (k * ((b.2 - a.2) * height S i / (a.1 - b.1))))).exists
    exact D.not_large p.base.1 ⟨y, y0, fun x => (l x).trans (le_of_eq_of_le (by
      have := sub_ne_zero.2 ne; change k * _ = _; field_simp; linear_combination e x) (mul_le_mul_of_nonneg_right le (nonneg p.base x)))⟩
  obtain ⟨⟨q⟩, y, y0, le⟩ := And.intro (Divisors.nonempty D.footed.Q) p.base.2
  obtain ⟨x, same⟩ := D.footed.onto q
  have pos : 0 < p.Z.1 x := pos_of_mul_pos_right ((majorant_pos q).trans_le ((same _).ge.trans (le x))) y0.le
  exact Prod.ext first (Eq.symm (by simpa [first, z.ne', pos.ne', sub_eq_zero] using e x))

def slowFrame : Join.Frame D.footed.map (slowLevel p S) :=
  have up := (large_fibre large).nonneg; have base i := bases_smul p.base (height_pos S i)
  { proper i := ⟨up, ⟨nonneg (base i), (base i).1.convex⟩, row_injective S large i,
      let ⟨t, l, z⟩ := (((large_fibre large).eventually_le H.2).and (eventually_gt_atTop 0)).exists
      ⟨t⁻¹, inv_pos.2 z, le_add_of_le_of_nonneg ((inv_smul_le_iff_of_pos z).2 l) (nonneg (base i))⟩⟩
    large := large_fibre large
    B := D.exact
    base := D.isBase fun i => ⟨nonneg (base i), le_add_of_nonneg_left up⟩
    toric i := (slowLevel p S i).base.symm ▸ D.isToric (slowLevel p S i).z.2
    cleared i := (slowLevel p S i).base.symm ▸ D.areCleared (slowLevel p S i).z.2 ((slowLevel p S i).base ▸ base i)
    F := D.outline.shape.rest D.o
    one := (D.outline.shape.rest D.o).one_mem
    turns := D.exists_turns }
end

set_option maxHeartbeats 1600000 in
variable (D) in
theorem exists_settles (o : ℕ) {a : ℝ} (a0 : 0 < a) : ∀ᶠ B : ℝ in atTop, ∀ᶠ ε₀ : ℝ in 𝓝[>] 0, ∀ {I : Type} {H} (p : PolarisationChoice D H) (S : Robustness.Scale I H) (z : I → Deg H), IsLarge (fibre p).1 →
    D.footed.IsInner p.Z → (∀ i, S.𝒵 i = {(z i).1}) → (∀ᶠ i in S.l, AreSmall D.slow.self (S.𝒵 i) ((ε₀ * S.N i) • p.Z) ∧ (ε₀ * S.N i) • p.Z.1 - z i ∈ D.footed.map.base.cone) →
      D.IsFinite S p.Z → Transport.Deep D.slow S.l S.t S.𝒵 (fun i => fibre p + S.N i • p.Z) a →
        Transport.Deep D.slow S.l (B⁻¹ • S.t) S.𝒵 (fun i => fibre p + height S i • p.Z) 1 ∧ ∀ ε ≥ 0, Compare.HasNearQuotientTests D.footed.map S.l (slowLevel p S) (B⁻¹ • S.t) o 1 ε := by
  obtain ⟨N, w, K, N0, footed⟩ := Diagonal.exists_footed d
  obtain ⟨C, C0, settles⟩ := Robustness.Exact.exists_settles d o w
  obtain ⟨x, x0, settles, x1⟩ := (settles.and (eventually_le_nhds one_pos)).exists_gt
  obtain ⟨f, frames⟩ := (Transport.Frame.exists_rounds d (2 / x)).exists
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d (2 / x); have f1 := frames.1
  obtain ⟨b, b0, eb⟩ : ∃ b > 0, f * cost d (2 / x) * (1 * cost d 1 * a) = b := ⟨_, by positivity, rfl⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (cost d 1 * b), eventually_ge_atTop (C * (|K| * b))] with B B0 l₁ l₂
  filter_upwards [Ioc_mem_nhdsGT (show 0 < f⁻¹ * (x / 2) by positivity), Ioc_mem_nhdsGT (show 0 < (N : ℝ)⁻¹ * (x / 2) by positivity)]
    with ε ⟨ε0, e₂⟩ ⟨_, e₃⟩ I H p S z wide inner single good finite deep
  have am := (ample_fibre p); have cU : Cvx (fibre p) := am.nef; have big : D.slow.IsBig H := ⟨p.big.1, p.big.2, p.big.3⟩
  have small {u v : ℝ} {ν : I → ℝ} (a : 0 ≤ u) (b : 0 ≤ v) (le : ∀ i, 0 ≤ S.N i → ε * S.N i ≤ u * v * ν i) : ∀ᶠ i in S.l, AreSmall D.slow.self (S.𝒵 i) (u • v • (fibre p + ν i • p.Z)) :=
    (good.and (S.top.eventually_ge_atTop 0)).mono fun i k g m => (k.1.1 g m).imp_right (.imp fun _ => .imp_right fun dom =>
      dom.mono (show Cvx (u • v • (fibre p + ν i • p.Z) - (ε * S.N i) • p.Z) from ((cU.smul (mul_nonneg a b)).add (p.cZ.smul (sub_nonneg.2 (le i k.2)))).congr))
  have below {u} (z : 0 ≤ u) (l : ε ≤ u * (x / 2)) i (_ : 0 ≤ S.N i) : ε * S.N i ≤ u * x * height S i := by grw [l, le_height]; linarith only
  replace deep : Transport.Deep D.slow S.l S.t S.𝒵 (fun i => x • (fibre p + height S i • p.Z)) b := by
    have long := Fine.deep_more (h' := fun i => (2 / x) • x • (fibre p + height S i • p.Z)) deep
      ((S.top.eventually_ge_atTop 0).mono fun i z => ⟨cU.add (p.cZ.smul z), by
        rw [smul_smul (2 / x), div_mul_cancel₀ _ x0.ne']; exact (cU.add (p.cZ.smul (sub_nonneg.2 (le_height S i)))).congr⟩) (by positivity) one_pos le_rfl
    rw [one_smul] at long
    have same : ∀ᶠ i in S.l, {g ∈ S.𝒵 i | AreSmall D.slow.self (S.𝒵 i) (f⁻¹ • x • (fibre p + height S i • p.Z))} = S.𝒵 i :=
      (small (by positivity) x0.le (below (by positivity) e₂)).mono fun _ k => sep_eq_self_iff_mem_true.2 fun _ _ => k
    exact eb ▸ deep_congr (Far.Short.deep_shorter (deep_congr long (same.mono fun _ e => ⟨e.symm, rfl⟩)) ((one_le_div x0).2 (x1.trans one_le_two)) frames (fun _ => big)
      (fun i => (slowLevel p S i).ample.smul x0) (fun _ g m => m.2 g m.1) (by positivity)) (same.mono fun _ e => ⟨e, rfl⟩)
  refine ⟨Fine.deep_more deep (.of_forall fun i => have k := cU.add (p.cZ.smul (height_pos S i).le); ⟨k.smul x0.le, (k.smul (sub_nonneg.2 x1)).congr⟩) b0.le (inv_pos.2 B0)
    (by rwa [mul_assoc, inv_mul_le_one₀ B0]), fun _ => settles_div ?_ B0 l₂⟩
  rw [← mul_zero (C * (|K| * b))]
  refine settles x0 D.grounds.inscribes (wide.isBig cU le_rfl) wide (.of_forall fun i => D.hasVertices _ (bases_smul p.base (height_pos S i)) (inner.smul (height_pos S i).le)) (by positivity) le_rfl ?_
  have grows i : x / 2 * S.N i ≤ x * height S i := by grw [le_height]; linarith only
  have main := footed D.footed (V := fun i => Robustness.Exact.scaled D.footed.map x0 (slowLevel p S i)) (g := fun i (_ : Unit) => z i) (t := S.t) (l := S.l) (𝓜 := (𝓝 1 ⊓ 𝓟 (D.footed.labels univ)).map D.turns) (a := b)
    (E := fun i => ⟨(x * height S i) • p.Z.1, cone_of_bases (bases_smul p.base (mul_pos x0 (height_pos S i)))⟩)
  have large : IsLarge (x • (fibre p).1) := let ⟨t, z, l⟩ := wide; ⟨t / x, div_pos z x0, by rwa [smul_smul, div_mul_cancel₀ _ x0.ne']⟩
  specialize main large (tendsto_deep p.base (tendsto_atTop_mono grows (S.top.const_mul_atTop (half_pos x0))) fun _ => rfl) (by
      filter_upwards [good, S.top.eventually_ge_atTop 0] with i k pos
      have m : (z i).1 ∈ S.𝒵 i := (single i).symm ▸ rfl
      obtain ⟨up, g, e, dom⟩ := k.1 _ m
      obtain rfl := Subtype.ext e
      have le := below (by positivity) e₃ i pos
      rw [mul_assoc] at le
      replace dom := dom.of_le p.cZ le
      rw [mul_smul] at dom
      refine ⟨(mul_smul ..).symm, by simpa using single i, fun _ => ⟨up, ?_, dom⟩⟩
      have := height_pos S i
      convert add_mem k.2 (D.footed.map.base.cone.smul_mem (sub_nonneg.2 (le.trans (mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 N0))))) (cone_of_bases p.base)) using 1
      module)
    (by simpa only [mul_smul] using! finite (am.smul x0) large (half_pos x0) (.of_forall grows)) (fun _ m => mem_inf_principal.1 m)
    b0 (deep_congr deep (.of_forall fun _ => ⟨rfl, smul_add ..⟩))
  intro κ l s lim Y E η m R pos smooth akin size
  exact (main lim pos smooth akin size).mono fun _ l => l.trans (by rw [zero_mul, add_zero]; gcongr; exact le_abs_self K)

set_option maxHeartbeats 800000 in
variable (D) in
theorem exists_settled (slack m a : ℝ) (o : ℕ) : ∀ᶠ B : ℝ in atTop, ∀ᶠ ε₀ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ H in Summit.Fibres.polars P, ∀ ⦃h : Deg H⦄, IsLarge h.1 → h.1 ≤ m • majorant →
    ∀ y > (0 : ℝ), ∀ᶠ Δ in 𝓝[>] 0, ∀ p : PolarisationChoice D H, p.j = j → (p.κ : ℝ) ≤ 1 / 2 → p.h = y • h → D.footed.IsInner p.Z → ∀ ⦃I : Type⦄ (S : Robustness.Scale I H) ⦃β⦄,
      (D.slowFactor slack).IsGood S h p.Z β a Δ ε₀ → D.IsFinite S p.Z → ∀ z : I → Deg H, (∀ i, S.𝒵 i = {(z i).1}) →
        Transport.Deep D.slow S.l (B⁻¹ • S.t) S.𝒵 (fun i => fibre p + height S i • p.Z) 1 ∧ ∀ ε ≥ 0, Compare.HasNearQuotientTests D.footed.map S.l (slowLevel p S) (B⁻¹ • S.t) o 1 ε := by
  obtain ⟨A, A0, A', β, near, has⟩ := D.exists_has (m := max 1 m) D.toSlow (D.slowFactor slack) (fun _ => And.intro) (by positivity) one_half_pos
  have one : 1 ∈ β := (le_inf (tendsto_iff_comap.1 (by simpa using tendsto_pure_nhds (fun g : FormsAsCovers.Cover.Model.Special n => resGL n g.toGL) 1)) (by simp) : pure 1 ≤ D.small) near
  have c₁ := cost_twist_constant_pos d 1
  filter_upwards [exists_settles D o (a := A * (2 * (cost d 1 * max 1 a) + 1)) (by positivity)] with B settles
  have c₂ := inv_pos.2 (one_pos.trans_le (Hecke.one_le_supportFrameCostConst (d := d)))
  filter_upwards [settles, Ioc_mem_nhdsGT c₂] with ε settles ⟨ε0, small⟩
  filter_upwards [has] with j has
  filter_upwards [has] with H has h large top y y0
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul (|A' (y / 2)| * 2)).tendsto' 0 0 (mul_zero _)).eventually_le_const one_pos)]
    with Δ (Δ0 : 0 < Δ) (tiny : _ ≤ _) p ej half eh inner I S _ good finite z single
  subst ej
  have wide := large_fibre (p := p) (let ⟨t, z, l⟩ := large; ⟨t / y, div_pos z y0, by rwa [eh, Submodule.coe_smul, smul_smul, div_mul_cancel₀ _ y0.ne']⟩)
  have ch : Cvx p.h := p.ample.nef
  have leans {u v w : ℝ} (a : u ≤ 1 / 2) (b : v ≤ 1 / 2) (e : w ≤ 1 / 2) : Cvx (fibre p - (u • p.Q + v • p.h + w • p.R)) :=
    (((p.cQ.smul (x := 1 - p.κ - u) (by linarith only [a, half])).add (ch.smul (x := 1 - p.κ - v) (by linarith only [b, half]))).add
      (p.cR.smul (x := 1 - p.r - w) (by linarith only [e, p.slack.2]))).congr
  have o := one_half_pos (α := ℝ) |>.le
  refine settles p S z wide inner single ((good.small.and good.few.choose_spec).mono fun i k => ⟨k.1.2, cone_of_bases (k.2.2 _ ((single i).symm ▸ rfl)).1⟩) finite
    (Whole.Data.deep_le (has 1 one 1 one _ (half_pos y0) (S := S) (h := h) (Z := p.Z) (u := fibre p) (a := max 1 a) (z := 0)
      ⟨Whole.Data.deep_le good.own.deep (le_max_right ..), good.own.boundary⟩ (by positivity) Δ0 ⟨p.big.1, p.big.2, p.big.3⟩ ?_ le_rfl
      ⟨large.nonneg, fun v => (top v).trans ?_⟩ p.base ⟨wide.nonneg, ?_, ?_, ?_⟩ ?_).deep (by grw [← mul_assoc _ 2 Δ, tiny]))
  · obtain ⟨δ, z, (l : IsConvex (p.h - δ • (convex P).polar H).1)⟩ := p.ample
    rw [← inv_smul_smul₀ y0.ne' h, ← eh]; exact IsAmple.smul ⟨δ, z, l⟩ (inv_pos.2 y0)
  · simpa [mul_add] using mul_le_mul (le_max_right 1 m) (le_add_of_nonneg_right (majorant_pos (D.turn 1 v)).le) (majorant_pos v).le (by positivity)
  · exact show Cvx (fibre p - (y / 2) • h) from (leans o le_rfl o).congr (by rw [eh]; module)
  · have k : Cvx (fibre p - (1 / 2 : ℝ) • p.Q) := (leans le_rfl o o).congr
    rw [show resGL n (1 : FormsAsCovers.Cover.Model.Special n).toGL • c.Θ.Φ p.j = c.Θ.Φ p.j by simp]; exact k
  · rw [← p.rest]; exact show Cvx (fibre p - (1 / 2 : ℝ) • p.R) from (leans o o le_rfl).congr
  exact (good.small.and (S.top.eventually_ge_atTop 0)).mono fun i k => ⟨k.1.1, fun g m => (k.1.2 g m).imp_right (.imp fun _ => .imp_right fun dom =>
    dom.mono (show Cvx ((Hecke.supportFrameCostConst d)⁻¹ • (fibre p + S.N i • p.Z) - (ε * S.N i) • p.Z) from
      (((Cvx.of (a := fibre p) (ample_fibre p).nef).smul c₂.le).add (p.cZ.smul (mul_nonneg (sub_nonneg.2 small) k.2))).congr))⟩

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
