import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.LevelClasses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.DirectImageBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.CornerRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.Saturation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.CornerBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointClass

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Global
open RamanujanBound Filter Topology Transport _root_.FormsAsCovers.Summit.Far.Line
open Scales (Band LinePolynomialData IsThickOnMajorant)
open Grand.Limit (Divisors IsConvex)
open Fibres (polars)

local macro "at_place" : tactic => `(tactic| simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul])

variable {P₀ P ι J : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] [Fintype ι] [DecidableEq ι] {d₀ d r : ℕ} [NeZero d₀] [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d}
  {f : Product ι X₀ X} [f.IsPerfect] {H₀ : (convex P₀).Convex} {H h : (convex P).Convex} {b : Band P} {k : List (LinePolynomialData d b)} {u v Z D : P → ℝ} {κ : J → P → ℝ} {R : ℝ} (z : Sizes d₀ d (Fintype.card ι))

theorem mem_deg (c : IsConvex u) (m : v ∈ Deg H) (le : IsConvex (v - u)) : u ∈ Deg H :=
  have cv : IsConvex v := (le.add c).congr (by simp)
  Fibres.deg_le (H := ⟨v, cv⟩) m ⟨1, by simpa only [one_smul] using ⟨cv.add c, le⟩⟩

theorem middle_stretch (r p) : middle f (f.stretch r p) = middle f p := by rw [middle, f.fst_stretch]

theorem stretch_middle (r p) : f.stretch r (middle f p) = middle f p := by simp only [Product.stretch, f.fst_pair, f.υ_pair, Pi.zero_apply, mul_zero]; rfl

theorem killer_mem {m : ℤ} (eq : v = u ∘ f.stretch (2 ^ (-m))) (pos : 0 ≤ u) (le : u ≤ u ∘ middle f) : v ∈ Set.Icc 0 (v ∘ middle f) ∧ v ∘ f.stretch (2 ^ m) = u :=
  eq ▸ ⟨⟨fun p => pos (f.stretch _ p), fun p => (le _).trans_eq (congrArg u ((middle_stretch ..).trans (stretch_middle ..).symm))⟩,
    funext fun p => congrArg u (by rw [f.stretch_stretch, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, f.stretch_one])⟩

theorem IsStable.alike (s : IsStable f H) (big : X.IsBig h.1) (left : H.1 ∈ Deg h) (right : h.1 ∈ Deg H) : IsStable f h :=
  ⟨big, Fibres.deg_le left (Fibres.deg_le (H := ⟨_, convex_middle f H.2⟩) s.middle (right.imp fun _ => .imp (convex_middle f) (convex_middle f))), fun m => Fibres.deg_le left (s.deg m ⟨_, right⟩).2⟩

namespace Walls
variable (W : Walls f k) {g : Levels f.lines H₀ H}

variable (R r Z D g) in
structure Affords : Prop where
  stable : IsStable f H
  large : Diagonal.IsLarge H.1
  mem : Z ∈ Deg H ∧ 0 ≤ Z
  extra : IsConvex D ∧ 0 ≤ D ∧ D ≤ D ∘ middle f + tips f
  ray : IsConvex (R • g.h.1 ∘ middle f - (2 : ℝ) • W.U.1)
  test : IsConvex (R • H.1 - (b.U + W.S)) ∧ IsConvex (R • Z - (b.Z + (r : ℝ) • b.z))
  fixed : IsConvex (H.1 - ((2 : ℝ) • g.h.1 ∘ middle f + R⁻¹ • (W.S + W.S ∘ middle f)))
  scale : letI E := R⁻¹ • W.Z + D; IsConvex (Z - (tips f + (E + E ∘ middle f)))

variable (R D g κ) in
structure IsLow (n m : ℕ) (L : Levels f.lines H₀ H) : Prop where
  late : L.Late z n
  kill : ∃ y : J → Deg H, (∀ i, (y i).1 = κ i ∘ f.stretch (2 ^ (-m : ℤ))) ∧ L.kill = .range ((X.self.all.cox H).form <| y ·)
  narrow : ∀ y ∈ L.kill, Dom (X.self.all.rich H) (((2 * (z.N + z.L) : ℕ) : ℝ)⁻¹ • L.h) y.g
  ray : L.h.1 ∘ middle f = (g.h.1 + (R⁻¹ • W.S + (2 ^ m : ℝ) • (R⁻¹ • W.Z + D))) ∘ middle f
  big : IsConvex (R • L.h.1 - (W.U.1 + W.round (2 ^ m)))

include W in
theorem under_stretch {j} (under : b.Under j 2⁻¹ u (Scales.lines k)) (m : ℕ) : b.Under j ((2 ^ m : ℕ) / 2) (u ∘ f.stretch (2 ^ (-m : ℤ))) (Scales.lines k) := by
  refine ⟨convex_stretch f under.1 _, fun p l => ?_⟩
  obtain ⟨⟨x, y⟩, r, -, each, -⟩ := And.intro (under.2 l) W.lines
  simp only [W.old] at x y
  refine ⟨x, fun υ mem => ?_⟩
  specialize y υ mem
  obtain ⟨x, mem, rfl⟩ := mem
  obtain ⟨i, e⟩ := each x mem
  simpa [← e, div_eq_mul_inv, mul_assoc, mul_left_comm r, inv_mul_lt_iff₀] using y

variable {W}

set_option maxHeartbeats 1600000 in
theorem Affords.exists_low (h : W.Affords r Z D R g) (R1 : 1 ≤ R) {M : ℝ} {n : ℕ} (M0 : 0 ≤ M) (late : M + 2 ≤ 2 ^ n) (m n' : ℕ)
    (near : ∀ p, |W.round (2 ^ m) p - (W.S (middle f p) + (2 ^ m : ℕ) * W.Z (middle f p))| ≤ M * tips f p) {K : ℕ} (wide : 2 * (z.N + z.L) ≤ K)
    (small : ∀ i, (convex P).Dominates ((K : ℝ)⁻¹ • (2 ^ m : ℝ) • D) (κ i)) : ∃ L p, W.IsLow D κ R z g n m L ∧ (h.stable.deg m p).1 = H.1 + (4 ^ n' * 2 ^ m : ℝ) • Z ∧
      IsAmple (X.self.all.rich H) p ∧ 0 ≤ p.1 ∧ (∀ a : Deg H, ∃ c : ℝ, a.1 ≤ c • p.1) ∧ Dom (X.self.all.rich H) (((2 : ℕ) : ℝ) • p) (L.wide n') ∧
        ∀ y ∈ L.kill, Dom (X.self.all.rich H) ((K : ℝ)⁻¹ • p) y.g := by
  have s := h.stable; have R0 := one_pos.trans_le R1; have inv := (inv_pos.2 R0).le; have w0 : (0 : ℝ) ≤ 2 ^ m := by simp
  have cE := (W.nef.2.const_mul inv).add h.extra.1; have cM := convex_middle f cE; have cg := convex_middle f (u := g.h.1) g.ample.nef
  have cZ : IsConvex Z := (h.scale.add ((convex_tips f).add (cE.add cM))).congr fun _ => sub_add_cancel ..
  have rest : IsConvex (Z - D) := (h.scale.add (((convex_tips f).add (W.nef.2.const_mul inv)).add cM)).congr fun _ => by at_place; ring
  have mF : R⁻¹ • W.S + (2 ^ m : ℝ) • (R⁻¹ • W.Z + D) ∈ Deg H :=
    add_mem (Submodule.smul_mem _ _ (mem_deg W.nef.1 (R • (convex P).polar H).2 ((h.test.1.add b.convex.1).congr fun p => show _ = R * H.1 p - W.S p by at_place; ring)))
      (Submodule.smul_mem _ _ (mem_deg cE h.mem.1 ((h.scale.add ((convex_tips f).add cM)).congr fun _ => by at_place; ring)))
  have mD := Submodule.smul_mem _ (2 ^ m : ℝ) (mem_deg h.extra.1 h.mem.1 rest)
  have large (a : Deg H) : ∃ c ≥ (0 : ℝ), a.1 ≤ c • (s.deg (-m) ((convex P).polar H)).1 := (Subquotient₃.exists_above h.large (s.deg m a)).imp fun _ => .imp_right fun l p =>
    (congrFun (congrArg Subtype.val (s.deg_deg (add_neg_cancel (m : ℤ)) a)) p).ge.trans (l _)
  obtain ⟨σ, eσ⟩ : ∃ σ, f.stretch (2 ^ (-m : ℤ)) = σ := ⟨_, rfl⟩
  have back {u} (c : IsConvex u) : IsConvex (u ∘ σ) := eσ ▸ convex_stretch f c _
  have val (a : Deg H) : (s.deg (-m) a).1 = a.1 ∘ σ := eσ ▸ rfl
  have mid p : middle f (σ p) = middle f p := eσ ▸ middle_stretch ..
  have fix p : σ (middle f p) = middle f p := eσ ▸ stretch_middle ..
  have tip p : tips f p = 2 ^ m * tips f (σ p) := by simp [← eσ, tips_stretch]
  have round p : W.round (2 ^ m) p = W.S (σ p) + 2 ^ m * W.Z (σ p) := by simp [← eσ, Walls.round]
  let y i := s.deg (-m) ⟨κ i, Fibres.deg_le (H := ⟨_, h.extra.1.const_mul w0⟩) mD ⟨_, small i⟩⟩
  have narrow {q : Deg H} (c : IsConvex (q.1 - (2 ^ m : ℝ) • D ∘ σ)) (i) : Dom (X.self.all.rich H) ((K : ℝ)⁻¹ • q) (y i) :=
    have c := c.const_mul (inv_nonneg.2 K.cast_nonneg)
    ⟨(c.add (back (small i).1)).congr fun p => show _ = (K : ℝ)⁻¹ * q.1 p + (y i).1 p by rw [val]; at_place; ring,
      (c.add (back (small i).2)).congr fun p => show _ = (K : ℝ)⁻¹ * q.1 p - (y i).1 p by rw [val]; at_place; ring⟩
  have cF := back ((W.nef.1.const_mul inv).add (cE.const_mul w0)); have am := s.ample (IsAmple.polar (A := X.self.all.rich H)) (-m)
  obtain ⟨L, kill, ray, slope, above, below, -⟩ := Global.exists_low g (F := s.deg (-m) ⟨_, mF⟩) (cF.congr (congrFun (val ⟨_, mF⟩).symm))
    (fun p => add_nonneg (smul_nonneg inv W.nonneg.1) (smul_nonneg w0 (add_nonneg (smul_nonneg inv W.nonneg.2) h.extra.2.1)) (f.stretch _ p)) am (fun p => s.big.2 (f.stretch _ p))
    ((large _).imp fun _ => And.right) (.range ((X.self.all.cox H).form <| y ·))
  replace ray p : L.h.1 (middle f p) = (g.h.1 + (R⁻¹ • W.S + (2 ^ m : ℝ) • (R⁻¹ • W.Z + D))) (middle f p) :=
    (congrFun (congrArg Subtype.val ray) (f.fst p)).trans (congrArg (g.h.1 _ + ·) ((congrFun (val _) (middle f p)).trans (congrArg _ (fix p))))
  replace above : IsConvex (L.h.1 - ((2⁻¹ : ℝ) • g.h.1 ∘ middle f + (R⁻¹ • W.S + (2 ^ m : ℝ) • (R⁻¹ • W.Z + D)) ∘ σ)) := eσ ▸ above
  replace below : IsConvex (H.1 ∘ σ + g.h.1 ∘ middle f + (R⁻¹ • W.S + (2 ^ m : ℝ) • (R⁻¹ • W.Z + D)) ∘ σ - L.h.1) := eσ ▸ below
  have extra {j : ℕ} (mem : j ∈ Set.Ioc 0 K) : ∀ y ∈ L.kill, Dom (X.self.all.rich H) ((j : ℝ)⁻¹ • L.h) y.g := kill ▸ Set.forall_mem_range.2 fun i =>
    (narrow (((above.add (back ((W.nef.1.add (W.nef.2.const_mul w0)).const_mul inv))).add (cg.const_mul (c := 2⁻¹) (by simp))).congr fun _ => by at_place; ring) i).of_le L.ample.nef
      (inv_anti₀ (Nat.cast_pos.2 mem.1) (Nat.cast_le.2 mem.2))
  have := z.pos
  have N0 : (0 : ℝ) ≤ 4 ^ n' * 2 ^ m := by positivity
  have more : (0 : ℝ) ≤ (4 ^ n' - 1) * 2 ^ m := mul_nonneg (sub_nonneg.2 (one_le_pow₀ (by simp))) w0
  obtain ⟨p, ep⟩ : ∃ p, s.deg (-m) ((convex P).polar H + (4 ^ n' * 2 ^ m : ℝ) • ⟨Z, h.mem.1⟩) = p := ⟨_, rfl⟩
  have eq x : p.1 x = H.1 (σ x) + 4 ^ n' * 2 ^ m * Z (σ x) := by rw [← ep, val]; rfl
  have le : (s.deg (-m) ((convex P).polar H)).1 ≤ p.1 := ep ▸ fun x => le_add_of_nonneg_right (mul_nonneg N0 (h.mem.2 _))
  have ample : IsAmple (X.self.all.rich H) p := ep ▸ s.ample ⟨1, one_pos, (cZ.const_mul N0).congr fun x => show _ = H.1 x + _ * Z x - 1 * H.1 x by ring⟩ _
  refine ⟨L, p, ⟨⟨by rintro rfl; linarith, fun e => (slope e).trans ?_, extra ⟨by omega, by omega⟩⟩, ⟨y, fun _ => rfl, kill⟩, extra ⟨by omega, wide⟩,
    funext ray, (((above.add ((back h.extra.1).const_mul w0)).const_mul R0.le).add (h.ray.const_mul (c := 2⁻¹) (by simp))).congr fun _ => ?_⟩,
    by rw [← ep, s.deg_deg (neg_add_cancel _)]; rfl, ample, le_trans (fun x => s.big.2 (f.stretch _ x)) le,
    fun a => (large a).imp fun _ l => l.2.trans (smul_le_smul_of_nonneg_left le l.1),
    .of_nef (L.nef_wide _) ((below.add (back ((h.fixed.add ((h.scale.add cZ).const_mul N0)).add ((cE.add cM).const_mul more)))).congr fun x => ?_),
    kill ▸ Set.forall_mem_range.2 (narrow ((back ((IsConvex.add H.2 (rest.const_mul w0)).add (cZ.const_mul more))).congr fun _ => ?_))⟩
  · have := slope_le g.fits (K := M + 1) (g := s.deg (-m) ⟨_, mF⟩) (cF.congr (congrFun (val ⟨_, mF⟩).symm)) (fun x => by
      have one := mul_le_mul_of_nonneg_left (le_of_abs_le (near x)) inv
      have two : D (σ x) ≤ D (middle f (σ x)) + tips f (σ x) := h.extra.2.2 _
      have three := mul_le_of_le_one_left (mul_nonneg M0 (tips_nonneg f x)) (inv_le_one_of_one_le₀ R1)
      rw [val]; at_place; rw [fix]; rw [mid] at two; rw [round] at one; push_cast at one
      linear_combination one + 2 ^ m * two + three - tip x) e
    linarith only [this, late]
  · at_place; rw [round]; field_simp; ring
  · change _ = (2 : ℕ) * p.1 x - (L.h.1 x + 4 ^ n' * L.fits.ends.1 x + (L.fits.mid (L.pol n')).1 (f.fst x))
    rw [L.mid_pol, ends_eq, eq, show (L.fits.mid L.h).1 (f.fst x) = _ from ray x, tip x]; at_place; simp only [mid]; push_cast; ring
  at_place; rw [eq]; ring

variable (W Z κ) in
def HasBound (N₀ o : ℕ) (c₀ : ℝ) (N : ℕ) (C : ℝ) (K : ℕ) (B ε δ : ℝ) (n m : ℕ) (L : Levels f.lines H₀ H) : Prop :=
  ∀ {I : Type} {h 𝒱} (q : f.lines.Fits H₀ h) {M : SecMod (FormsAsCovers.Bound.Flat.Values.R 𝒱) X h} {g : I → Deg h} {T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h)} {e A μ v t a a'},
  letI S : ℝ := 4 ^ (n + d + 1) * 2 ^ m; letI p := (convex P).polar h
  h.1 = H.1 + S • Z → (∀ a, ∃ i, (g i).1 ≤ S • κ a) → Subquotient₃.IsNearlyRegularOnWindow M g (K + d + 1) e A (fun _ => μ) → Subquotient₃.HasApproximateTest M T o N₀ c₀ e v → e ∈ Set.Icc 0 (δ * μ) → T.IsPlain → T.γ = p → 0 ≤ t → 0 ≤ a →
  (∀ E : (X.self.all.axes h).Mod 𝒱.R, IsThickOnMajorant E → |t * (S ^ Fintype.card ι * Scales.global k h E.obj.chi) - Diagonal.PartialClassEmbedding.value T.t E| ≤ a * size p E) →
  (∀ j ≤ d, ∀ s {U : Ultrafilter (X.self.flat.Fn → X.self.Fn)} (J : Power 𝒱.R U) ⦃Q⦄, ∀ μ' ∈ Set.Icc 0 (C * μ),
    L.IsRounded z n (((M.rows q (offset q p N (4 ^ (n + d + 1) * 2 ^ m) j s)).free L.fits (z.period n)).map J.J) (2 * μ') (ε * μ') Q →
      (4 ^ n) ^ Fintype.card ι * |W.test (2 ^ m) H Q.obj.chi| ≤ a') → |v| ≤ C * ((d + 1) * 2 ^ Fintype.card ι * (t * a') + (a + (t * (B + 1) + 2) * ε) * μ)

end Walls

set_option maxHeartbeats 3200000 in
theorem exists_bound [Nonempty ι] (N₀ o) {c₀} (c0 : 0 ≤ c₀) (least : ℕ := 0) : ∃ N ≥ least, ∃ C > 0,
    ∀ᶠ K in atTop, ∀ {P₀ P : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] {X₀ : Summit.Model P₀ d₀}
    {X : Summit.Model P d} {f : Product ι X₀ X} [f.IsPerfect] {b : Band P} {k : List (LinePolynomialData d b)} (W : Walls f k), ∀ R ≥ 1, ∀ᶠ B in atTop, ∀ ε > 0, ∃ r, ∃ δ > 0, ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      ∀ ⦃J : Type⦄ [Fintype J] [Nonempty J] ⦃Ω : J → P → ℝ⦄, b.Under j 2⁻¹ (Finset.univ.inf' Finset.univ_nonempty Ω) (Scales.lines k) → (∀ i, IsConvex (-Ω i) ∧ Ω i ≤ Ω i ∘ middle f) →
      ∀ᶠ H in polars P, ∀ ⦃H₀⦄ ⦃g : Levels f.lines H₀ H⦄ ⦃Z D⦄ (h : W.Affords r Z D R g), (∀ i, (Ω i)⁺ ∈ Deg ⟨D, h.extra.1⟩) →
        ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ m, ∃ L, W.IsLow D (fun i => (4 ^ (n + d + 1) * 2 ^ m : ℝ) • x • (Ω i)⁺) R z g n m L ∧ W.HasBound Z (fun i => x • (Ω i)⁺) z N₀ o c₀ N C K B ε δ n m L ∧
          ∀ ⦃V : FormsAsCovers.Bound.Flat.Values⦄ ⦃E : (X.self.all.axes H).Mod V.R⦄, Wide.IsKilled L E → |W.value (2 ^ m) E| ≤ L.norm (B * cost d 1) n * size (L.pol n) E := by
  obtain ⟨N, enough, C, C0, scores⟩ := exists_hasCornerTestApproximation z 2 N₀ o c₀ one_le_two c0 least
  refine ⟨N, enough, C, C0, (scores.and (eventually_ge_atTop (2 * (z.N + z.L)))).mono ?_⟩
  rintro K ⟨scores, wide⟩ P₀ P _ _ _ X₀ X f _ b k W R R1
  filter_upwards [W.eventually_capped R1, eventually_ge_atTop 0, W.eventually_low (one_pos.trans_le R1)] with B capped B0 normed ε ε0
  obtain ⟨⟨δ, δ0, scores⟩, ⟨A, -, close⟩, M, M0, near⟩ := And.intro (scores ε ε0) (And.intro (W.exists_close (one_pos.trans_le R1)) ((eventually_ge_atTop 0).and W.eventually_round).exists)
  obtain ⟨r, r0, tiny⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat A).eventually_le_const ε0)).exists
  have grows := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  refine ⟨r, δ, δ0, ?_⟩
  filter_upwards [grows.eventually_ge_atTop (M + 2), (grows.const_div_atTop 1).eventually_le_const δ0] with n late fine
  filter_upwards [capped n (n + d + 1), normed n] with j capped normed J _ _ Ω under top
  filter_upwards [eventually_countable_forall.2 fun m => capped m (W.under_stretch under m), close, 
    eventually_countable_forall.2 fun m : ℕ => (Lift.eventually_lies (d := d) (u := (Ω · ∘ f.stretch (2 ^ (-m : ℤ)))) (fun i => convex_stretch f (top i).1 _) Finset.univ_nonempty).2,
    eventually_countable_forall.2 fun m => normed _ (by simp) (W.under_stretch under m)] with H capped close lies normed H₀ g Z D aff dom
  choose c dom using dom
  have K0 : 0 < K := by have := z.pos; omega
  filter_upwards [eventually_mem_nhdsWithin, eventually_all.2 fun i => eventually_mul_le (4 ^ (n + d + 1) * c i) (inv_pos.2 (Nat.cast_pos.2 K0))] with x (x0 : 0 < x) small m
  have N0 : (0 : ℝ) < 4 ^ (n + d + 1) * 2 ^ m := by positivity
  have rest i := (aff.extra.1.const_mul (sub_nonneg.2 (small i))).const_mul (c := 2 ^ m) (by simp)
  obtain ⟨L, p, low, ep, am, pos, large, below, narrow⟩ := aff.exists_low (κ := fun i => (4 ^ (n + d + 1) * 2 ^ m : ℝ) • x • (Ω i)⁺) z R1 M0 late m (n + d + 1) (near _ (by simp)) wide fun i =>
    ⟨((IsConvex.const_mul (dom i).1 (mul_pos N0 x0).le).add (rest i)).congr fun _ => by at_place; ring, ((IsConvex.const_mul (dom i).2 (mul_pos N0 x0).le).add (rest i)).congr fun _ => by at_place; ring⟩
  obtain ⟨⟨y, ey, kills⟩, _, le⟩ := And.intro low.kill (large (L.pol (n + d + 1)))
  replace lies (V : FormsAsCovers.Bound.Flat.Values) (E : (X.self.all.axes H).Mod V.R) (dead : Wide.IsKilled L E) : Scales.Lies (Finset.univ.inf' Finset.univ_nonempty Ω ∘ f.stretch (2 ^ (-m : ℤ))) E :=
    (lies m fun i _ => Short.lies_of_kills (g := y i) (sec_eq_zero_iff.1 (dead _ (kills ▸ ⟨i, rfl⟩))) (mul_pos N0 x0) ((ey i).trans (by rw [mul_smul _ x]; rfl))).mono fun _ _ => by
      simp only [Function.comp, Finset.inf'_apply]; rfl
  refine ⟨L, low, ?_, fun V E dead => (normed m n le_rfl).value_le R1 low.big B0 (lies V E dead)⟩
  intro I h 𝒱 q V kill T e A' μ v t a a' eh dead ripe score error plain deg t0 a0 same corner
  have cE := (W.nef.2.const_mul (c := R⁻¹) (by positivity)).add aff.extra.1
  have left : H.1 ∈ Deg h := mem_deg H.2 ((convex P).polar h).2 (((aff.scale.add ((convex_tips f).add (cE.add (convex_middle f cE)))).const_mul N0.le).congr fun x =>
    show _ = h.1 x - H.1 x by rw [eh]; at_place; ring)
  have dom := Fibres.deg_le left (aff.stable.stretch m); have F := f.frobenius (r := 2 ^ (m : ℤ)) (by positivity); have big := aff.test.1.add (aff.test.2.const_mul N0.le)
  have eq : F.hom.isPull.deg dom p = (convex P).polar h := Subtype.ext (ep.trans eh.symm)
  have above : H.1 ≤ h.1 := eh ▸ le_add_of_nonneg_right (smul_nonneg N0.le aff.mem.2)
  replace capped := capped m aff.stable am pos large low.big ((big.add ((b.convex_z.const_mul (sub_nonneg.2 (Nat.one_le_cast.2 r0))).const_mul N0.le)).congr fun _ => by rw [ep]; at_place; ring)
    fun V E has => lies V E has.kill
  have facts i := killer_mem (ey i) (smul_nonneg N0.le (smul_nonneg x0.le (posPart_nonneg _))) (smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_left (posPart_mono (top i).2) x0.le) N0.le)
  obtain ⟨U, S, Q, w, μ', range, each, sum⟩ := scores F (t := t • W.test (2 ^ m) H) (a := t * ε + a) (B := t * B + 1) dom eq am pos low.late fine (lt_add_one _) below le
    (fun u mem => by
      obtain ⟨i, rfl⟩ := kills ▸ mem
      exact ⟨rfl, (facts i).1, narrow _ mem, (dead i).imp fun _ l => l.trans (facts i).2.ge⟩)
    ripe score error plain deg (by positivity) (by positivity) (fun S _ _ _ E => by
      have scale {i} {s : Deg H} (l : |W.test (2 ^ m) H E.obj.chi| ≤ L.norm B i * size s E) : |(t • W.test (2 ^ m) H) E.obj.chi| ≤ L.norm (t * B + 1) i * size s E := by
        have := size_nonneg s E
        grw [LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg t0, l, ← mul_assoc, Levels.norm, Levels.norm, ← mul_div_assoc]; gcongr; linarith
      exact ⟨fun i l has => scale ((capped E).1 i l has), fun thick => scale ((capped E).2 thick)⟩) fun E thick => by
    have h0 := aff.stable.big.2.trans above; have := size_nonneg ((convex P).polar h) E
    replace thick : IsThickOnMajorant E := (thickOn_iff Exact.direction_nonneg).2 (tendsto_thin_equations .polar h0 Exact.direction_nonneg
      ((Subquotient₃.exists_above (aff.large.imp fun _ l => ⟨l.1, l.2.trans (smul_le_smul_of_nonneg_left above l.1.le)⟩) _).imp fun _ => And.right) ((thickOn_iff h0).1 thick))
    obtain ⟨⟨w, ew⟩, S, eS⟩ : (∃ w : ℕ+, (w : ℕ) = 2 ^ m) ∧ ∃ S : ℕ+, (S : ℕ) = 4 ^ (n + d + 1) := ⟨⟨2 ^ m, by simp⟩, 4 ^ (n + d + 1), by simp⟩
    specialize close left w S ⟨r, r0⟩ (F.hom.isPull.deg dom) fun g => by rw [show ((w : ℕ) : ℚ) = 2 ^ (m : ℤ) by simp [ew]]; rfl
    have near := (close (F := X.self.all) (E := E) (h := (convex P).polar h) .polar (by rw [sub_zero]; exact h.2) thick (fun _ => False.elim)
      (big.congr fun x => show _ = R * h.1 x - _ by rw [eh, ew, eS, PNat.mk_coe]; at_place; push_cast; ring)).1
    simp only [ew, eS, PNat.mk_coe, Nat.cast_pow, Nat.cast_ofNat] at near
    refine (abs_sub_le ..).trans ((add_le_add ?_ (same E thick)).trans (add_mul ..).ge)
    grw [LinearMap.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg t0, near, tiny, mul_assoc]
  have term (j : Fin (d + 1)) (s) : |w j s * ((4 ^ n) ^ Fintype.card ι * (t • W.test (2 ^ m) H) (Q j s).obj.chi)| ≤ C * (t * a') := by
    have rounded := (each j s).1
    rw [SecMod.freeAt, corner_eq q, show (4 ^ (n + d + 1) : ℝ) = (4 ^ (n + d + 1) : ℚ) by simp, offset_eq q (by positivity) F, eq, zpow_natCast] at rounded
    rw [abs_mul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, abs_mul, abs_of_nonneg t0, abs_mul, abs_of_pos (a := _ ^ _) (by positivity)]
    exact mul_le_mul (each j s).2 (mul_le_mul_of_nonneg_left (corner j j.is_le s (S j) μ' range rounded) t0) (by positivity) C0.le
  refine (sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub ..).trans sum)).trans ((add_le_add ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun s _ => term j s))) le_rfl).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end FormsAsCovers.Summit.Far.Global
