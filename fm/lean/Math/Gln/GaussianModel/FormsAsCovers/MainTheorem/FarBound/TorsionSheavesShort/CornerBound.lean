import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ChangeOfRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.LocalTestCombination
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.TwistInvariantTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open CategoryTheory RamanujanBound Transport Finset Filter FormsAsCovers.Summit.Far.Line
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open FormsAsCovers.Near (ThickOn)
open FormsAsCovers.Shear (tw)
open Diagonal.PartialClassEmbedding (value)
open Grand.Limit (IsConvex)
open Subquotient₃ (IsNearlyRegularOnWindow HasApproximateTest)
open FormsAsCovers.Bound.Flat (Values)
open GenericFibreTheory.Rational (Spaces)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d₀ d : ℕ} [NeZero d₀] [NeZero d] (z : Sizes d₀ d (Fintype.card ι))

variable {P P₀ I R : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Ring R] [Algebra ℚ R] [BigLength R] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {f : Product ι X₀ X}
  {H₀ : (convex P₀).Convex} {H h : (convex P).Convex} {b : Scales.Band P} (k : List (Scales.LinePolynomialData d b)) (x : Scales.Point b) {B : P → ℝ} {n n' : ℕ}

def Tilted (L : Levels f.lines H₀ H) (𝒦 : Set (Deg H)) (W n : ℕ) (M : SecMod R X₀ H₀) (η a ε : ℝ) : Prop :=
  ∀ (V : Values) (J : Spaces R ⥤ Spaces V.R) [J.Additive] (Q : (X.self.all.axes H).Mod V.R), (∀ {A B} (s : A ⟶ B), RamanujanBound.rank (J.map s) = RamanujanBound.rank s) → Scales.Lies x.core Q →
    (∀ u ∈ 𝒦, Kills ((X.self.all.cox H).form u) (𝟙 Q.obj)) → ∀ ⦃Z⦄ (u : Z ⟶ (M.free L.fits (z.period n)).map J) (v : Z ⟶ Language.Thick.coh 0 Q),
    (∀ c ∈ (X.self.all.rich H).nef, W • L.pol n - c ∈ (X.self.all.rich H).nef → IsIso (u.app c)) →
    (∀ j ∈ Icc 1 W, isoError (v.app (j • L.pol n)) + Frame.irreg Q (j • L.pol n) ≤ η) → (4 ^ n) ^ k.length * |lastValue k x V Q| ≤ a * size (L.pol n) Q + ε

variable (f) in
abbrev middle (q : P) : P := f.pair (f.fst q) 0

theorem ends_apply (k : f.lines.Fits H₀ H) (q) : k.ends.1 q = ∑ i, |f.υ i q| := by
  rw [Lines.Fits.ends, Submodule.coe_sum, Finset.sum_apply, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => (Fintype.sum_bool _).trans (posPart_add_negPart _)

theorem nef_ends (k : f.lines.Fits H₀ H) : k.ends ∈ (X.self.all.rich H).nef := sum_mem fun _ _ => f.lines.convex_pole _

theorem lies_of_kills {C : P → ℝ} {t : ℝ} {g : Deg h} {E : (X.self.all.axes h).Mod R} (k : Kills ((X.self.all.cox h).form g) (𝟙 E.obj)) (pos : 0 < t) (e : g.1 = t • C⁺) : Scales.Lies C E := by
  obtain ⟨_, m⟩ := g
  obtain rfl : _ = t • C ⊔ 0 := e.trans (funext fun _ => (mul_max_of_nonneg _ _ pos.le).trans (congrArg _ (mul_zero _)))
  exact ((Scales.lies_iff_nil m).2 (Tests.Mods.nil_of_kills k)).of_smul pos.le

variable (f H h B n') in
structure Exceeds : Prop extends Alike H h where
  nonneg : 0 ≤ H.1
  large : Diagonal.IsLarge H.1
  twice : IsConvex ((2 : ℝ) • H.1 - H.1 ∘ middle f)
  flat : B ∘ middle f = B
  plus : IsConvex B ∧ 0 ≤ B
  base : IsConvex (h.1 - H.1 - B) ∧ B ≤ h.1 - H.1
  ends : letI e q := (4 ^ n' : ℝ) * ∑ i, |f.υ i q|; IsConvex (h.1 - H.1 - e) ∧ e ≤ h.1 - H.1

namespace Exceeds
variable (e : Exceeds f H h B n') (q : f.lines.Fits H₀ H) (𝒢 : Set (Deg h))

theorem rest : IsConvex (h.1 - H.1 - B) → IsConvex (h.1 - (H.1 + B)) := (sub_sub h.1 H.1 B ▸ ·)

abbrev levels : Levels f.lines H₀ h where
  fits := ⟨(q.mid ⟨_, e.right⟩).2, e.mem_iff.1 q.fst, (e.mem_iff.1 <| q.mem ·)⟩
  h := ⟨H.1 + B, 1, (one_smul ℝ h.1).symm ▸ ⟨Divisors.add_mem h.2 (Divisors.add_mem H.2 e.plus.1), rest e.base.1⟩⟩
  kill := (X.self.all.cox h).form '' 𝒢
  ample := (e.ample (X := X)).imp fun t => .imp_right fun (m : IsConvex (H.1 - t • h.1)) => (m.add e.plus.1).congr fun _ => sub_add_eq_add_sub ..
  nonneg := add_nonneg e.nonneg e.plus.2
  large D := by
    obtain ⟨t, u, -⟩ := D.2
    obtain ⟨⟨a, l⟩, c, k⟩ := And.intro (e.large.eventually_le (show IsConvex _ from u)).exists (Divisors.exists_le h.2)
    obtain ⟨y, m⟩ := (e.large.eventually_le (Divisors.smul_mem (abs_nonneg (t * c)) Divisors.majorant_mem)).exists
    refine ⟨|a + y|, le_trans (fun p => ?_) (smul_le_smul' (le_abs_self _) (le_add_of_nonneg_right e.plus.2) (abs_nonneg _) e.nonneg)⟩
    have := neg_le_of_abs_le (show |t * h.1 p| ≤ |t * c| * Grand.Limit.majorant p by
      rw [abs_mul, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left ((k p).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (Grand.Limit.majorant_pos p).le)) (abs_nonneg t))
    specialize l p; specialize m p; dsimp at l m ⊢; linarith

theorem dom : Dom (X.self.all.rich h) (((3 : ℕ) : ℝ) • (convex P).polar h) ((e.levels q 𝒢).wide n') := by
  have eq (p) : ((e.levels q 𝒢).wide n').1 p = H.1 p + B p + 4 ^ n' * ∑ i, |f.υ i p| + (H.1 (middle f p) + B p) := by
    change H.1 p + B p + _ * (e.levels q 𝒢).fits.ends.1 p + (H.1 (middle f p) + (B ∘ middle f) p + _ * (e.levels q 𝒢).fits.ends.1 (middle f p)) = _
    rw [e.flat]; simp [ends_apply, f.υ_pair]
  have nef : IsConvex ((e.levels q 𝒢).pol n').1 := ((e.levels q 𝒢).ample_pol n').nef
  exact ⟨Divisors.add_mem (Divisors.smul_mem (by simp) h.2) (Divisors.add_mem nef (f.hom.isPull.convex (f.convex nef))),
    (((e.twice.add e.base.1).add e.base.1).add e.ends.1).congr fun p => by change _ = (3 : ℕ) * h.1 p - ((e.levels q 𝒢).wide n').1 p; rw [eq]; dsimp; push_cast; ring⟩

theorem pol_le : ((e.levels q 𝒢).pol n').1 ≤ ((3 : ℕ) : ℝ) • h.1 := fun p => by
  change H.1 p + B p + _ * (e.levels q 𝒢).fits.ends.1 p ≤ (3 : ℕ) * h.1 p
  have a := e.base.2 p; have b := e.ends.2 p; have c := e.plus.2 p; have k := e.nonneg p
  rw [ends_apply]; dsimp at a b c k; push_cast; linarith

theorem deg_ends : e.deg q.ends = (e.levels q 𝒢).fits.ends := map_sum ..

theorem size_le {K : ℝ} (K0 : 0 ≤ K) (E : (X.self.all.axes h).Mod R) :
    size (e.deg ((convex P).polar H + K • q.ends)) E ≤ cost d 1 * size ((e.levels q 𝒢).h + K • (e.levels q 𝒢).fits.ends) E := by
  have nef := (X.self.all.rich h).nef.smul_mem K0 (nef_ends (e.levels q 𝒢).fits)
  rw [map_add, map_smul, e.deg_ends q 𝒢]
  exact Transport.size_le (A := X.self.all.rich h) (add_mem (e.levels q 𝒢).ample.nef nef) ((Dom.refl (add_mem H.2 nef)).mono
    (by rw [one_smul, add_sub_add_right_eq_sub]; exact e.plus.1.congr fun _ => (add_sub_cancel_left ..).symm)) E

variable {k x 𝒢} in
theorem bounds (s : Serves X H k x) (card : k.length = Fintype.card ι) {r t : ℝ} (r0 : 0 < r) (t0 : 0 ≤ t) (lines : ∀ y ∈ k, ∃ i, r • f.υ i = y.υ) (above : IsConvex (H.1 - b.U))
    (low : IsConvex (b.U - b.Z)) (lies : ∀ ⦃E : (X.self.all.axes h).Mod R⦄, (e.levels q 𝒢).Has E → Scales.Lies x.core E) :
    (e.levels q 𝒢).Bounds R (fun E => t * lastValue k x ⟨R⟩ (e.cx.obj E)) (t * (r ^ k.length * Scales.localNorm k * cost d 1) + 1) := by
  have := Scales.localNorm_pos k; have := cost_twist_constant_pos d 1
  replace lies {E} (has) := e.lies s.core (@lies E has)
  refine ⟨by positivity, fun _ _ _ i u v w => (congrArg _ (s.add (V := ⟨R⟩) (e.isExt i) (lies u) (lies v) (lies w))).trans (mul_add ..), fun {K E} one has => ?_⟩
  have K0 : 0 < K := by linarith
  have nef : IsConvex (K • q.ends).1 := (X.self.all.rich H).nef.smul_mem K0.le (nef_ends q)
  have le := s.le (V := ⟨R⟩) (K := 1 ⊔ K / r) (p := (convex P).polar H + K • q.ends) ⟨⟨1, one_pos, by change _ + _ - (1 : ℝ) • (convex P).polar H ∈ _; rwa [one_smul, add_sub_cancel_left]⟩,
    (above.add nef).congr fun _ => sub_add_eq_add_sub .., le_sup_left, fun y m => by
      obtain l | l := le_total (K / r) 1
      · rw [sup_of_le_left l]; exact (((above.add low).add y.long).add nef).congr fun p => by change _ = H.1 p + (K • q.ends).1 p - 1 * (y.υ ⊔ 0) p; simp only [Pi.sub_apply]; ring
      obtain ⟨i, eq⟩ := lines y m
      have rest : q.ends - q.tip (i, true) ∈ (X.self.all.rich H).nef := by
        rw [Lines.Fits.ends, ← sum_erase_eq_sub (mem_univ _)]; exact sum_mem fun _ _ => f.lines.convex_pole _
      rw [sup_of_le_right l, ← eq]
      refine (IsConvex.add H.2 (IsConvex.const_mul rest K0.le)).congr fun p => ?_
      change H.1 p + K * (q.ends.1 p - max (f.υ i p) 0) = H.1 p + K * q.ends.1 p - K / r * max (r * f.υ i p) 0
      rw [show max (r * f.υ i p) 0 = r * max (f.υ i p) 0 by rw [mul_max_of_nonneg _ _ r0.le, mul_zero]]; field_simp; ring⟩ (lies has)
  rw [e.size_eq] at le
  have less : K ≤ r * (1 ⊔ K / r) := (div_le_iff₀' r0).1 le_sup_right
  have size := e.size_le q 𝒢 K0.le E
  have pos := size_nonneg ((e.levels q 𝒢).h + K • (e.levels q 𝒢).fits.ends) E
  calc _ ≤ (r * (1 ⊔ K / r)) ^ k.length * (t * |lastValue k x ⟨R⟩ (e.cx.obj E)|) := by rw [← card, abs_mul, abs_of_nonneg t0]; gcongr
    _ = t * r ^ k.length * ((1 ⊔ K / r) ^ k.length * |lastValue k x ⟨R⟩ (e.cx.obj E)|) := by rw [mul_pow]; ring
    _ ≤ _ := by grw [le, size]; linarith only [pos]

theorem isOld (each : ∀ g ∈ 𝒢, 0 ≤ g.1 ∧ g.1 ∘ middle f = g.1) : (e.levels q 𝒢).IsOld := Set.forall_mem_image.2 fun g m => ⟨f.le_part_of (each g m).1 (each g m).2.ge, 1, by
  rw [show ((X.self.all.cox h).form g).x = X.self.all.of g 1 from ite_eq_left (each g m).1, Tests.Filtration.value_of (X.self.all.one (each g m).1), map_one, map_one]⟩

variable {𝒢} in
theorem late (pos : n ≠ 0) (slope : ∀ i, f.slope H.1 i ≤ 2 ^ n) (small : ∀ g ∈ 𝒢, (convex P).Dominates (((z.N + z.L : ℕ) : ℝ)⁻¹ • (H.1 + B)) g.1) : (e.levels q 𝒢).Late z n :=
  ⟨pos, fun i => le_of_eq_of_le (congrFun ((map_add ..).trans (add_eq_left.2 (e.flat ▸ f.lines.slope_fst (B ∘ f.lines.zero)))) i) (slope i),
    Set.forall_mem_image.2 fun g m => ⟨(small g m).1, (small g m).2⟩⟩

variable {z k x 𝒢} in
theorem le_of_tilted {L : Levels f.lines H₀ H} (eq : L.h = (convex P).polar H) {𝒦 W η a ε m} {M : SecMod R X₀ H₀} (tilted : Tilted z k x L 𝒦 W n M (z.L * η) a ε) (a0 : 0 ≤ a)
    (far : W ≤ 2 * z.N) (late : (e.levels L.fits 𝒢).Late z n) (core : x.core ⊔ 0 ∈ Deg H) (slow : ∀ u ∈ 𝒦, 0 ≤ u.1 ∧ e.deg u ∈ 𝒢) {U : Ultrafilter I} (S : Power R U) {Q}
    (rounded : (e.levels L.fits 𝒢).IsRounded z n ((M.free (e.levels L.fits 𝒢).fits (z.period n)).map S.J) m η Q) (lies : Scales.Lies x.core Q) :
    (4 ^ n) ^ k.length * |lastValue k x ⟨S.S⟩ (e.cx.obj Q)| ≤ a * (cost d 1 * (z.L * m)) + ε := by
  have same : e.deg (L.pol n) = e.deg ((convex P).polar H) + (4 ^ n : ℝ) • (e.levels L.fits 𝒢).fits.ends := by rw [Levels.pol, map_add, map_smul, eq, e.deg_ends L.fits 𝒢]
  obtain ⟨_, u, v, iso, near⟩ := rounded.exists_span (h := e.deg (L.pol n)) late (L.ample_pol n).nef
    (by rw [same, Levels.pol, add_sub_add_right_eq_sub]; exact e.plus.1.congr fun _ => (add_sub_cancel_left ..).symm) (fun i => by
      have : 0 ≤ f.lines.breadth i (e.deg ((convex P).polar H)) := f.lines.width i H.2
      rw [same, map_add, map_smul, Lines.Fits.breadth_ends, smul_eq_mul]; linarith [pow_pos (four_pos (α := ℝ)) n]) far
  obtain ⟨_, u', v', key⟩ := e.exists_span M _ L.fits u v
  refine (tilted ⟨S.S⟩ S.J _ S.rank_map (e.lies core lies) (fun g i => e.kills (slow g i).1 (Grand.GradedComplexes.kills_id.2 congr($(rounded.has.kill _ ⟨_, (slow g i).2, rfl⟩).hom))) u' v'
    (fun c p q => (key c).1 (iso _ p q)) fun j o => (key _).2.trans (near j o)).trans ?_
  rw [e.size_eq, Levels.pol, eq]
  exact add_le_add (mul_le_mul_of_nonneg_left ((e.size_le L.fits 𝒢 (by positivity) Q).trans (mul_le_mul_of_nonneg_left rounded.size (cost_twist_constant_pos ..).le)) a0) le_rfl

end Exceeds

theorem dominates_less {U u : P → ℝ} {M N : ℕ} (h : (convex P).Dominates ((M : ℝ)⁻¹ • U) u) (cv : IsConvex U) (o : N ∈ Set.Icc 1 M) : (convex P).Dominates ((N : ℝ)⁻¹ • U) u :=
  h.mono (sub_smul (N : ℝ)⁻¹ (M : ℝ)⁻¹ U ▸ Divisors.smul_mem (sub_nonneg.2 (inv_anti₀ (Nat.cast_pos.2 o.1) (Nat.cast_le.2 o.2))) cv)

variable (f h B) in
structure AreSmallAnnihilators (𝒦 : Set (Deg H)) (g : I → Deg h) (M : ℕ) : Prop where
  small (y) : 0 ≤ (g y).1 ∧ (convex P).Dominates ((M : ℝ)⁻¹ • h.1) (g y)
  slow : ∀ u ∈ 𝒦, (∃ y, (g y).1 = u) ∧ u.1 ∘ middle f = u ∧ (convex P).Dominates ((M : ℝ)⁻¹ • H.1) u
  core : ∃ C : P → ℝ, (∃ c ≥ (0 : ℝ), ∀ p, 0 < C p → C p ≤ c * x.core p) ∧ C ∘ middle f = C ∧
    ∃ y, ∃ t > (0 : ℝ), (g y).1 = t • C⁺ ∧ (convex P).Dominates ((M : ℝ)⁻¹ • B) (g y)
  inner : ∃ C : P → ℝ, (∀ p, 0 < C p → C p ≤ x.inner k p) ∧ ∃ y, ∃ t > (0 : ℝ), (g y).1 = t • C⁺

variable {z k x} in
set_option maxHeartbeats 1600000 in
theorem _root_.FormsAsCovers.Summit.Far.Subquotient₃.HasCornerTestApproximation.abs_le {N₀ o c₀ N C ε δ K} (sums : Subquotient₃.HasCornerTestApproximation z 3 N₀ o c₀ N C ε δ K) (C0 : 0 < C) (ε0 : 0 ≤ ε) (e : Exceeds f H h B n') {L : Levels f.lines H₀ H} (eq : L.h = (convex P).polar H)
    (s : Serves X H k x) (card : k.length = Fintype.card ι) {r t : ℝ} (r0 : 0 < r) (t0 : 0 ≤ t) (lines : ∀ y ∈ k, ∃ i, r • f.υ i = y.υ) (above : IsConvex (H.1 - b.U))
    (low : IsConvex (b.U - b.Z)) {𝒦 K' W} {g : I → Deg h} (killers : AreSmallAnnihilators f h k x B 𝒦 g K') (wide : K ∈ Set.Icc 1 K' ∧ z.N + z.L ≤ K' ∧ W ≤ 2 * z.N)
    (level : n ≠ 0 ∧ (∀ i, f.slope H.1 i ≤ 2 ^ n) ∧ 1 / 2 ^ n ≤ δ ∧ n + d < n') {𝒱 : Values} {M : SecMod 𝒱.R X h} {T : Diagonal.PartialClassEmbedding.Test (X.self.all.axes h)} {η A m v a a' ε'}
    (ripe : IsNearlyRegularOnWindow M g (K + d + 1) η A fun _ => m) (scores : HasApproximateTest M T o N₀ c₀ η v) (pos : 0 ≤ m ∧ 0 ≤ a ∧ 0 ≤ a') (fine : η ≤ δ * m) (plain : T.IsPlain ∧ T.γ = (convex P).polar h)
    (close : ∀ (S : Type) [Ring S] [Algebra ℚ S] [BigLength S] (F : (X.self.all.axes h).Mod S), Scales.IsThickOnMajorant F → Scales.Lies (x.inner k) F →
      |(4 ^ n') ^ k.length * t * x.test k h F.obj.chi - value T.t F| ≤ a * size ((convex P).polar h) F)
    (tilted : letI q := (e.levels L.fits ∅).fits; ∀ j ≤ d, ∀ s, Tilted z k x L 𝒦 W n
      ((M.twist ((N + 1 + j) • (convex P).polar h + N • (4 ^ n' : ℝ) • q.ends)).rows q (Product.back q (vertex (4 ^ n' / 2) s))) (z.L * (ε * (C * m))) a' ε') :
    |v| ≤ (d + 1) * 2 ^ k.length * (C * (t * (a' * (cost d 1 * (z.L * (2 * (C * m)))) + ε'))) + C * (a + (t * (r ^ k.length * Scales.localNorm k * cost d 1) + 1 + 1) * ε) * m := by
  obtain ⟨⟨_, ⟨c, c0, l₁⟩, flat, y, t₁, p₁, e₁, small⟩, _, l₂, y', _, p₂, e₂⟩ := And.intro killers.core killers.inner
  let 𝒢 : Set (Deg h) := insert (g y) (e.deg '' 𝒦)
  have slow (u) (i : u ∈ 𝒦) : ∃ y, g y = e.deg u := (killers.slow u i).1.imp fun _ => Subtype.ext
  have up (u) (i : u ∈ 𝒦) : 0 ≤ u.1 := let ⟨y, k⟩ := (killers.slow u i).1; k ▸ (killers.small y).1
  have lies {S : Type} [Ring S] [Algebra ℚ S] [BigLength S] ⦃E : (X.self.all.axes h).Mod S⦄ (has : (e.levels L.fits 𝒢).Has E) : Scales.Lies x.core E :=
    (lies_of_kills (g := g y) (Grand.GradedComplexes.kills_id.2 congr($(has.kill _ ⟨_, .inl rfl, rfl⟩).hom)) p₁ e₁).of_le c l₁ c0
  have late : (e.levels L.fits 𝒢).Late z n := e.late z _ level.1 level.2.1 fun u i => dominates_less (M := K') (by
    obtain rfl | ⟨u, i, rfl⟩ := i
    · exact small.mono (by rw [smul_add, add_sub_cancel_right]; exact Divisors.smul_mem (by positivity) H.2)
    exact (killers.slow u i).2.2.mono (by rw [smul_add, add_sub_cancel_left]; exact Divisors.smul_mem (by positivity) e.plus.1))
    (Divisors.add_mem H.2 e.plus.1) ⟨le_add_right z.pos.1, wide.2.1⟩
  have := Scales.localNorm_pos k; have := cost_twist_constant_pos d 1
  obtain ⟨U, S, Q, w, m', o, each, sum⟩ := sums (L := e.levels L.fits 𝒢) (x := (4 ^ n') ^ Fintype.card ι) (fun S _ _ _ E => t * lastValue k x ⟨S⟩ (e.cx.obj E))
    (e.isOld _ _ (Set.forall_mem_insert.2 ⟨⟨(killers.small y).1, by rw [e₁]; exact congrArg (fun u : P → ℝ => t₁ • u⁺) flat⟩,
      Set.forall_mem_image.2 fun u i => ⟨up u i, (killers.slow u i).2.1⟩⟩)) late level.2.2.1 level.2.2.2 (e.nonneg.trans (sub_nonneg.1 (e.plus.2.trans e.base.2))) (e.dom ..) (e.pol_le _ _)
    (fun y => (killers.small y).imp_right fun k => let k := dominates_less k h.2 wide.1; ⟨k.1, k.2⟩)
    (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨⟨y, rfl⟩, Set.forall_mem_image.2 fun u i => (slow u i).imp fun _ => congrArg _⟩)) ripe scores pos.1 fine plain.1 plain.2
    ⟨by positivity, le_rfl⟩ pos.2.1 (show 0 < t * (r ^ k.length * Scales.localNorm k * cost d 1) + 1 by positivity) fun S _ _ _ =>
      have bounds := e.bounds (R := S) L.fits s card r0 t0 lines above low lies
      ⟨bounds, bounds.isSteady, fun F has kills => by
        have inner : Scales.Lies (x.inner k) F := (lies_of_kills (kills y') p₂ e₂).mono l₂
        rw [s.eq_test (V := ⟨S⟩) (e.along (along_of_has has)) (e.lies s.core (lies has)) (e.lies s.inner inner), e.chi_eq, e.test_eq, ← mul_assoc, ← card]
        exact close S F (Scales.thick_on_majorant_of_along (along_of_has has)) inner⟩
  have term (j s) : |w j s * ((4 ^ n) ^ Fintype.card ι * (t * lastValue k x ⟨(S j).S⟩ (e.cx.obj (Q j s))))| ≤ C * (t * (a' * (cost d 1 * (z.L * (2 * (C * m)))) + ε')) := by
    have le := e.le_of_tilted (η := ε * m') eq (fun V J _ Q p q r _ u v i near => tilted j j.is_le s V J Q p q r u v i fun j k => (near j k).trans (by grw [o.2])) pos.2.2 wide.2.2 late ‹Serves X H k x›.core
      (fun u i => ⟨up u i, .inr ⟨u, i, rfl⟩⟩) (S j) (each j s).1 (lies (each j s).1.has)
    rw [abs_mul, mul_left_comm, abs_mul, abs_of_nonneg t0, abs_mul, abs_of_pos (a := _ ^ _) (by positivity)]
    rw [card] at le
    have := pos.2.2
    exact mul_le_mul (each j s).2 (mul_le_mul_of_nonneg_left (le.trans (by grw [o.2])) t0) (by positivity) C0.le
  refine (sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub ..).trans sum)).trans (add_le_add ?_ le_rfl)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ => term j s)).trans_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, card]; push_cast; ring

end FormsAsCovers.Summit.Far.Short
