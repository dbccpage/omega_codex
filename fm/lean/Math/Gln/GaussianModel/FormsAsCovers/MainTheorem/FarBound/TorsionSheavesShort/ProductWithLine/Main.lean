import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.LineRemoval
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.TestNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Real (exp exp_pos)
open Spare (IsTest IsLight HasBound exists_large isBig_of_le)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {mid : P → P} {Z : P → ℝ}

def Pick.test (c : Pick w) (s : ℝ) (H : (convex P).Convex) (N : ℝ) : Transport.Test H :=
  N ^ ((spare w s).length + (raw s c.k).length) • Prime.exact d (placeClassProfile w s) (raw s c.k) (spare w s) H

theorem Pick.isTest (c : Pick w) (sound : IsSound w) (middle : IsMiddle w mid) (s) (m : Z ∈ X.lows (pencils w)) (above : IsConvex (Z - (walls w s).sum)) :
    ∃ U, ∀ᶠ b in atTop, IsTest X (c.test s) U Z b := by
  obtain ⟨_, -, rigs⟩ := exists_countable_test_families sound middle le_rfl
  have ρ := (rigs s).choose 0
  have maj := polars_mem (Tests.Space.mem_div (Y := convex P) Divisors.majorant_mem)
  have eq {H : (convex P).Convex} (big : X.IsBig H.1) (maj : majorant ∈ Deg H) {N : ℝ} (pos : 0 < N) : c.test s H N = N ^ (ρ.lineTestList c).length • Scales.global (ρ.lineTestList c) H :=
    congrFun (ρ.test_eq c sound
      { I := Unit, l := ⊥, N _ := N, pos _ := pos, lim := tendsto_bot, H, U := H, B := 0, large := big, big, maj, deg := (Tests.Space.polar H).2, ample := ⟨1, one_pos, by simp⟩
        mem := zero_mem _, nonneg := le_rfl, base := ⊥, posPart := by simp, sub := by rintro _ rfl; exact ⟨1, one_pos, by simp, by simp⟩ }) ()
  refine ⟨ρ.b.U, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (ρ.b.B ^ (ρ.lineTestList c).length)] with b b0 le
  refine ⟨⟨ρ.b.convex.1, m.1⟩, m.2.1, ?_, (maj.and (ρ.eventually_vars c)).mono fun L ⟨maj, vars⟩ x H dom y N pos χ => ?_⟩
  swap
  · rw [eq x maj pos, eq y (deg_le dom maj) pos]; exact congrArg (_ * ·) (product_eq (d := d) (Robustness.RegularPairs.down dom) (fun _ => rfl) vars χ)
  filter_upwards [maj, Scales.eventually_norm (k := ρ.lineTestList c) (Z := fun _ => ρ.b.Z) ρ.b.convex.1 (zero_le_one.trans ρ.b.one_le) fun x _ => ⟨ρ.b.convex.2, x.exact⟩]
    with H maj norm big N N1 p am more large
  have N0 := one_pos.trans_le N1
  refine ⟨am, fun q => (Divisors.majorant_pos q).le.trans (large q), b0, fun Y R _ _ _ E soft => ?_⟩
  rw [eq big maj N0, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (pow_pos N0 _)]
  refine (norm (h := p) (E := E) am ((more.add (m.1.const_mul N0.le)).congr fun _ => by dsimp; ring) (soft.thick_on_majorant am fun g => ?_) nofun N N1 fun _ _ =>
    ((more.add (above.const_mul N0.le)).add ρ.b.convex.1).congr fun _ => by rw [ρ.base]; dsimp; ring).trans (mul_le_mul_of_nonneg_right le (Transport.size_nonneg ..))
  obtain ⟨t, x, y⟩ := g.2
  obtain ⟨⟨u, x⟩, v, y⟩ := And.intro (Divisors.exists_le x) (Divisors.exists_le y)
  refine ⟨max ((u + v) / 2) 1, by positivity, fun q => le_trans ?_ (mul_le_mul (le_max_left ..) (large q) (Divisors.majorant_pos q).le (by positivity))⟩
  replace x := le_of_abs_le (x q); replace y := neg_le_of_abs_le (y q)
  dsimp at x y; linarith only [x, y]

theorem HasFive.isLight (five : HasFive w) (sound : IsSound w) (s : ℚ) (c : Pick w) (m : Z ∈ X.lows (pencils w)) (le : pencils w ≤ Z) (above : IsConvex (Z - (walls w s).sum)) :
    ∃ U, IsConvex U ∧ ∀ ε > 0, ∀ᶠ j in atTop, IsLight X (c.test s) U Z (core w s (spare w s) j) (Transport.cost d 1 * ε) := by
  obtain ⟨U, cU, five⟩ := five
  obtain ⟨V, cV, -, large, more, maj⟩ := exists_large (cU.add (convex_sum (convex_rounds w s))) one_pos
  refine ⟨V, cV, fun ε ε0 => (five s ε ε0).mono fun j five => ?_⟩
  obtain ⟨base, plus, B, mB, sub, all⟩ := exists_scales ((w.grid.segment w.i).1.trans (Basic.le_pencils w w.i)) five
  have deg {u : P → ℝ} (c : IsConvex u) := polars_mem (Tests.Space.mem_div (Y := convex P) c)
  refine ⟨B, ⟨mB.1, mB.2.1, mB.2.2.imp fun _ k => ⟨k.1, k.2.mono (sub_le_sub_right (smul_le_smul_of_nonneg_left le k.1) _)⟩⟩, ?_⟩
  filter_upwards [all, deg cV, deg m.1, deg mB.1] with H all dV dZ dB big I l count N pos lim r r0 ν ν0 h wide
  have low := add_mem m ((X.lows _).smul_mem ν0.le mB)
  have round := IsConvex.const_mul H.2 r0.le
  have cS : IsConvex (V + r • H.1) := cV.add round
  let S : Scale X :=
    { l, N, pos, lim, H, U := ⟨_, cS⟩, B := ⟨_, low.1⟩, large := big, big := isBig_of_le cS (le_add_of_le_of_nonneg large (smul_nonneg r0.le big.nonneg))
      maj := ⟨1, maj.mono (round.congr fun _ => by simp)⟩, deg := add_mem dV ((Deg H).smul_mem r (Tests.Space.polar H).2), ample := ⟨r, r0, by simpa using! cV⟩
      mem := add_mem dZ ((Deg H).smul_mem ν dB), nonneg := low.2.1, base, posPart := plus _
      sub k := let ⟨x, x0, dom⟩ := sub _ k; ⟨x / ν, by positivity, dom.mono ((m.1.const_mul (div_pos x0 ν0).le).congr fun _ => by dsimp; field_simp; ring)⟩ }
  have first {u} (k : u ∈ rounds w s) : IsConvex (exp ((s : ℝ) ^ 2) • S.U.1 - u) := ((((more.add cU).add round).add (convex_rest (convex_rounds w s) k)).add
    (cS.const_mul (sub_nonneg.2 (Real.one_le_exp (sq_nonneg (s : ℝ)))))).congr fun _ => by dsimp [S]; ring
  have wall {u} (k : u ∈ walls w s) : IsConvex (S.B.1 - u) := ((above.add (mB.1.const_mul ν0.le)).add (convex_rest (convex_walls sound s) k)).congr fun _ => by dsimp [S]; ring
  exact (all S rfl rfl (((more.add (convex_sum (convex_rounds w s))).add round).congr fun _ => by dsimp [S]; ring)
    ⟨count, low, fun _ m => ⟨first (List.mem_append_left _ (List.mem_map_of_mem m)), wall (List.mem_append_left _ (List.mem_map_of_mem m))⟩,
      fun _ m => wall (List.mem_append_right _ (List.mem_map_of_mem m)), fun _ m => first (List.mem_append_right _ (List.mem_map_of_mem m))⟩ c).imp fun _ => .imp_right fun k =>
    deep_more (H := fun _ => H) (h := S.fits.family.h) (h' := h) k ε0.le (.of_forall fun i => ⟨(S.fits.family.ample i).nef, wide i⟩)

theorem least_base (sound : IsSound w) (s) : letI Z := (walls w s).sum + pencils w; Z ∈ X.lows (pencils w) ∧ pencils w ≤ Z ∧ IsConvex (Z - (walls w s).sum) := by
  have c : IsConvex (pencils w) := Divisors.add_mem w.grid.first.convex ((convex P).Convex.sum_mem fun j _ => (w.grid.segment j).convex)
  have low : (walls w s).sum ∈ X.lows (pencils w) := list_sum_mem <| List.forall_mem_append.2 ⟨List.forall_mem_map.2 (sound.wall s · · |>.1), List.forall_mem_map.2 fun υ m => by
    have c := convex_walls sound s _ (List.mem_append_right _ (List.mem_map_of_mem m))
    obtain ⟨u, k, rfl⟩ := List.mem_map.1 (show υ ∈ (Five.coords w).map (exp s • ·) by simpa only [units, spare, Five.coords, List.map_append, List.map_map, Function.comp_def] using m)
    exact ⟨c, posPart_nonneg _, ((X.lows _).smul_mem (exp_pos s).le (Basic.line w k).2).2.2.imp fun _ => .imp_right (·.mono (sub_le_sub_left (fun q =>
      max_le (mul_le_mul_of_nonneg_left (le_abs_self (u q)) (exp_pos s).le) (mul_nonneg (exp_pos s).le (abs_nonneg (u q)))) _))⟩⟩
  exact ⟨add_mem low ⟨c, (w.grid.segment w.i).1.trans (Basic.le_pencils w w.i), 1, zero_le_one, .of_nonneg (by simp)⟩, le_add_of_nonneg_left low.2.1, by rwa [add_sub_cancel_left]⟩

theorem HasFive.hasBound (five : HasFive w) (sound : IsSound w) (middle : IsMiddle w mid) (s : ℚ) (c : Pick w) (m : Z ∈ X.lows (pencils w)) (le : pencils w ≤ Z)
    (above : IsConvex (Z - (walls w s).sum)) : ∃ δ > 0, ∃ U, IsConvex U ∧ ∀ ε > 0, ∀ᶠ j in atTop, HasBound X (c.test s) δ U Z (core w s (spare w s) j) ε := by
  obtain ⟨⟨δ, δ0, A, A0, bound⟩, ⟨_, test⟩, _, cU, light⟩ := And.intro (Spare.exists_bound X) (And.intro (c.isTest sound middle s m above) (five.isLight sound s c m le above))
  have := Transport.cost_twist_constant_pos d 1
  refine ⟨δ, δ0, (bound test.exists.choose_spec cU).imp fun U => .imp_right fun bound ε ε0 => (light (ε / A / Transport.cost d 1) (by positivity)).mono fun j light => ?_⟩
  rw [← one_smul ℝ Z, mul_div_cancel₀ _ this.ne'] at light
  simpa only [one_smul, mul_div_cancel₀ _ A0.ne'] using bound (by positivity) le_rfl light

end FormsAsCovers.Summit.Far.Short
