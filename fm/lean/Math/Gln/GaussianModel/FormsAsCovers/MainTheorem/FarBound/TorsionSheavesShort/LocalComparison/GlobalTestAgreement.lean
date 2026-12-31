import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointClass

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox Filtration)
open Fibres (polars polars_mem)
open Lift (partAlongDirection sits_ripe_of_off_of_lies lies_ripe_of_lies abs_test_ripe_le_size)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {b : Band P} (k : List (LinePolynomialData d b))

structure HaveWallsOfEachSlope : Prop where
  low : IsConvex (b.U - b.Z)
  fibre : IsConvex (b.U - b.z)
  plain : ∀ x ∈ k, x.IsFat 1 x.θ
  fat : ∀ c > (0 : ℕ), ∀ x ∈ k, ∃ f, x.IsFat c f ∧ ∀ ε > 0, Faint d b (f - x.θ) ε (b.V - x.υ ⊔ 0)

def Agree (x : Bool → Point b) (K w : ℝ) (l : ℕ) (C : P → ℝ) (H : (convex P).Convex) : Prop := ∃ τ : Test H,
  ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h⦄ ⦃E : (F.axes H).Mod R⦄, IsBroad k F K h → Lies C E →
    (IsConvex (h.1 - (b.U + (l : ℝ) • b.z)) → K ^ k.length * |τ (partAlongDirection E).obj.chi| ≤ localNorm k * size h E) ∧
    ∀ e, Lies (x e).core E → |(x e).value k E - τ (partAlongDirection E).obj.chi| ≤ w * size h E

variable {k}

theorem HaveWallsOfEachSlope.eventually_agree (fat : HaveWallsOfEachSlope k) (x : Bool → Point b) {w : ℝ} (pos : 0 < w) : ∀ᶠ ω in 𝓝[≥] 0, ∀ K ≥ 1, ∀ c > (0 : ℕ), ∀ᶠ l : ℕ in atTop, ∀ ⦃C⦄, IsConvex (-C) →
    (∀ p, 0 < C p → C p ≤ b.V p - l * b.z p ∧ C p ≤ strict k c p) → (∀ e, (x e).Narrows C ω) → ∀ᶠ H in polars P, Agree k x K w l C H := by
  have B1 := b.one_le; have c1 := cost_twist_constant_pos d 1
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt pos (4 ^ Cox.const d 0 * cost d 1)
  have near {g : ℝ → ℝ} {a} (l : g 0 < a) (c : Continuous g := by fun_prop) : ∀ᶠ ω in 𝓝[≥] 0, g ω ≤ a := ((c.tendsto 0).eventually_le_const l).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, near (g := (2 * b.B * ·)) (a := 1) (by simp),
    near (g := fun ω => 4 ^ Cox.const d 0 * ((k.length + b.B) * (2 * b.B) ^ k.length * ω + ε) * cost d 1) (a := w) (by linarith only [tiny])] with ω ω0 thin small K K1 c c0
  choose! f walls off using fat.fat c c0
  replace c0 : (0 : ℝ) < c := Nat.cast_pos.2 c0
  filter_upwards [eventually_all.2 fun e => (x e).eventually_close walls fat.plain fat.low fat.fibre c0 off ε0, eventually_abs_product_le_thickWall walls K1] with l close norm C concavity on narrow
  have under : b.Under l c C (lines k) := ⟨concavity, fun p q => ⟨(on p q).1, by
    rintro _ ⟨y, m, rfl⟩; exact ((le_top k p).2 y m).trans_lt ((inv_mul_lt_iff₀ c0).1 (sub_pos.1 (q.trans_le (on p q).2)))⟩⟩
  filter_upwards [norm under, eventually_all.2 fun e => close e under (on · · |>.2) (narrow e) ω0 thin] with H norm close
  refine ⟨product d H k f, fun A _ F R _ _ _ h E broad lies => ?_⟩
  have := size_nonneg h E
  refine ⟨fun deep => ?_, fun e i => by grw [close e broad.ample broad.above i lies, small]⟩
  refine (mul_le_mul_of_nonneg_left (abs_test_ripe_le_size (t := (product d H k f ·.obj.chi)) (a := ((b.B + 1) / K) ^ k.length) broad.ample (by positivity)
    (fun E s => norm broad.ample deep s.thick_on_majorant (by simpa using s.lies) broad.long) off_zero lies) (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by positivity), localNorm]; gcongr ?_ * _ * _
  exact le_trans (by gcongr; linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

variable {J : Type} [Fintype J] (x : Bool → Point b) (u : ℕ → J → P → ℝ) (j₀ : J)

structure IsCurve (ω : ℝ) : Prop where
  unit (l j) : u l j ∈ Grand.Limit.units P
  on ⦃l p⦄ : (∀ j, 0 < u l j p) → u l j₀ p ≤ b.V p ∧ ∃ j, u l j p ≤ b.V p - l * b.z p
  narrow (e) : ∀ᶠ l in atTop, ∀ C, (∀ j, C ≤ u l j) → (x e).Narrows C ω

abbrev deeper {E : Type} [AddCommGroup E] (u : J → E) (j₀ : J) (t : E) (l : ℕ) (j : Option J) : E := j.elim (u j₀ - l • t) u

omit [Fintype J] in
theorem isCurve_deeper {E : Type} [AddCommGroup E] (ord : E →+ P → ℝ) (unit : ∀ φ, ord φ ∈ Grand.Limit.units P) {u : J → E} {j₀ t ω} (fibre : b.z ≤ ord t ⊔ 0)
    (on : ∀ p, (∀ j, 0 < ord (u j) p) → ord (u j₀) p ≤ b.V p) (narrow : ∀ e C, (∀ j, C ≤ ord (u j)) → (x e).Narrows C ω) : IsCurve x (ord <| deeper u j₀ t · ·) (some j₀) ω := by
  refine ⟨fun _ _ => unit _, fun l p all => ?_, fun e => .of_forall fun _ C le => narrow e C (le <| some ·)⟩
  have le := on p (all <| some ·)
  refine ⟨le, (le_max_iff.1 (fibre p)).elim (fun h => ⟨none, ?_⟩) fun h => ⟨some j₀, ?_⟩⟩ <;> grw [h] <;> simpa using le

variable (k) in
def Agrees (K w : ℝ) (H : (convex P).Convex) : Prop := top k ∈ Deg H ∧ ∀ c > (0 : ℕ), ∃ l C, Agree k x K w l C H ∧ (∀ j, u l j ∈ Deg H ∧ u l j ⊔ 0 ∈ Deg H) ∧
  (u l j₀ - (c : ℝ)⁻¹ • top k) ⊔ 0 ∈ Deg H ∧ ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : (F.axes H).Mod R⦄,
    Lies (u l j₀ - (c : ℝ)⁻¹ • top k) E → (∀ j, Lies (u l j) E) → Lies C E ∧ Lies b.V E

theorem HaveWallsOfEachSlope.eventually_agrees (fat : HaveWallsOfEachSlope k) {w : ℝ} (pos : 0 < w) : ∀ᶠ ω in 𝓝[≥] 0, ∀ ⦃u : ℕ → J → _⦄ ⦃j₀⦄, IsCurve x u j₀ ω → ∀ K ≥ 1, ∀ᶠ H in polars P, Agrees k x u j₀ K w H := by
  filter_upwards [fat.eventually_agree x pos] with ω all u j₀ curve K K1
  refine (polars_mem (Tests.Space.mem_div (Y := convex P) (convex_top (k := k)))).and (eventually_countable_forall.2 fun c => eventually_imp_distrib_left.2 fun c0 => ?_)
  obtain ⟨l, agree, narrow⟩ := ((all K K1 c c0).and (eventually_all.2 curve.narrow)).exists
  let v (j : Option J) := j.elim (u l j₀ - (c : ℝ)⁻¹ • top k) (u l)
  have flat j : IsConvex (-u l j) := Divisors.unit_mem (neg_mem (curve.unit l j))
  have concavity : ∀ j, IsConvex (-v j) := Option.forall.2 ⟨((flat j₀).add ((convex_top (k := k)).const_mul (inv_nonneg.2 c.cast_nonneg))).congr fun _ => by simp [v]; ring, flat⟩
  obtain ⟨concave, lies⟩ := Lift.eventually_lies (d := d) concavity Finset.univ_nonempty
  have le j := Finset.inf'_le v (Finset.mem_univ j)
  filter_upwards [lies, agree concave (fun p q => by
    obtain ⟨on, j, deep⟩ := curve.on fun j => q.trans_le (le (some j) p)
    have : _ ≤ u l j₀ p - (c : ℝ)⁻¹ * top k p := le none p
    exact ⟨(le (some j) p).trans deep, this.trans (sub_le_sub_right on _)⟩)
    fun e => narrow e _ (le <| some ·), eventually_all.2 (eventually_part_mem <| concavity ·),
    eventually_all.2 fun j => polars_mem (Tests.Space.mem_div (Y := convex P) (Divisors.unit_mem (curve.unit l j)))] with H lies agree part mem
  exact ⟨l, _, agree, fun j => ⟨mem j, part (some j)⟩, part none, fun _ _ _ _ _ _ _ _ x y => have k := lies (Option.forall.2 ⟨fun _ => x, fun j _ => y j⟩)
    ⟨k, k.mono fun p q => (le (some j₀) p).trans (curve.on fun j => q.trans_le (le (some j) p)).1⟩⟩

end FormsAsCovers.Summit.Far.Scales
