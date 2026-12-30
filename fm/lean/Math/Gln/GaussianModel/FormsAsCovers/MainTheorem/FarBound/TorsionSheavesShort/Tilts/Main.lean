import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.PartValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.GoodPrimeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.LineLevelBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Joint Fibres
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)

variable {G : Given} {C : Choices G} {P P₀ α : Type} (ι : Type) [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} (X₀ : Summit.Model P₀ d₀) (turn : (α → Cover.Model.Special G.n) → P → P) {w : FactorWithLines C.pr C.total X} (mid : P → P) (g : Tests.Hecke.Good G.n C.N)
  {s : ℚ} (ρ : Rig w s) (pick : Pick w)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 800000 in
structure PointGeometry (x : Scales.Point ρ.b) (guides : Finset (Option ℝ)) where
  R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det
  serves : R.Serves w
  eq : middle R.along.toProduct = mid
  {A : C.chained.counted.Atlas}
  {small : C.target.square.full.source.Small}
  S : R.Stands A small
  y : Scales.Point ρ.b
  widens : Widens (ρ.lineTestList pick) x y
  {z : P → ℝ}
  {concavity : IsConvex (-z)}
  {on : ∀ p, 0 < z p → ρ.b.z p = 0 ∧ z p ≤ ρ.b.V p}
  r : Line.PrimeToPointPath S.upon.base S.blank.Ω S.blank.ord (torusOf A).ord (cond · y (.finite z concavity on))
  node : r.Node g (C.pr <| w.σ ·) guides
  special : ∀ᶠ H in polars P, ∀ (V : FormsAsCovers.Bound.Flat.Values) (Q : (X.self.all.axes H).Mod V.R), Scales.Lies (r.wide false) Q → Scales.Lies (Fibres.special (C.pr <| w.σ ·) g.v) Q
  charts (j : ℕ) : ∀ Λ ∈ [(node.legs j).degrees, (r.X j).degrees], ∀ c, ∃ (d : ℕ) (s : _ˣ), ∀ x ∈ R.enlargedDegrees.sec c, s.1 * x ∈ Λ.sec d
  B : P → ℝ
  mem : B ∈ R.map.base.cone
  poles (i) : letI D := -S.blank.ord (r.φ true i) ⊔ 0; D ∈ R.map.base.cone ∧ ∃ ν > (0 : ℝ), B - ν • D ∈ R.map.base.cone
  designs {U A M ϰ H Z t V D N F} (u : Counts ι d d₀) (h : IsApt R.toFooted (Subtype.val H) Z V D N ρ.b fun j : Bool => t • (cond j x.core (x.inner (ρ.lineTestList pick)))⁺) :
    Line.Levels R.along.lines (polarisationWithoutLines R H) H → IsSlow mid U A M ϰ H → IsFast mid R (ρ.lineTestList pick) x (exp s) M Z t → (∃ ν > (0 : ℝ), Z - ν • B ∈ R.map.base.cone) → F ∈ R.map.base.cone →
      (∃ K : ℝ, K • Z - F ∈ R.map.base.cone) → IsDesigned u (ρ.lineTestList pick) r.X h F

variable {ι X₀} in
theorem kills_last {Q V E : Type} [Graph.Meets 1 Q] [Fintype V] [AddCommGroup E] [Module ℚ E] [Countable E] {M : Summit.Model Q 2} {Y : M.Over} {f : Line.Product ι X₀ X} {H₀ H}
    {W : Line.Widths ι d₀ d} {L : Line.Levels f.lines H₀ H} {Λ : Degrees (Wild.Base.ConstantUltraPower Y) (Wild.Base.Fn Y)} {deg : V → Deg H₀} {F : Λ.Frame fun v w => Line.sectionsOfDegree X₀ H₀ (deg w - deg v)}
    {σ : Line.Scalars f E F.act} {val} {b : Scales.Band P} {x : Bool → Scales.Point b} {r : Line.PrimeToPointPath Y σ.Ω σ.ord val x} (c : r.Classes W L σ)
    (sec : σ.HasOrders (S := Wild.Base.surface Y ⊤) val) (j D₀) : (r.X j).Kills d D₀ (c.nil true) := c.last.nil sec j

variable (w)

set_option maxHeartbeats 1600000 in
theorem exists_tiltsAt (two : 2 ≤ d) : ∃ u : Counts ι d d₀, ∀ N, ∀ᶠ K in atTop, ∃ N' ≥ 1, ∃ c ≥ (0 : ℝ), ∀ M (U : (convex P).Convex) (s : ℚ) ρ pick, ∀ a ≥ 0,
    (∀ x, Rig.IsTrue ρ x → ∃ᶠ guides in atTop, Nonempty (PointGeometry ι X₀ turn mid g ρ pick x guides)) → ρ.HasLocalTestBound g pick U ∅ a →
      TiltsAt ι X₀ turn w mid u U N K N' c M s ρ pick ∅ (Lift.huge d ^ 2 * a) := by
  obtain ⟨m, wide, C₁, p₁, excess⟩ := Subquotient₃.exists_excess d
  have order := (Lift.numbers d).wide
  obtain ⟨C₂, p₂, rounds⟩ := Line.eventually_rounds ι d₀ d (L := m + 1) (by rw [Finset.mem_Icc]; omega)
  obtain ⟨W, short, rounds, le⟩ : ∃ W : Line.Widths ι d₀ d, W.N ≤ W.z.N ∧ Line.HasRounds ι d₀ d (m + 1) W.N C₂ ∧ m ≤ W.N := by
    obtain ⟨⟨e, e0, pencils⟩, a, a1, lands⟩ := And.intro (Line.eventually_pencils ι d₀ d (L := (Lift.numbers d).N + 1) (by rw [Finset.mem_Icc]; omega)) (Line.eventually_lands ι d₀ d)
    obtain ⟨N, pencils, lands, big⟩ := (pencils.and (lands.and (rounds.and (eventually_ge_atTop m)))).exists
    obtain ⟨z, le⟩ := Line.exists_sizes d₀ d (Fintype.card ι) N
    exact ⟨⟨_, N, z, ⟨e, e0, pencils⟩, ⟨a, a1, lands⟩, Nat.lt_succ_self _, by have := big.2; omega, .inl le⟩, le, big⟩
  obtain ⟨⟨_, _, N₀, o, c₀, far, c0⟩, (rfl : _ = W.z), (rfl : _ = m + 1), tilts⟩ := exists_tilts X₀ turn w W.z (W := m + 1) (by have := W.far; omega) W.N
  let u : Counts ι d d₀ := ⟨W.z, m + 1, N₀, o, c₀, far, c0⟩
  refine ⟨u, fun N => (tilts N).mono fun K => .imp fun N' => .imp_right <| .imp fun c => .imp_right fun tilts M U s ρ pick a a0 ways cheap x real A _ => ?_⟩
  obtain ⟨guides, ⟨R, serves, rfl, S, y, widens, r, node, special, charts, B, mem, poles, designs⟩, cheap⟩ := ((ways x real).and_eventually cheap).exists
  refine ⟨R, serves, rfl, y, widens, B, mem, ?_⟩
  filter_upwards [special, cheap _ ‹_› ‹_›, r.eventually_fine (ρ.areFat pick) S.blank.unit (exp s)⁻¹.toNNReal,
    eventually_all.2 fun e => polars_mem (Tests.Space.mem_div (Y := convex P) (R.map.base.convex (pole_mem R e)))] with H special cheap fine ends slow Z t fast ample τ _ _ deg h size
  let L := levels R h.large slow.middle ends; let cone := R.map.base.cone
  have cm := R.along.hom.isPull.convex (R.along.convex (Divisors.majorant_mem (P := P)))
  have above {V V' : P → ℝ} (p : IsConvex V) (q : IsConvex V') (e : U.1 + ρ.b.U = V + V') : IsConvex (H.1 - V) :=
    isConvex_congr (isConvex_add₂ (isConvex_add₂ slow.above (show IsConvex (_ ∘ middle R.along.toProduct) from cm)) (isConvex_add₂ p (isConvex_smul q 2))) (by rw [e]; module)
  have lines y (m : y ∈ ρ.lineTestList pick) := (ρ.mem_lineTestList serves pick).1 (List.mem_map_of_mem m)
  have broad := L.isBroad (exp_pos s) lines (above ρ.b.convex.1 U.2 (add_comm ..)) ρ.above.1; have late := L.eventually_bound_of_no_annihilator W.z rfl
  obtain ⟨cls⟩ := Classical.nonempty_pi.2 fun e => fine.classes e (F := X.self.all) (y := fun i k => S.blank.x ((k : ℚ)⁻¹ • r.φ e i)) (δ := (W.N : ℝ)⁻¹) (Transport.Frame.moves X.self H)
    (fun i k _ => ord_root S _ k ▸ S.blank.monomial ((k : ℚ)⁻¹ • r.φ e i)) L.ample (inv_pos.2 (Nat.cast_pos.2 (by have := W.le; omega)))
  have up := raise_le (cls false)
  have rest (n : ℕ) y (m : y ∈ ρ.lineTestList pick) : IsConvex ((L.pol n).1 - (4 ^ n / exp s) • (y.υ ⊔ 0)) :=
    isConvex_congr (isConvex_add₂ ((broad n).long y m) (Divisors.sup_mem (Divisors.unit_mem y.unit) IsConvex.zero)) (by rw [Real.coe_toNNReal _ (by positivity)]; module)
  replace cheap := cheap (above U.2 ρ.b.convex.1 rfl) (fine.works false _) (E := fun n => (cls false).D.raise (L.pol n) (up n)) (𝒦 := ∅) (fun n => ⟨pol_sub L n, rest n⟩)
    fun n V Q has => ⟨special V Q (((cls false).cuts.raise (up n)).has.1 has), fun _ _ => False.elim⟩
  have scale := Line.PrimeToPointPath.eventually_scale (L := L) (lineTestList := ρ.lineTestList pick) (y := .finite _ ‹_› ‹_›) (D := fun n => (cls false).D.raise (L.pol n) (up n)) (fun _ => rfl)
    (Real.toNNReal_pos.2 (inv_pos.2 (exp_pos s))) (mul_nonneg (pow_nonneg (exp_pos s).le _) a0) cheap
  obtain ⟨σ, σ0, plus, minus⟩ := (scale.and ((continuous_neg.tendsto' 0 0 neg_zero).eventually scale)).exists_gt
  have := @Fintype.ofFinite _ (r.finite true)
  let far := recast (V := y.core) (cls true) r.ends.2.symm
  have tiny i : ∃ ν > (0 : ℝ), Z - ν • (-S.blank.ord (r.φ true i) ⊔ 0) ∈ cone := by
    obtain ⟨⟨a, a0, p⟩, b, b0, q⟩ := And.intro ample (poles i).2
    exact ⟨a * b, mul_pos a0 b0, by simpa only [smul_sub, smul_smul, sub_add_sub_cancel] using add_mem p (cone.smul_mem a0.le q)⟩
  obtain ⟨j₀, deep⟩ := eventually_atTop.1 <| eventually_extras far h.mem (fun _ => ⟨C.chained.pull _ ∘ S.σ, (S.blank_ord ⊤ _).trans (S.link_pull ⊤ _)⟩) fun i => ⟨(poles i).1, tiny i⟩
  refine ⟨_, L, rfl, fun γ ⟨γ0, γ1⟩ => ⟨j₀, fun ε ε0 => ?_⟩⟩
  have long : Z - γ • ∑ i, |R.along.υ i| ∈ cone := by convert add_mem fast.ends (cone.smul_mem (sub_nonneg.2 γ1) (ends_mem R)) using 1; module
  have middle := isMiddle R h.large slow.middle slow.twice
  rw [mul_left_comm]
  refine (tilts (δ := R.lowering) h deg slow.middle slow.twice (by simp) γ0.le long (by positivity)
    (fun _ T p q O l => T.hasScripts _ ⟨isConvex_smul (polarisationWithoutLines R H).2 _, (polarisationWithoutLines R H).2, H.2⟩ middle.large.nonneg (middle.large.imp fun _ k => ⟨k.1, k.2.trans
      (smul_le_smul_of_nonneg_left (le_smul_of_one_le_left middle.large.nonneg (Nat.one_le_cast.2 (by omega))) k.1.le)⟩) h.large p q)
    (fun j e => have corner := cornerDeg_mem R γ0.le long (N := N) (j := j) le_rfl e
      isWorthy (u := u) (M := W.M) (c := far) (Y := r.X) excess rounds ⟨p₁, p₂⟩ ⟨le, rfl⟩ W.le rfl late (r.takes · |>.2.regular)
        (fun F ratio j D₀ => by exact kills_last (W := W) (L := L) (F := F) (σ := { S.blank with ratio }) (r := r) cls S.blank_orders j D₀) (charts · _ (by simp))
        (fun i => (exists_poles far (tiny i)).imp fun _ => .imp_right R.map.base.convex) (designs u h L slow fast ample corner.1 ⟨_, corner.2⟩) σ0 fun e => ?_) size ε ε0).imp
    fun η₁ => .imp_right fun k e e0 => (k e e0).imp fun η => .imp_right fun k _ E _ _ _ _ _ p T q n' eq high => (k p T q n' eq fun i => deep _ (high i)).frequently.mono fun _ => (·.frequently)
  have scale : Line.PrimeToPointPath.IsScale _ _ _ L _ _ _ _ _ (cond e σ (-σ)) := e.rec minus plus
  refine isDecided (by cases e <;> simp [σ0.ne']) (by positivity) (fun n i V => ?_) fun {V _ _ F} ray ratio ne D₀ => ?_
  · fin_cases i
    · simpa only [mul_assoc (cond ..)] using! (far.cuts.raise (raise_le far n)).isTest (fine.works true _ V) (broad n) (scale.1 n)
    all_goals exact Lift.Support.isTest_zero _
  have := S.isHard
  exact Line.PrimeToPointPath.Classes.decides (W := W) (L := L) (σ := { S.blank with ratio }) (r := r) (ν := node) (ρ := ray) cls ⟨fine, S.blank_orders, late, broad, ⟨_, L.top_le (exp_pos s) lines⟩, ne,
    fun j => ⟨(Line.localFrame F (charts j _ (by simp))).isRing.tame, (Line.localFrame F (charts j _ (by simp))).isRing.tame⟩⟩ scale two D₀

end FormsAsCovers.Summit.Far.Short
