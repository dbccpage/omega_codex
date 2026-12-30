import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.OneFactor
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.NearSheaves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.FilteredMeans

namespace FormsAsCovers.Summit.Main
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology Fibres Choices
open FormsAsCovers.Summit.Near (meanAt)

variable {G : Given}

def _root_.UnramifiedPlaces.PotentialAutomorphy.Empty.NoSolution (U : Universe G) : Prop := ∀ (C : LieCover U.Λ) (f : _ → ℝ),
  (FormsAsCovers.Period.recurrence G.α (G.bad.eventually_cofinite_notMem.mono G.ramanujan)).Holds (C.q ∘ U.Fr) f → f = 0

open UnramifiedPlaces.PotentialAutomorphy.Empty (NoSolution Vanishes eventually_vanishes signals)

variable (G) in
theorem _root_.UnramifiedPlaces.PotentialAutomorphy.Empty.vanishes : ∀ᶠ C : Choices G in choices G, NoSolution C.toUniverse → Vanishes C.N C.Fr G.φ C.S := eventually_choices.2 fun X => by
  have good := G.bad.eventually_cofinite_notMem
  filter_upwards with k; filter_upwards with o; filter_upwards with N; filter_upwards with ε A
  have key : ∀ᶠ S in atTop, Tests.Cusp.IsTame N G.φ → NoSolution X.toUniverse → Vanishes N X.Fr G.φ S :=
    eventually_imp_distrib_left.2 fun tame => eventually_imp_distrib_left.2 fun null =>
      eventually_vanishes X.abs X.isTrue X.frob (Nat.le_of_succ_le G.rank) tame (good.mono G.form.satake) (good.mono G.ramanujan) null
  filter_upwards [key] with S key; filter_upwards with η; filter_upwards with κ K B
  exact .of_forall fun _ => .of_forall fun _ _ _ => key K.kit.suits.tame

theorem _root_.UnramifiedPlaces.PotentialAutomorphy.Empty.bounds_zero {P ι : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {w τ A} (h : F.Bounds w τ A) :
    F.Bounds w (fun _ => 0) A :=
  Fibres.bounds_mono ((congrArg (F.Bounds _ · _) (funext fun _ => zero_smul ..)).mp (h.smul (c := fun _ => 0) one_pos fun _ => by simp)) (one_mul _).le

theorem _root_.UnramifiedPlaces.PotentialAutomorphy.Empty.areTests_zero_of_areTests {P ι : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {𝓢 τ₁ t₂ τ₂}
    (h : Products.IsAffineTestFamily F 𝓢 τ₁ t₂ τ₂) : Products.IsAffineTestFamily F 𝓢 τ₁ (fun _ _ => 0) τ₂ :=
  ⟨h.mean, h.bounds.mono fun _ => .imp fun _ k ψ =>
    have z := UnramifiedPlaces.PotentialAutomorphy.Empty.bounds_zero ((k ψ).2.2 _ List.mem_cons_self)
    ⟨(k ψ).1, UnramifiedPlaces.PotentialAutomorphy.Empty.bounds_zero (k ψ).2.1, List.forall_mem_cons.2 ⟨z, List.forall_mem_cons.2 ⟨(k ψ).2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self),
      List.forall_mem_singleton.2 (by simpa only [LinearMap.zero_comp] using z)⟩⟩⟩⟩

variable (G) in
theorem _root_.UnramifiedPlaces.PotentialAutomorphy.Empty.far_zero : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], NoSolution C.toUniverse → ∀ (Θ), ∀ᶠ r in atTop, ∀ᶠ j in atTop, ∀ {R₁}, IsConvex R₁ →
    ∀ (A : C.FilterPositions) a, ∃ (first : A.First a) (p : _),
    (∀ᶠ H in polars C.Top, A.BoundsProfileTests p 2 H ((C.polytope Θ r j + R₁) ∘ C.place 1) (C.farPoints 1) first.test) ∧ ∀ᶠ j₂ in atTop, ∀ {R}, IsConvex R → ∀ 𝓛, 0 ∈ 𝓛 →
      ∃ Φ : A.FarTestFamily a 𝓛, Φ.first = first ∧ ∃ p, ∀ᶠ H in polars C.Top, ∀ F : C.Frame ![C.polytope Θ r j₂ + R, C.polytope Θ r j + R₁] H, F.Has p →
        Products.IsAffineTestFamily F.frame A.profiles (F.τ₁ Φ) (F.t₂ Φ) (F.τ₂ Φ) := by
  filter_upwards [far G, UnramifiedPlaces.PotentialAutomorphy.Empty.vanishes G] with C far van _ null Θ
  replace van := van null
  filter_upwards [far Θ] with r far
  filter_upwards [far] with j far R₁ c₁ A a
  obtain ⟨first, p, borne, far⟩ := far c₁ A a
  refine ⟨first, p, borne, far.mono fun j₂ far R c 𝓛 z => ?_⟩
  obtain ⟨Φ, e, p, tests⟩ := far c .univ ⟨trivial, fun _ _ _ => .of_forall fun _ => trivial⟩
  have plan := Near.Top.suits (C.oneFactorWithLines (a 0)) ((C.lifting_side 0).andThen C.lifting_down)
  have sq := (plan.each _ List.mem_cons_self).1
  obtain ⟨second, zero⟩ : ∃ second : Flight C.dim C.N G.φ C.recurrence (FilterPositions.towerLevels C 0) ((C.oneFactorWithLines (a 0)).plan (C.side 0 ∘ C.down) C.bandData) (|A.y₁| + 1) 𝓛,
      ∀ ψ, second.test ψ = 0 := ⟨van.zero (x := (_, (a 0).1)) rfl sq Φ.second z, van.zero_test (x := (_, (a 0).1)) rfl sq Φ.second z⟩
  refine ⟨⟨Φ.first, second, Φ.both, Φ.plain, Φ.test_plain⟩, e, p, tests.mono fun H tests F has => ?_⟩
  have eq : F.t₂ (⟨Φ.first, second, Φ.both, Φ.plain, Φ.test_plain⟩ : A.FarTestFamily a 𝓛) = fun _ _ => 0 := funext fun ψ => funext fun n => by
    simp only [Choices.Frame.t₂, Choices.Frame.scaled, zero, Pi.zero_apply, smul_zero]
  rw [eq]
  exact UnramifiedPlaces.PotentialAutomorphy.Empty.areTests_zero_of_areTests (tests F has)

open UnramifiedPlaces.PotentialAutomorphy.Empty (far_zero)

set_option maxHeartbeats 1600000 in
variable (G) in
theorem _root_.UnramifiedPlaces.PotentialAutomorphy.Empty.tendsto_mean : ∀ᶠ C : Choices G in choices G, C.IsTied → NoSolution C.toUniverse → ∃ Φ : ℝ → ℝ, Continuous Φ ∧ HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧ ∀ A : C.FilterPositions,
    Tendsto (fun L => filtered A.weights (fun j => meanAt (fun 𝔭 => (∑ i, G.α 𝔭 i).re ^ 2) Φ (A.y₁ + j)) (2 * L)) (periodic C.S) (𝓝 0) := by
  obtain ⟨Θ, early, pieces⟩ := pieces G
  filter_upwards [grids G, inscribed G, roofed G, far_zero G, pieces, signals Θ early] with C _ inscribes roofed far pieces near tied null
  refine near.imp fun Φ ⟨cont, compact, one, near⟩ => ⟨cont, compact, one, fun A => Metric.tendsto_nhds.2 fun ε e => mem_iff_ultrafilter.2 fun 𝒰 le => ?_⟩
  obtain ⟨⟨𝓛, enough, near⟩, r, pos, far, pieces⟩ := And.intro (near A)
    ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually ((far null (Θ C)).and (pieces tied inscribes A)))).exists
  obtain ⟨B, g, κ, _, w, t, B0, total, products⟩ := Products.exists_signal_le C.dim le_rfl (Near.Second.width C.dim) (Near.Second.bound C.dim)
  obtain ⟨⟨i, -⟩, s, near⟩ := And.intro (Finset.exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)) (near r pos g)
  obtain ⟨β, β0, small⟩ := exists_pos_mul_lt e (∑ _ : Fin 2 → signs, 2 * B * (1 + (∑ k, |Near.Second.weights C.dim k|) * s))
  obtain ⟨j, far, ⟨n₁, R₁, poly₁, mem₁, pieces⟩, near⟩ := (far.and ((pieces β β0).and near)).exists
  obtain ⟨r₁, near⟩ := near _ _ poly₁ mem₁
  choose first p₁ borne far using far (C.total.isConvex poly₁) A
  obtain ⟨q, pieces, q0, products⟩ := ((pieces first r₁).and_eventually ((eventually_gt_atTop 0).and (products r₁))).exists
  choose C₀ one products using fun M : ℕ => products M
  choose η products pieces using fun M : ℕ => ((products M).and (pieces M _ (one M))).exists
  choose j₂ near far n R poly mem pieces using fun M => (near.and ((eventually_all.2 far).and (pieces M))).exists
  choose Ψ eq p far using fun M a => far M a (C.total.isConvex (poly M)) _ (enough a)
  choose p₂ pieces using fun M a => pieces M a _ _ (eq M a)
  have : Nonempty signs := ⟨1, by simp⟩
  choose pad has using fun M => exists_padding fun a => p₁ a + (p M a + p₂ M a)
  obtain ⟨H, above, big, borne, all⟩ := exists_polar_above C.top <| (eventually_all.2 borne).and <| eventually_countable_forall.2 fun M =>
    (near M _ _ (poly M) (mem M) (Ψ M) (pad M) 𝒰 le).and (eventually_all.2 fun a => (far M a).and (pieces M a))
  choose b bounds using fun a => (borne a).exists_bound q0
  obtain ⟨M, large⟩ := Finite.exists_le b
  obtain ⟨F, vertices, same, lim, full, lifts, k, low, K, stages⟩ := (all M).1 big
  replace has (a) := (has M F (fun _ => by simp [same, show Grand.Limit.IsConvex (0 : C.Top → ℝ) from .of_unit (zero_mem _)]) a).both.imp_right (·.both)
  replace bounds (a ψ) : F.frame.Bounds (Products.Lat.grid q 1 0 1) (F.τ₁ (Ψ M a) ψ) M := by
    rw [Choices.Frame.τ₁, eq]; exact Fibres.bounds_mono (bounds a F rfl (has a).1 ψ) (mod_cast large a)
  replace far (a) := ((all M).2 a).1 F (has a).2.1
  replace pieces (a) := ((all M).2 a).2 above F (has a).2.2 vertices full (bounds a) (far a)
  obtain ⟨δ, bound, o⟩ := ((eventually_all.2 fun a => products M vertices full (Products.hasRoofs_of_sliceHasRoof roofed _) (pieces a) β0 (bounds a) (far a) (lifts (a 0)) k low K).and
    (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨x, sum, stages⟩ := stages δ o
  have key (a) : ∃ S, Tendsto (x a) F.frame.𝒰 (𝓝 S) ∧ |S| ≤ β * (2 * B) * (1 + (∑ k, |Near.Second.weights C.dim k|) * s) := by
    obtain ⟨E, cone, signal⟩ := stages a
    choose S one le using fun σ => bound a (E σ) (cone σ).1 (cone σ).2.1 (Ψ M a).plain
    have lim (i) := ((one true i).sub (one false i)).congr (signal _)
    have e : S true i - S false i = ∑ l, w l * S true l - ∑ l, w l * S false l := by
      simp only [← Finset.sum_sub_distrib, ← mul_sub]
      rw [Finset.sum_congr rfl fun l _ => congrArg (w l * ·) (tendsto_nhds_unique (lim l) (lim i)), ← Finset.sum_mul, total, one_mul]
    refine ⟨_, lim i, ?_⟩
    grw [e, abs_sub, le true, le false, (cone true).2.2, (cone false).2.2]; exact le_of_eq (by ring)
  choose S each bound using key
  have lt : dist (∑ a, S a - 0) 0 < ε := by
    grw [Real.dist_0_eq_abs, sub_zero, Finset.abs_sum_le_sum_abs, bound]; exact lt_of_eq_of_lt (by rw [mul_rotate, ← Finset.sum_mul (a := β)]) small
  exact lim.frequently (((((tendsto_finsetSum _ fun a _ => each a).sub sum).congr fun _ => sub_sub_cancel ..).dist tendsto_const_nhds).eventually_lt_const lt).frequently |> 𝒰.frequently_iff_eventually.1

open UnramifiedPlaces.PotentialAutomorphy.Empty (tendsto_mean) in
theorem _root_.UnramifiedPlaces.PotentialAutomorphy.Empty.not_persists {U : Universe G} (null : NoSolution U) : ¬Persists fun 𝔭 => (∑ i, G.α 𝔭 i).re ^ 2 := by
  obtain ⟨S, h⟩ := exists_choices_le (Q := fun U => Prime.IsTied U.L G.n) (Q' := fun U => Prime.AreTied U.L G.n) U Prime.isUsual_isTied (Prime.isUsual_areTied U.abs)
    ((tendsto_mean G).mono fun _ h a b => h ⟨a, b⟩)
  refine Fibres.not_persists_rational (S := S) (fun _ => sq_nonneg _) fun δ pos => ?_
  obtain ⟨C, rfl, rfl, small, h⟩ := h (δ / 4) (by positivity)
  obtain ⟨⟨Φ, cont, compact, one, lim⟩, w, recovers⟩ := And.intro (h null) (C.recurrence.exists_weights C.frob.isChebotarev)
  refine ⟨w, Φ, cont, compact, one, fun y near avoids =>
    ((tendsto_id.const_mul_atTop' two_pos).mono_left (y := periodic C.S) inf_le_left).frequently (eventually_all.2 fun i => ?_).frequently⟩
  exact (lim ⟨w, recovers, y 0, y i, ⟨_, _, rfl, rfl⟩, near, (List.forall_mem_map (f := fun i => (y i : ℝ)) (l := [0, i])).2 fun i _ 𝔭 m j => by linarith [avoids i 𝔭 m j]⟩).eventually_le_const (by simp)

end FormsAsCovers.Summit.Main

namespace UnramifiedPlaces.PotentialAutomorphy

theorem s_empty : St_empty := fun _ _ h => Empty.not_persists h

end UnramifiedPlaces.PotentialAutomorphy
