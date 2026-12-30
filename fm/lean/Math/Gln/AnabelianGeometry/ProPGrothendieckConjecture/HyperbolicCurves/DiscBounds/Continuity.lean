import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TaylorPolynomial.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Topology
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_norm_eval_sub_le_mul (s0 : S0) (hp : p ≠ 2) (A : Cu X Q) (O : OpenSubgroup Q) {G : X.Ω} (o : G ∈ A.LayerFunctionSet O.toSubgroup) (gr : ∀ V : A.P, G ∈ V.1) (V : A.P) :
    ∃ r > 0, ∃ M : ℝ, ∀ ρ b W, ‖ρ‖ ≤ r → A.LayerPlaceCondition O.toSubgroup V ρ b → A.IsNearbyPlace V ρ b W → ‖X.ev W G - X.ev V G‖ ≤ M * ‖ρ‖ := by
  have rc := co_rc0 A.mp O
  have ft : co_sub A.mp O.toSubgroup ≤ X.PointwiseFixingSubgroup {A.t} := fun _ hs => A.mp.ft hs.1
  obtain ⟨r, c, sh⟩ := ((padicSimpson_areEdgeRepresentatives p X hp).2.1 _ _ _ 0 1 rc ft).1 V.1 V.2
  have hm : ∀ W ∈ X.PP A.t A.Bᶜ, G - X.c (X.ev V G) ∈ W := fun W w => sub_mem (gr ⟨W, w⟩) (c_mem_valuationSubring w.1 _)
  have hj : G - X.c (X.ev V G) ∈ fixedFieldOfSubgroup (re_le rc ft) := sub_mem o ((fixedFieldOfSubgroup (re_le rc ft)).algebraMap_mem _)
  obtain ⟨M, hM⟩ := taylorPoly_bd hp rc ft sh hm
  have Z := ze_holds₂ p X hp _ _ _ _ _ _ _ M 1 rc ft sh hj hm hM (by rw [pow_one]; exact valuation_le_parameter_of_unramified (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0) (lp_cg padicSimpson_w0) hp rc ft V.2 hj (valuation_sub_placeValue_lt_one V.2.1 (gr V)))
  have r0 := norm_pos_iff.2 sh.1
  refine ⟨_, r0, M / ‖r‖, fun ρ b W le sq w => ?_⟩
  have e := (s0 p X hp Q A O ⊥ V ρ b sq fun s hs => by
    rw [Subgroup.mem_bot.1 hs]
    exact ⟨rfl, one_smul _ _, by rw [map_one]; rfl, fun g hg => by simpa using hg⟩).2.1 c (re_small sh sh.2.1 sq.1 le)
  have w1 : W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ c := e ▸ w
  have := Z W ⟨PP_mono (Metric.closedBall_subset_closedBall le) w1.1, w1.2⟩
  rw [pow_one, pow_one, place_ev_sub W.2.1 (gr W) (c_mem_valuationSubring W.2.1 _), placeValue_const W.2.1] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ r0]
  exact this.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 w1.1.2.2) ((norm_nonneg _).trans (hM _ sh.2.1)))
end
theorem independenceIsOpen_of (hR : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.GeneratorsAndCharacterOnLine) (s0 : ProPGrothendieck.HyperbolicCurves.S0) : ProPGrothendieck.HyperbolicCurves.IndependenceIsOpen := by
  classical
  intro p _ X hp Q _ _ _ _ _ _ A O tg m V h6
  obtain ⟨-, n, -, -, G, -, lw, -⟩ := hR.2.2.2.1 p X hp Q A tg O
  let E := {z : Qb p × (Fin m → X.Ω) × (Fin m → A.P) // ∀ j, A.LayerPlaceCondition O.toSubgroup (V j) z.1 (z.2.1 j) ∧ A.IsNearbyPlace (V j) z.1 (z.2.1 j) (z.2.2 j)}
  let F : Filter E := comap (fun z => ‖z.1.1‖) (𝓝 0)
  have ct : ∀ f, A.Lw O.toSubgroup f → ∀ j, Tendsto (fun z : E => X.ev (z.1.2.2 j) f) F (𝓝 (X.ev (V j) f)) := fun f l j => by
    obtain ⟨r, r0, M, h⟩ := exists_norm_eval_sub_le_mul s0 hp A O.toOpenSubgroup l.1 l.2.1 (V j)
    have t : Tendsto (fun z : E => ‖z.1.1‖) F (𝓝 0) := tendsto_comap
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((t.eventually (ge_mem_nhds r0)).mono fun z hz => h _ _ _ hz (z.2 j).1 (z.2 j).2) ?_)
    simpa using t.const_mul M
  have key : ∀ᶠ z in F, A.I6 O.toSubgroup z.1.2.2 := by
    refine eventually_all.2 fun j => eventually_all.2 fun i => eventually_imp_distrib_left.2 fun nj => ?_
    let T := {a : Fin m // a = j ∨ a ∈ Set.range i}
    have : ∀ a : T, ∃ f, A.Lw O.toSubgroup f ∧ X.ev (V a) f ≠ 0 ∧ ∀ b : T, b ≠ a → X.ev (V b) f = 0 := fun a => by
      obtain ⟨f, l, ne, z⟩ := h6 a (fun k => if i k = a then j else i k) (by
        rintro ⟨k, hk⟩
        by_cases c : i k = a
        · exact nj ⟨k, c.trans (hk.symm.trans (if_pos c))⟩
        · exact c ((if_neg c).symm.trans hk))
      refine ⟨f, l, ne, fun b nb => ?_⟩
      have nb' : b.1 ≠ a.1 := fun e => nb (Subtype.ext e)
      rcases b.2 with e | ⟨k, e⟩
      · obtain ⟨k, hk⟩ := a.2.resolve_left fun e' => nb' (e.trans e'.symm)
        have := z k
        rwa [if_pos hk, ← e] at this
      · have := z k
        rwa [if_neg (e ▸ nb'), e] at this
    choose f l ne z using this
    have t : Tendsto (fun y : E => (Matrix.of fun b a : T => X.ev (y.1.2.2 b) (f a)).det) F (𝓝 (Matrix.of fun b a : T => X.ev (V b) (f a)).det) :=
      ((continuous_id.matrix_det).tendsto _).comp (tendsto_pi_nhds.2 fun b => tendsto_pi_nhds.2 fun a => ct _ (l a) b)
    have d : (Matrix.of fun b a : T => X.ev (V b) (f a)) = Matrix.diagonal fun a : T => X.ev (V a) (f a) := by
      ext b a
      by_cases c : b = a
      · simp [c]
      · simp [c, z a b c]
    rw [d, Matrix.det_diagonal] at t
    refine (t.eventually_ne (Finset.prod_ne_zero_iff.2 fun a _ => ne a)).mono fun y hy => ?_
    obtain ⟨u, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hy)) (Pi.single ⟨j, Or.inl rfl⟩ 1)
    have e : ∀ b : T, X.ev (y.1.2.2 b) (∑ a, u a • f a) = (Pi.single ⟨j, Or.inl rfl⟩ 1 : T → Qb p) b := fun b => by
      have v := (y.1.2.2 b).2.1
      simp only [Algebra.smul_def]
      refine (place_ev_sum v _ _ fun a _ => mul_mem (c_mem_valuationSubring v _) ((l a).2.1 _)).trans (Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (congrFun hu b))
      rw [place_ev_c_mul v _ ((l a).2.1 _), mul_comm]; rfl
    refine ⟨∑ a, u a • f a, (lw _).2 (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ((lw _).1 (l a))), ?_, fun k => ?_⟩
    · rw [e ⟨j, Or.inl rfl⟩, Pi.single_eq_same]; exact one_ne_zero
    · exact (e ⟨i k, Or.inr ⟨k, rfl⟩⟩).trans (Pi.single_eq_of_ne (fun c => nj ⟨k, congrArg Subtype.val c⟩) _)
  obtain ⟨ε, e0, h⟩ := Metric.eventually_nhds_iff.1 (eventually_comap.1 key)
  exact ⟨ε / 2, half_pos e0, fun ρ b W le H => h (y := ‖ρ‖) (by rw [dist_zero_right, norm_norm]; linarith) ⟨(ρ, b, W), H⟩ rfl⟩
end ProPGrothendieck.HyperbolicCurves
