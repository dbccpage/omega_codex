import Gln.GaussianModel.FiniteCovers.Probes.TruncatedFlags

noncomputable section
namespace FiniteCoverTheory.Converse.Thick
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter

variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {y z : GaussianFoundations.Flag α} {y' z' : GaussianFoundations.Flag β} {R R' θ : ℝ}

abbrev Upto (R : ℝ) (y : GaussianFoundations.Flag α) : Prop := y.LawSupportedIn (Icc (-R) R)

theorem upto_mono (h : Upto R y) (l : R ≤ R') : Upto R' y := LawSupportedIn.mono h (Icc_subset_Icc (neg_le_neg l) l)

theorem upto_add [CompleteSpace α] (h : Upto R y) (k : Upto R' z) : Upto (R + R') (y + z) := by
  rw [Upto, LawSupportedIn, law_add]
  refine (ae_map_iff (by fun_prop) measurableSet_Icc).2 ?_
  filter_upwards [ae_fst y z h, ae_snd y z k] with p a b
  constructor <;> linarith [a.1, a.2, b.1, b.2]

abbrev levels (R : ℝ) : Measure ℝ := volume.restrict (Ioc (-R) R)

theorem levels_univ (p : 0 ≤ R) : (levels R).real univ = 2 * R := by simp [p, two_mul]

theorem levels_prod (p : 0 ≤ R) : ((levels R).prod (levels R)).real univ = 4 * R ^ 2 := by
  rw [← univ_prod_univ, measureReal_prod_prod, levels_univ p]; ring

theorem integrable_rk (y : GaussianFoundations.Flag α) (R) : Integrable (fun s => rk (y s)) (levels R) := (y.integral_above (-R)).1.mono_set Ioc_subset_Ioi_self

theorem integral_rk (e : rk (⊤ : α) = 1) (h : Upto R y) : ∫ s, rk (y s) ∂levels R = y.mean + R := by
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self, (y.integral_above _).2,
    integral_congr_ae (g := fun x => x + R) (Eventually.mono h fun x m => by simp; linarith [m.1]), integral_add y.integrable (integrable_const _)]
  · simp [Flag.mean, e]
  · intro t m; simpa using (lawSupportedIn_Icc_iff.1 h).2 t (not_le.1 fun l => m.2 ⟨m.1, l⟩)

theorem mean_sub (e : rk (⊤ : α) = 1) (e' : rk (⊤ : β) = 1) (h : Upto R y) (h' : Upto R y') :
    y.mean - y'.mean = ∫ s, (rk (y s) - rk (y' s)) ∂levels R := by
  rw [integral_sub (integrable_rk ..) (integrable_rk ..), integral_rk e h, integral_rk e' h']; ring

theorem integral_excess_levels (e : rk (⊤ : α) = 1) (h : Upto R y) (k : Upto R z) :
    Integrable (fun q => exc (y q.1) (z q.2)) ((levels R).prod (levels R)) ∧
      ∫ q, exc (y q.1) (z q.2) ∂(levels R).prod (levels R) = R ^ 2 + R * (y.mean - z.mean) - pair y z := by
  let f (q p : ℝ × ℝ) : ℝ := if q.1 ≤ p.1 ∧ p.2 < q.2 then 1 else 0
  have i : Integrable (Function.uncurry f) (((levels R).prod (levels R)).prod (joint y z)) :=
    .of_bound (Measurable.ite (by measurability) measurable_const measurable_const).aestronglyMeasurable 1
      (.of_forall fun x => by simp only [Function.uncurry, f]; split_ifs <;> simp)
  have a q : exc (y q.1) (z q.2) = ∫ p, f q p ∂joint y z := by
    rw [← joint_real_eq_excess, ← integral_indicator_one (by measurability)]; simp [f, indicator]
  simp only [a]
  refine ⟨i.integral_prod_left, ?_⟩
  rw [integral_integral_swap i, integral_congr_ae (g := fun p => (p.1 + R) * (R - p.2)), integral_quad y z 0 (-1) 0 R (-R) (R ^ 2), e]
  · ring
  filter_upwards [ae_fst y z h, ae_snd y z k] with p a b
  rw [show (f · p) = (Iic p.1 ×ˢ Ioi p.2).indicator 1 by ext; simp [f, indicator], integral_indicator_one (by measurability), measureReal_prod_prod,
    measureReal_restrict_apply measurableSet_Iic, measureReal_restrict_apply measurableSet_Ioi, Iic_inter_Ioc_of_le a.2, inter_comm, Ioc_inter_Ioi,
    max_eq_right b.1, Real.volume_real_Ioc_of_le a.1, Real.volume_real_Ioc_of_le b.2, sub_neg_eq_add]

theorem pair_sub (e : rk (⊤ : α) = 1) (e' : rk (⊤ : β) = 1) (h : Upto R y) (k : Upto R z) (h' : Upto R y') (k' : Upto R z') :
    pair y z - pair y' z' = R * (y.mean - y'.mean) + R * (z'.mean - z.mean) +
      ∫ q, (exc (y' q.1) (z' q.2) - exc (y q.1) (z q.2)) ∂(levels R).prod (levels R) := by
  obtain ⟨a, b⟩ := integral_excess_levels e h k
  obtain ⟨a', b'⟩ := integral_excess_levels e' h' k'
  rw [integral_sub a' a, b, b']; ring

theorem dist_le_integral_excess (e : rk (⊤ : α) = 1) (h : Upto R y) (k : Upto R z) (p : 0 ≤ θ) :
    dist y z ≤ 2 * (∫ s, exc (y s) (z (s - θ)) ∂levels R) + 2 * θ + z.mean - y.mean := by
  have a := integrates_excess₂ y (z.shift θ)
  have b := (integrates_dist y (z.shift θ)).unique ((a.mul 2).add (integrates_rk_sub (z.shift θ) y)) fun t => by rw [dist_eq_two_mul_excess]; ring
  rw [(a.on (S := Ioc (-R) R) (g := fun s => exc (y s) (z (s - θ))) measurableSet_Ioc fun t => ?_).2]
  · grw [dist_triangle_right y z (z.shift θ), b, Flag.dist_of_le (z.le_shift p), mean_shift, e]; linarith
  · by_cases m : t ∈ Ioc (-R) R
    · simp [m]
    rw [indicator_of_notMem m, excess_eq_zero₂, shift_apply]
    obtain l | l := le_or_gt t (-R)
    · exact le_top.trans ((lawSupportedIn_Icc_iff.1 k).1.ge.trans (z.step_le (by linarith)))
    · exact ((lawSupportedIn_Icc_iff.1 h).2 t (not_le.1 fun x => m ⟨l, x⟩)).trans_le bot_le

theorem add_apply_finite [CompleteSpace α] {A : Finset ℝ} (h : y.LawSupportedIn A) (z : GaussianFoundations.Flag α) (c) : (y + z) c = A.sup fun a => y a ⊓ z (c - a) := by
  refine (eq_of_le_of_rk_le (Finset.sup_le fun a _ => inf_le_add y z (by simp)) ?_).symm
  have k (A : Finset ℝ) : (joint y z).real {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2} ≤ rk (A.sup fun a => y a ⊓ z (c - a)) := by
    induction A using Finset.induction_on_min with
    | empty => simp
    | insert a A l ih =>
      obtain rfl | n := A.eq_empty_or_nonempty
      · simp only [Finset.insert_empty, Finset.mem_singleton, exists_eq_left, joint_and, Finset.sup_singleton, le_rfl]
      have x := measureReal_union_add_inter' (μ := joint y z) (s := {p | a ≤ p.1 ∧ c - a ≤ p.2}) (t := {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2})
        ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd))
      have u : (joint y z).real {p | A.min' n ≤ p.1 ∧ c - a ≤ p.2} ≤
          (joint y z).real ({p | a ≤ p.1 ∧ c - a ≤ p.2} ∩ {p | ∃ a ∈ A, a ≤ p.1 ∧ c - a ≤ p.2}) := measureReal_mono fun p m =>
        have := l _ (A.min'_mem n); ⟨⟨this.le.trans m.1, m.2⟩, _, A.min'_mem n, m.1, by linarith [m.2]⟩
      have v : rk ((y a ⊓ z (c - a)) ⊓ A.sup fun a => y a ⊓ z (c - a)) ≤ rk (y (A.min' n) ⊓ z (c - a)) :=
        rk_mono (le_inf (inf_le_right.trans (Finset.sup_le fun b m => inf_le_left.trans (y.step_le (A.min'_le b m)))) (inf_le_left.trans inf_le_right))
      rw [joint_and] at x u
      simp only [Finset.exists_mem_insert, ofPred_or, Finset.sup_insert]
      linarith [rk_sup_add_inf (y a ⊓ z (c - a)) (A.sup fun a => y a ⊓ z (c - a))]
  grw [rk_add, ← k]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((ae_fst y z h).mono fun p m (l : c ≤ _) => ⟨_, m, le_rfl, by linarith⟩))

variable (α) in
theorem exists_grid {δ : ℝ} (p : 0 < δ) (r : 0 ≤ R) : ∃ (φ : ℝ → ℝ) (s : Score φ) (A : Finset ℝ), A.card ≤ 2 * R / δ + 2 ∧
    ∀ y : GaussianFoundations.Flag α, (y.comp φ s).LawSupportedIn A ∧ Upto (R + δ) (y.comp φ s) ∧ (Upto R y → y.comp φ s ≤ y ∧ y ≤ (y.comp φ s).shift δ) := by
  have m x : max (min x R) (-R) ∈ Icc (-R) R := ⟨le_max_right .., max_le (min_le_right ..) (by linarith)⟩
  have s := score_round_of_nonneg p.le R
  refine ⟨_, s, (Finset.Icc ⌊δ⁻¹ * -R⌋ ⌊δ⁻¹ * R⌋).image fun k : ℤ => δ * k, ?_, fun y =>
    ⟨lawSupportedIn_comp _ _ (Finset.measurableSet _) fun x => ?_, lawSupportedIn_comp _ _ measurableSet_Icc fun x => ?_, fun h => ?_⟩⟩
  · have := congrArg (Int.cast (R := ℝ)) (Int.card_Icc_of_le (a := ⌊δ⁻¹ * -R⌋) (b := ⌊δ⁻¹ * R⌋) (Int.le_add_one (by gcongr; linarith)))
    push_cast at this
    grw [Finset.card_image_le, this, Int.floor_le (δ⁻¹ * R), ← Int.sub_one_lt_floor (δ⁻¹ * -R)]; apply le_of_eq; ring
  · exact Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨by grw [← (m x).1], by grw [(m x).2]⟩)
  · obtain ⟨a, b⟩ := round_mem p R x
    exact ⟨by linarith [(m x).1], by linarith [(m x).2]⟩
  have k {φ ψ} (a : Score φ) (b : Score ψ) (l : ∀ x ∈ Icc (-R) R, φ x ≤ ψ x) : y.comp φ a ≤ y.comp ψ b := by
    have ⟨_, _⟩ := And.intro a.mono.measurable b.mono.measurable
    rw [le_iff_ae, joint_comp, joint_self, Measure.map_map (by fun_prop) (by fun_prop)]
    exact (ae_map_iff (by fun_prop) (measurableSet_le measurable_fst measurable_snd)).2 (Eventually.mono h l)
  have l x (m : x ∈ Icc (-R) R) : Flag.round δ R x ∈ Ioc (x - δ) x := by simpa only [min_eq_left m.2, max_eq_left m.1] using round_mem p R x
  constructor
  · simpa using k s .id fun x m => (l x m).2
  · rw [shift, comp_comp]; simpa using k .id ((Score.add δ).comp s) fun x m => by linarith [(l x m).1]

end FiniteCoverTheory.Converse.Thick
