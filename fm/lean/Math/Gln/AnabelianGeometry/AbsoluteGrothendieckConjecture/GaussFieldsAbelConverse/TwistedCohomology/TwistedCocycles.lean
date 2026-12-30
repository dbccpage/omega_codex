import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt Filter Topology

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

theorem coords_add₂ {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) {I : Type} {b : I → CC} {co : I → CC → CC}
    {M : ℝ} (hC : Coords A b co M) {f g : CC} (hf : f ∈ S.FF) (hg : g ∈ S.FF) (i : I) :
    co i (f + g) = co i f + co i g := by
  obtain ⟨h1, h2, -⟩ := hC.2.1 f hf
  obtain ⟨h3, h4, -⟩ := hC.2.1 g hg
  refine (hC.2.2 _ (fun i => co i f + co i g) (fun i => S.C'.add_mem (h1 i).1 (h3 i).1) ?_ i).symm
  simpa only [add_mul] using h2.add h4

theorem norm_coords_sub_le {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) {I : Type} {b : I → CC} {co : I → CC → CC}
    {M : ℝ} (hC : Coords A b co M) {f g : CC} (hf : f ∈ S.FF) (hg : g ∈ S.FF) (i : I) :
    ‖co i f - co i g‖ ≤ M * ‖f - g‖ := by
  have := coords_add₂ A hC (S.FF.sub_mem hf hg) hg i
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]
  exact ((hC.2.1 _ (S.FF.sub_mem hf hg)).1 i).2

theorem tateTwistH1VanishingCompletion_of_cp (hR : RestrictionStatement) (hT : CompletedExtensionIsCZero) (hH : TateTwistH1VanishingCp) : TateTwistH1VanishingCompletion := by
  intro p _ CC _ _ _ _ _ S A res V m c hp3 hres hV hVr hm hc hF hco
  obtain ⟨-, hzp, -, -, hall⟩ := hR p CC S A
  obtain ⟨hst, -, -, -, -, -⟩ := hall res hres
  obtain ⟨I, b, co, M0, hC0⟩ := hT p CC S A
  set M : ℝ := max M0 1 with hMd
  have hM : 0 < M := lt_max_of_lt_right one_pos
  have hC : Coords A b co M := ⟨fun i => ⟨(hC0.1 i).1, (hC0.1 i).2.trans (le_max_left _ _)⟩,
    fun f hf => ⟨fun i => ⟨((hC0.2.1 f hf).1 i).1, ((hC0.2.1 f hf).1 i).2.trans
      (by gcongr; exact le_max_left _ _)⟩, (hC0.2.1 f hf).2⟩, hC0.2.2⟩
  have hz : ∀ (i : I) (u : padicInertiaSubgroup p), u ∈ V → ∃ z : ℂ_[p], A.io z = co i (c u) := fun i u hu =>
    (A.memIffMemRangeEmbedding _).1 ((hC.2.1 _ (hF u hu)).1 i).1
  choose! z hz using hz
  have hy : ∀ i, ∃ y : ℂ_[p], ∀ u ∈ V,
      z i u = zc p ((inertiaCyclotomicChar p u ^ m : ℤ_[p]ˣ) : ℤ_[p]) * u • y - y := by
    intro i
    refine hH p V m (z i) hp3 hV hm ?_ ?_
    · intro u hu
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have h1 := ((tendsto_iff_norm_sub_tendsto_zero.1 (hc u hu)).const_mul M)
      rw [mul_zero] at h1
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
      filter_upwards [self_mem_nhdsWithin] with u' hu'
      rw [← A.io_norm, map_sub, hz i u' hu', hz i u hu]
      exact norm_coords_sub_le A hC (hF u' hu') (hF u hu) i
    · intro u hu u' hu'
      obtain ⟨σ, rfl⟩ := hVr u hu
      obtain ⟨τ, rfl⟩ := hVr u' hu'
      apply A.io.injective
      rw [hz i _ (V.mul_mem hu hu'), hco σ τ hu hu', map_add, map_mul, hz i _ hu, ← hres,
        hz i _ hu', hzp, ← coord_const_mul_aut A hres hC σ _ (hF _ hu') i]
      refine coords_add₂ A hC (hF _ hu) (S.FF.mul_mem ?_ (hst σ _ (hF _ hu'))) i
      exact constants_mem_FF S _ ((A.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)
  choose y hy using hy
  obtain ⟨cT, hcT⟩ := AbsoluteGrothendieck.AbelRelationTateTwists.U.tate_bound_cyclotomic_twist_of_ne_zero hp3 hm V hV
  have hcomp : IsCompact (c '' V) :=
    ((V.isClosed_of_isOpen hV).isCompact).image_of_continuousOn hc
  have hsm : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ u ∈ V, ‖z i u‖ ≤ ε := by
    intro ε hε
    obtain ⟨T, hTs, hTf, hcov⟩ := finite_cover_balls_of_compact hcomp
      (show 0 < ε / 2 / M by positivity)
    have h1 : ∀ᶠ i in cofinite, ∀ t ∈ T, ‖co i t‖ < ε / 2 :=
      (eventually_all_finite hTf).2 fun t ht => by
        obtain ⟨u, hu, rfl⟩ := hTs ht
        exact (hC.2.1 _ (hF u hu)).2.2.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [h1] with i hi u hu
    obtain ⟨t, ht, hb⟩ := Set.mem_iUnion₂.1 (hcov ⟨u, hu, rfl⟩)
    obtain ⟨u', hu', rfl⟩ := hTs ht
    rw [← A.io_norm, hz i u hu]
    have h2 := norm_coords_sub_le A hC (hF u hu) (hF u' hu') i
    have h3 : M * ‖c u - c u'‖ ≤ ε / 2 := by
      rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hM] at hb
      linarith
    have h4 := norm_add_le (co i (c u) - co i (c u')) (co i (c u'))
    rw [sub_add_cancel] at h4
    linarith [hi _ ht]
  have hten : Tendsto (fun i => A.io (y i) * b i) cofinite (𝓝 0) := by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    set B : ℝ := (p : ℝ) ^ (((0 : ℕ) : ℝ) + cT) with hB
    have hB0 : 0 < B := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    filter_upwards [hsm (ε / 2 / M / B) (by positivity)] with i hi
    have h1 := hcT 0 (y i) _ (fun σ hσ _ => by rw [rankOneBaseCp_iota, ← hy i σ hσ]; exact hi σ hσ)
    rw [norm_mul, A.io_norm]
    calc ‖y i‖ * ‖b i‖ ≤ B * (ε / 2 / M / B) * M := by gcongr; exact (hC.1 i).2
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  obtain ⟨Y, hY⟩ := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hten
  have hyC : ∀ i, A.io (y i) ∈ S.C' := fun i => (A.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩
  have hYF : Y ∈ S.FF := (isClosed_FF S).mem_of_tendsto hY
    (Eventually.of_forall fun s => S.FF.sum_mem fun j _ =>
      S.FF.mul_mem (constants_mem_FF S _ (hyC j)) (A.H_le (hC.1 j).1))
  refine ⟨Y, hYF, fun σ hσ => ?_⟩
  refine (hC.2.1 _ (hF _ hσ)).2.1.unique ?_
  have h4 := ((hY.map σ.1.toAddMonoidHom (continuous_isometricAutFixing₃ σ)).mul_left
    (S.zp ((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p) ^ m : ℤ_[p]ˣ) : ℤ_[p]))).sub hY
  refine h4.congr_fun ?_
  intro i
  change co i (c (res σ)) * b i = _ * σ.1 (A.io (y i) * b i) - _
  rw [← hz i _ hσ, hy i _ hσ, map_mul, σ.2.2 _ (hC.1 i).1, hres, hzp, map_sub, map_mul]
  ring

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
