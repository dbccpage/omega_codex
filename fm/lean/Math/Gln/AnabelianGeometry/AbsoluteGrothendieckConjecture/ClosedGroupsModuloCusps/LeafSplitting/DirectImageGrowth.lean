import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafSplitting.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.BoundedGrowth
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.S
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1 AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent AbsoluteGrothendieck.IwasawaAlgebraModules
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem directImageModuleExists_holds : DirectImageModuleExists p := fun _ Z _ _ W hW =>
  ⟨directImageModule Z W, m1_conn Z W hW.1, fun a x => ⟨m1_link_e Z W a x, sm_directImageModule_nabla Z W a x⟩⟩

variable (Z : LeafData₂ p m)

theorem exists_nabla_growth_level_zero (hN : CoordinateNormProperties p) (W : Z.M0) {lam ζ : Fin Z.M.h → ℂ_[p]} (h0 : IsLevelZeroQuotientModule Z lam ζ W) :
    ∃ la, 0 < la ∧ ∀ n (x : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) K,
    (∀ i, levelZeroBoundedFraction Z n 0 (x i) K) → ∀ i, levelZeroBoundedFraction Z n 0 (W.na Z.B.wt 0 x i) (la * K) := by
  obtain ⟨c, hc, hE⟩ := euler_norm_bound_level_zero Z
  obtain ⟨la, hA⟩ := h0.2.2
  refine ⟨max 1 (max c la), lt_max_of_lt_left one_pos, fun n x K hx i => ?_⟩
  have V := ultrametricNorm_levelZeroRing Z n 0
  have hK := nonneg_of_isBoundedFraction V (hx i)
  have hr := (m1_gen Z n 0 0).1
  have h1 := isBoundedFraction_mul V (fraction_bound_sK_inv Z V X_zero_mem_specializedHolomorphicRing) (fraction_bound_fractionEuler V Z.B.wt (mul_nonneg hc hr.le)
    (fun f hf => ⟨euler_mem_levelZeroRing Z n 0 f hf, hE n f hf⟩) (hx i))
  rw [(level_norms_X_zero Z n 0 hN).1] at h1
  have hq := mem_levelZeroRing_of_mem_higherLevelRing Z n 0 (specialize_q_mem_higherLevelRing Z n 0)
  have h2 : ∀ i j, levelZeroBoundedFraction Z n 0 (W.mK 0 W.A i j) la := fun i j =>
    ⟨_, _, specialize_mem_levelZeroRing Z n 0 (W.A_mem i j), Subring.pow_mem _ hq W.N, pow_ne_zero _ (specialize_q_ne_zero Z 0), by
      rw [map_pow, LeafModuleData.mK, Matrix.map_apply]; exact div_mul_cancel₀ _ (pow_ne_zero _ (toFraction_ne_zero (specialize_q_ne_zero Z 0))), by
      rw [ultrametricMulNorm_pow V hq, specialisation_zero, specialisation_zero]; exact hA n i j⟩
  refine isBoundedFraction_add V (isBoundedFraction_mono V h1 ?_) (isBoundedFraction_mono V (boundedFraction_mulVec V h2 hx i) ?_)
  · rw [show 1 / rd p Z.R Z.δ n 0 0 * (c * rd p Z.R Z.δ n 0 0 * K) = c * K by field_simp]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hK
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hK

theorem directImageBound_of_comparison_of_coordinateNorm (hC : ComparisonStatement p) (hN : CoordinateNormProperties p) : DirectImageBound p := fun m Z lam ζ W W' h0 h1 => by
  obtain ⟨la, hla, hna⟩ := exists_nabla_growth_level_zero Z hN W h0
  refine ⟨la, hla, fun n => ?_⟩
  have ok : FiniteEntriesLe n (0 : Fin m → ℕ∞) := fun i => Or.inr (by simp)
  obtain ⟨c, -, hc⟩ := exists_higherLevelBoundedFraction_matrix Z n 0 W' W'.e_mem
  obtain ⟨C, -, hs⟩ := sm_bounded Z hC ok
  obtain ⟨D, -, hD⟩ := higherLevelBoundedFraction_component Z hC ok
  refine ⟨D * (C * c), fun t j i => (coordinateBound_iff_boundedFraction Z.Q1 (hr := leafRadius_nonneg Z n 0) (hβ := levelExponent_add Z)).2 ?_⟩
  have q1 : ∀ t i, ∃ K, higherLevelBoundedFraction Z n 0 ((W'.na Z.B.wt 0)^[t] (fun l => W'.mK 0 W'.e l j) i) K := fun t => by
    induction t with
    | zero => exact fun i => ⟨c, hc i j⟩
    | succ t ih => rw [Function.iterate_succ_apply']; exact connection_preserves_level_fractions Z n 0 W' _ ih
  have q0 : ∀ t l, levelZeroBoundedFraction Z n 0 ((W.na Z.B.wt 0)^[t] (Z.sm 0 fun l => W'.mK 0 W'.e l j) l) (la ^ t * (C * c)) :=
    fun t => by
    induction t with
    | zero => simpa using hs _ c fun i => hc i j
    | succ t ih => rw [Function.iterate_succ_apply', pow_succ', mul_assoc]; exact hna n _ _ ih
  obtain ⟨⟨l, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  have q2 := q0 t l
  rw [← sm_nabla_iterate Z W W' h1] at q2
  have := hD _ (fun k => q1 t (finProdFinEquiv (l, k))) _ q2 k
  rwa [show D * (la ^ t * (C * c)) = D * (C * c) * la ^ t by ring] at this

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.S
