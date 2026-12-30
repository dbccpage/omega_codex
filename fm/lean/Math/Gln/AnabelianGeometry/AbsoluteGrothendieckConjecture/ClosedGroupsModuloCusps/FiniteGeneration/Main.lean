import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.FiniteGenerationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.FiniteGeneration.RegularSingularSolutions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.FiniteGeneration.PrincipalIdealRing

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SolutionFiniteGeneration
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Matrix
noncomputable section

theorem fg_low {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {m k : ℕ}
    (A : Matrix (Fin k) (Fin k) (PS m CC)) (x : CC) : ∃ N : ℕ, ∀ w : Fin k → PS m CC,
    (∀ i, WeightedEulerOperator (Fin.cons 1 0) (w i) + (A *ᵥ w) i = C x * X 0 * w i) →
    (∀ n, n < N → ∀ i, firstVariableCoeff n (w i) = 0) → w = 0 := by
  haveI : CharZero (MvPowerSeries (Fin m) CC) := algebraRat.charZero _
  obtain ⟨N, hN⟩ := fg_inj (A.map (finSuccEquiv CC m))
  refine ⟨N, fun w hw h0 => ?_⟩
  have := hN (finSuccEquiv CC m (C x)) (fun i => finSuccEquiv CC m (w i)) (fun i n => ?_) h0
  · funext i
    exact (finSuccEquiv CC m).injective (by rw [congrFun this i]; simp)
  · have h1 := congrArg (fun f => PowerSeries.coeff n (finSuccEquiv CC m f)) (hw i)
    simp only [map_add, map_mul, finSuccEquiv_X_zero, mulVec, dotProduct, map_sum] at h1
    rw [← h1, map_sum]
    congr 1
    exact (firstVariableCoeff_euler n (w i)).symm

theorem fg_Fg (p : ℕ) [Fact p.Prime] : Fg_Cut p := by
  classical
  intro CC _ _ _ _ _ io m h k k' β r x A L E hm hL hG hE
  have G := BoundedConnection.rg_of_lin_of_gen hL hG
  obtain ⟨B, hB⟩ := G.bdd
  have hr : ∀ i, 0 < r i := fun i => (hG i).1
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  obtain ⟨Q⟩ := LeafAlmostInvariantDescent.LineCoordinates.productCoordinatesExist_holds p CC io m h β hL
  let R := holomorphicSubringOfExpAdd β r hr' expSeries_mul_expSeries G.add
  let O : Subring (MvPowerSeries (Fin m) CC) := R.comap tailSeriesInclusion
  haveI : IsPrincipalIdealRing O := fg_pid io hm hL hG O fun f => Iff.rfl
  obtain ⟨N, hN⟩ := fg_low A x
  have hE0 : (0 : Fin k → PS m CC) ∈ E := by
    rw [hE]
    exact ⟨fun _ => R.zero_mem, mulVec_zero _, fun i => by simp [seriesEuler_zero]⟩
  have hEa : ∀ u ∈ E, ∀ v ∈ E, u + v ∈ E := by
    rw [hE]
    rintro u ⟨h1, h2, h3⟩ v ⟨h4, h5, h6⟩
    refine ⟨fun i => R.add_mem (h1 i) (h4 i), by rw [mulVec_add, h2, h5, add_zero], fun i => ?_⟩
    rw [mulVec_add, Pi.add_apply, Pi.add_apply, seriesEuler_add]
    linear_combination h3 i + h6 i
  have hEs : ∀ (o : O), ∀ v ∈ E, tailSeriesInclusion o.1 • v ∈ E := by
    rw [hE]
    rintro o v ⟨h4, h5, h6⟩
    refine ⟨fun i => R.mul_mem o.2 (h4 i), by rw [mulVec_smul, h5, smul_zero], fun i => ?_⟩
    rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, seriesEuler_mul, euler_tailSeriesInclusion]
    linear_combination tailSeriesInclusion o.1 * h6 i
  choose c hc0 hc using exists_holomorphic_bound_firstVariableCoeff hr (additiveForm_apply_zero G.add 0) (hB 0)
  let W : Submodule O (Fin N × Fin k → O) :=
    { carrier := {v | ∃ w ∈ E, ∀ t, (v t).1 = firstVariableCoeff t.1 (w t.2)}
      zero_mem' := ⟨0, hE0, fun t => by simp [firstVariableCoeff]⟩
      add_mem' := by
        rintro u v ⟨u', h1, h2⟩ ⟨v', h3, h4⟩
        refine ⟨u' + v', hEa _ h1 _ h3, fun t => ?_⟩
        rw [Pi.add_apply, Subring.coe_add, h2, h4]
        simp [firstVariableCoeff]
      smul_mem' := by
        rintro o v ⟨v', h3, h4⟩
        refine ⟨_, hEs o _ h3, fun t => ?_⟩
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Subring.coe_mul, h4, firstVariableCoeff_tailSeriesInclusion_mul] }
  obtain ⟨q, b, d, la, hb, hW⟩ := exists_smithNormalForm_generators W
  choose e he he' using fun j => (hb j).1
  choose C1 hC1 hdiv using fun j => fg_div Q hG (d := tailSeriesInclusion (d j).1) (d j).2 fun h0 =>
    (hb j).2 (Subtype.ext (tailSeriesInclusion_injective (h0.trans (map_zero _).symm)))
  choose La hLa using fun j t => (la j t).2
  let C2 : Fin q → ℝ := fun j => ∑ t : Fin N × Fin k, |La j t| * c t.1
  have hn : ∀ j (t : Fin N × Fin k), 0 ≤ |La j t| * c t.1 := fun j t => mul_nonneg (abs_nonneg _) (hc0 _)
  have hC2 : ∀ j, 0 ≤ C2 j := fun j => Finset.sum_nonneg fun t _ => hn j t
  refine ⟨q, e, ∑ j, C1 j * C2 j, Finset.sum_nonneg fun j _ => mul_nonneg (hC1 j) (hC2 j), he,
    fun w hw K hK hwK => ?_⟩
  let v : Fin N × Fin k → O := fun t => ⟨firstVariableCoeff t.1 (w t.2), ⟨_, hc _ _ K hK (hwK t.2)⟩⟩
  obtain ⟨a, ha, had⟩ := hW v ⟨w, hw, fun _ => rfl⟩
  refine ⟨fun j => tailSeriesInclusion (a j).1, fun j => ?_, ?_⟩
  · have h1 : HLe β r (tailSeriesInclusion (a j).1 * tailSeriesInclusion (d j).1) (C2 j * K) := by
      rw [← map_mul, ← Subring.coe_mul, had, AddSubmonoidClass.coe_finsetSum, map_sum]
      refine HLe_sum hr' _ _ fun t _ => ?_
      rw [Subring.coe_mul, map_mul]
      refine HLe_mono (HLe_mul hr' G.add (HLe_mono (hLa j t) (le_abs_self _)) (hc _ _ K hK (hwK t.2))) ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun t _ => hn j t) (Finset.mem_univ t)) hK
    refine HLe_mono (hdiv j _ (a j).2 _ (mul_nonneg (hC2 j) hK) h1) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => mul_nonneg (hC1 j) (hC2 j)) (Finset.mem_univ j)) hK
  · have h1 : ∑ j, tailSeriesInclusion (a j).1 • e j ∈ E :=
      Finset.sum_induction _ (· ∈ E) (fun u v hu hv => hEa u hu v hv) hE0 fun j _ => hEs _ _ (he j)
    have h2 := hEa _ hw _ (hEs (-1) _ h1)
    rw [show tailSeriesInclusion (-1 : O).1 = -1 by simp, neg_one_smul, ← sub_eq_add_neg, hE] at h2
    refine sub_eq_zero.1 (hN _ h2.2.2 fun n hn i => ?_)
    have h3 := congrArg Subtype.val (congrFun ha (⟨n, hn⟩, i))
    rw [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum] at h3
    rw [Pi.sub_apply, Finset.sum_apply, firstVariableCoeff, map_sub, map_sub, map_sum, map_sum, sub_eq_zero]
    refine h3.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Subring.coe_mul, he']
    exact (firstVariableCoeff_tailSeriesInclusion_mul _ _ _).symm

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SolutionFiniteGeneration
