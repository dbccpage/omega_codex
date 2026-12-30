import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries Filter Topology
open scoped MvPowerSeries.WithPiTopology
theorem foxVectorStatement_holds : FX := by
  intro p _ Q _ _ _ _ _ _ g a b G _ hQ _ _ _ O h x χ _ ⟨o, sf, cχ, hχ⟩
  classical
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have : CompactSpace (SurfacePowerSeriesRing p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : TotallyDisconnectedSpace (SurfacePowerSeriesRing p h) := inferInstanceAs (TotallyDisconnectedSpace (_ → ℤ_[p]))
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map O.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  have dn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D := fun D c m => SurfaceGroupOuterActions.M.mk_dense hO sf D c (by rintro (i | i) <;> exact m _)
  have hX : ∀ {R : Type} [CommRing R] (ev : SurfacePowerSeriesRing p h →+* R) i, ev.toMonoidHom.comp χ (x i) - 1 = ev (X i) := fun ev i => by simp [hχ]
  have eq : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R) (ψ : O →* R), Continuous ev → Continuous ψ → (∀ i, ev (X i) = ψ (x i) - 1) → ev.toMonoidHom.comp χ = ψ :=
    fun ev ψ c d e => MonoidHom.ext (dn ((ev.toMonoidHom.comp χ).eqLocus ψ) (isClosed_eq (c.comp cχ) d) fun i => sub_left_injective ((hX ev i).trans (e i)))
  refine ⟨fun y => ?_, fun R _ _ _ _ ev c w => ⟨fun hw => ?_, ?_⟩, fun ψ c => ?_, fun I _ ψ c k => ?_⟩
  · let D : Subgroup O :=
      { carrier := Prod.fst '' {z : O × (_ → SurfacePowerSeriesRing p h) | IsSurfaceFoxVector x χ z.1 z.2}
        one_mem' := ⟨(1, 0), fun R _ _ _ _ ev _ c m => by simp [twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ m).2], rfl⟩
        mul_mem' := by
          rintro _ _ ⟨⟨u, α⟩, h1, rfl⟩ ⟨⟨v, β⟩, h2, rfl⟩
          exact ⟨(u * v, α + χ u • β), fun R _ _ _ _ ev k c m => by
            rw [(continuous_and_cocycle_of_mem_Zc₂ m).2, h1 R ev k c m, h2 R ev k c m]; simp [Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc, -Fintype.sum_sum_type], rfl⟩
        inv_mem' := by
          rintro _ ⟨⟨u, α⟩, h1, rfl⟩
          exact ⟨(u⁻¹, -(χ u⁻¹ • α)), fun R _ _ _ _ ev k c m => by rw [twistedCocycle_inv (continuous_and_cocycle_of_mem_Zc₂ m).2, h1 R ev k c m]; simp [Finset.mul_sum, mul_assoc, -Fintype.sum_sum_type], rfl⟩ }
    obtain ⟨⟨y, α⟩, hα, rfl⟩ := dn D (isClosedMap_fst_of_compactSpace _ (isClosed_of_closure_subset fun z hz R _ _ _ _ ev k c m =>
      closure_minimal (t := {z : O × (_ → SurfacePowerSeriesRing p h) | c z.1 = ∑ i, ev (z.2 i) * c (x i)}) (fun z (n : IsSurfaceFoxVector x χ z.1 z.2) => n R ev k c m) (isClosed_eq ((continuous_and_cocycle_of_mem_Zc₂ m).1.comp continuous_fst) (by fun_prop)) hz))
      (fun i => ⟨(x i, Pi.single i 1), fun R _ _ _ _ ev _ c _ => by simp [Pi.single_apply, apply_ite ev], rfl⟩) y
    refine ⟨α, hα, ?_⟩
    simpa [hχ] using (hα _ (.id _) continuous_id (fun u => χ u - 1) (Submodule.subset_span ⟨cχ.sub continuous_const, fun u v => by simp; ring⟩)).symm
  · let L : (_ → SurfacePowerSeriesRing p h) →+ R := .mk' (fun α => ∑ i, ev (α i) * w i) fun α β => by simp [add_mul, Finset.sum_add_distrib]
    have cL : Continuous L := by show Continuous fun α : _ → SurfacePowerSeriesRing p h => ∑ i, ev (α i) * w i; fun_prop
    have cR : Continuous L.rangeRestrict := cL.subtype_mk _
    have : CompactSpace L.range := isCompact_iff_compactSpace.1 (isCompact_range cL)
    have : T2Space (Multiplicative L.range) := inferInstanceAs (T2Space L.range)
    have td : TotallyDisconnectedSpace (Multiplicative L.range) := MarkedSurfaceGroups.totallyDisconnectedSpace_of_isOpenMap (AddMonoidHom.toMultiplicative L.rangeRestrict)
      (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (IsQuotientMap.of_surjective_continuous L.rangeRestrict_surjective cR)).isOpenMap cR
    have : TotallyDisconnectedSpace L.range := td
    refine exists_cocycle_with_values₂ (A := L.range) ?_ (c.comp cχ) ?_ hO sf (fun i => ⟨w i, Pi.single i 1, by simp [L, Pi.single_apply, apply_ite ev, -Fintype.sum_sum_type]⟩) (by simpa only [hX, Function.comp_def] using hw)
    · rintro v _ ⟨α, rfl⟩
      exact ⟨χ v • α, by simp [L, Finset.mul_sum, mul_assoc, -Fintype.sum_sum_type]⟩
    · simpa [Function.comp_def] using ((c.comp WithPiTopology.continuous_C).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)))
  · rintro ⟨c, m, rfl⟩
    have := twistedCocycle_rel (continuous_and_cocycle_of_mem_Zc₂ m).2 (x ∘ .inl) (x ∘ .inr)
    rw [sf.2.1, twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ m).2] at this
    simpa only [Function.comp, hX, SurfaceGroupOuterActions.mu] using this.symm
  · obtain ⟨ev, d, e⟩ := exists_continuous_eval_dualNumber (fun i => ψ (x i) - 1) fun i => by
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun y => (ψ y).fst) ⁻¹' Metric.ball 1 1)
        (Metric.isOpen_ball.preimage (TrivSqZeroExt.continuous_fst.comp c)) (by simp)
      obtain ⟨e, he⟩ := hO N.toSubgroup N.isOpen N.isNormal'
      have := N.isNormal'
      have := hN (N.toSubgroup.pow_index_mem (x i))
      rw [he, Set.mem_preimage, map_pow, TrivSqZeroExt.fst_pow, mem_ball_iff_norm] at this
      exact HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ this
    exact ⟨ev, d, eq ev ψ d c e⟩
  · obtain ⟨ev, d, e⟩ := exists_continuous_eval_mvPowerSeries (fun i => ψ (x i) - 1) fun i => by simp [k]
    exact ⟨ev, ⟨d, eq ev ψ d c e⟩, fun f ⟨f1, f2⟩ => continuous_eval_mvPowerSeries_ext f1 d fun i => by rw [e, ← hX, f2]⟩
end ProPGrothendieck.IR
