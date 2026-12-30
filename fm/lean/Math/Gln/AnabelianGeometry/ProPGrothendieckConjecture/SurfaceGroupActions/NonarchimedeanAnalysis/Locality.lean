import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ResidueClassEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Limits

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
theorem tuple_locality_of_discCoverCompactness (cpt : DiscCoverCompactness) : BoundedTupleLocality := by
  intro p _ C _ _ _ _ _ hp S Y m c dS hY b one lim
  obtain ⟨𝒴, h, cv⟩ := cpt p C hp S Y (Set.range fun i => {t | 1 / 2 ≤ ‖c i t‖}) dS hY fun E _ _ _ _ _ ξ pt => by
    obtain ⟨i, o⟩ := pt_fin pt (fun i t => 1 ≤ ‖c i t‖) one
    have l : 1 ≤ ‖ξ (c i)‖ := pt_le_norm o (isNormBoundedOn_mono (b i) Set.inter_subset_left) fun x m => m.2
    refine ⟨_, ⟨i, rfl⟩, fun F _ _ _ _ _ e ξ' ie pt' eq => ?_⟩
    have k := lim F _ ξ' (pt_map pt e.toRingHom ie e.commutes) (pt_mono pt' Set.sdiff_subset) (by rintro f rfl; exact eq.symm) i
    have u : ‖ξ' (c i)‖ ≤ 1 / 2 := pt_norm_le pt' fun x m => (not_le.1 m.2).le
    have : ‖e.toRingHom (ξ (c i))‖ = ‖ξ (c i)‖ := ie.norm_map_of_map_zero (map_zero e) _
    linarith
  refine ⟨𝒴, fun W w => ⟨(h W w).1, (h W w).2.1, ?_⟩, cv⟩
  obtain ⟨_, ⟨i, rfl⟩, s⟩ := (h W w).2.2
  exact ⟨i, fun t m => s m⟩

theorem loc_holds (mv : OutsideClosureIsMoved) (cpt : DiscCoverCompactness) (gluing₂ : ApproximationGlues) (cov : GluingOverCover) : BoundedFunctionLocality := by
  intro p _ C _ _ _ _ _ hp S Y c dS hY b lim
  refine ⟨b, fun ε ε0 => cov p C hp _ Y (gluing₂ p C hp S c ε dS) hY ?_⟩
  have bi : IsNormBoundedOn (id : C → C) (Y ∩ S) := by obtain ⟨M, h⟩ := exists_norm_le_of_isClosedDiscsLessOpenDiscs hY; exact ⟨M, fun t m => h t m.1⟩
  obtain ⟨𝒴, h, cv⟩ := cpt p C hp S Y {G | Gd c ε G} dS hY fun E _ _ _ _ _ ξ pt => by
    obtain ⟨_, hE⟩ := ac_up (E := E) hp
    have cl : ξ c ∈ closure ((IntermediateField.adjoin C {ξ id}).toSubfield : Set E) := by
      by_contra n
      obtain ⟨F, _, _, _, _, e, f, ie, jf, ag, ne⟩ := mv p E hE _ _ n
      let _ : NormedAlgebra C F := normedAlgebraOfIsometry₂ (e.comp (algebraMap C E)) (ie.comp (algebraMap_isometry C E))
      exact ne (lim F _ _ (pt_map pt e ie fun _ => rfl) (pt_map pt f jf fun x => (ag _ (IntermediateField.algebraMap_mem _ x)).symm)
        (by rintro f rfl; exact ag _ (IntermediateField.mem_adjoin_simple_self C _)))
    obtain ⟨y, my, d⟩ := Metric.mem_closure_iff.1 cl ε ε0
    obtain ⟨f, g, g0, rfl⟩ : ∃ f g : C[X], aeval (ξ id) g ≠ 0 ∧ y = aeval (ξ id) f / aeval (ξ id) g := by
      obtain ⟨f, g, e⟩ := (IntermediateField.mem_adjoin_simple_iff C y).1 my
      by_cases o : aeval (ξ id) g = 0
      · exact ⟨0, 1, by simp, by simp [e, o]⟩
      · exact ⟨f, g, o, e⟩
    refine ⟨{t | g.eval t ≠ 0 ∧ ‖c t - f.eval t / g.eval t‖ ≤ ε}, ⟨_, fun t m => (ratFunc_eval_div_polynomial (p := f) m.1).1, fun t m => by rw [(ratFunc_eval_div_polynomial m.1).2]; exact m.2⟩,
      fun F _ _ _ _ _ e ξ' ie pt' eq => ?_⟩
    have p1 := pt_mono pt' Set.sdiff_subset
    have k : e (ξ c) = ξ' c := lim F _ ξ' (pt_map pt e.toRingHom ie e.commutes) p1 (by rintro f rfl; exact eq.symm)
    have ev : ∀ q : C[X], ξ' (fun t => q.eval t) = e (aeval (ξ id) q) := fun q => by
      rw [← aeval_algHom_apply, ← eq]; exact pt_poly p1 bi q
    have bq : ∀ q : C[X], IsNormBoundedOn (fun t => q.eval t) (Y ∩ S) := fun q => isNormBoundedOn_polynomial_eval bi q
    have l := pt_le_mul pt' (M := ε) (N := 1) (isNormBoundedOn_mono (bq g) Set.sdiff_subset) (isNormBoundedOn_mono (isNormBoundedOn_sub (isNormBoundedOn_mul b (bq g)) (bq f)) Set.sdiff_subset) fun t m => by
      by_cases o : g.eval t = 0
      · rw [o, norm_zero, mul_zero]; positivity
      · have := not_le.1 fun u => m.2 ⟨o, u⟩
        rw [show c t * g.eval t - f.eval t = (c t - f.eval t / g.eval t) * g.eval t by field_simp, norm_mul, one_mul]
        exact mul_le_mul_of_nonneg_right this.le (norm_nonneg _)
    rw [pt_sub p1 (isNormBoundedOn_mul b (bq g)) (bq f), pt_mul p1 b (bq g), ev, ev, ← k, ← map_mul, ← map_sub, ie.norm_map_of_map_zero (map_zero e), ie.norm_map_of_map_zero (map_zero e),
      show ξ c * aeval (ξ id) g - aeval (ξ id) f = (ξ c - aeval (ξ id) f / aeval (ξ id) g) * aeval (ξ id) g by field_simp, norm_mul, one_mul] at l
    rw [dist_eq_norm] at d
    exact d.not_ge (le_of_mul_le_mul_right l (norm_pos_iff.2 g0))
  refine ⟨𝒴, fun W w => ⟨(h W w).1, ?_⟩, cv⟩
  obtain ⟨G, g, s⟩ := (h W w).2.2
  exact hasRationalApproximation_mono g s
end ProPGrothendieck.SurfaceActionLimitTower.A
