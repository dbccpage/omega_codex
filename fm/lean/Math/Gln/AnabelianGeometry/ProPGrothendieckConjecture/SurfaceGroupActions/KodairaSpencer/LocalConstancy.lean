import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.TateVanishing

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]
theorem kodairaSpencer_LC : W0 → UnramifiedCoordinateExists → RestrictionSmallCharts → GermConstantOnDisc → LargeValuesNearSinglePole → LC := by
  intro w pt re sp pl p _ X hp S l ch ne ur V v
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have fg : (adjoin (Qb p) S).FG := ⟨ch.1.toFinset, by simp⟩
  obtain ⟨t, tm, B, tr, Bf, hV, et⟩ := pt p X hp (adjoin (Qb p) S) ∅ V fg ne Set.finite_empty v (Set.notMem_empty _)
  have e : X.PointwiseFixingSubgroup (insert t S ∪ X.ConstantField₃) = X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) := by
    rw [Set.insert_union, Fx_insert_eq_inf, inf_eq_right, ← Fx_adjoin_Qb_eq_Fx_union_Cs]
    exact Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 tm)
  have ch' := ch_mono_of_finite ch (ch.1.insert t) (Set.subset_insert t S)
  have o (s) (h : l s = 0) : !![1, zC p (l s); 0, 1] = 1 := by rw [h, map_zero, Matrix.one_fin_two]
  have rc : IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup (insert t S ∪ X.ConstantField₃)) fun s => !![1, zC p (l s); 0, 1] := by
    refine ⟨tr, Bf, Fx_le_Fx_of_subset Set.subset_union_right, o _ (additive_hom_apply_one ch), fun s a s' b => ?_, fun ε e0 => ?_, fun W m s a b => ?_⟩
    · simp [ch'.2.1 s (Fx_le_Fx_of_subset Set.subset_union_left a) s' (Fx_le_Fx_of_subset Set.subset_union_left b), add_comm]
    · obtain ⟨T, f, k⟩ := ch.2.2 ε e0
      refine ⟨T ∪ insert t S, f.union ch'.1, fun s a => ⟨Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) a, fun i j => ?_⟩⟩
      have := k s (Fx_le_Fx_of_subset (Set.subset_union_left.trans Set.subset_union_left) a)
      fin_cases i <;> fin_cases j <;> simp [e0.le, norm_zC₂, this]
    · have := (et W m).2 s a b
      rw [Fx_adjoin_Qb_eq_Fx_union_Cs] at this
      exact ⟨e ▸ this, o _ (ur W m.1 s this b)⟩
  obtain ⟨r, b, sh⟩ := ((re p X hp).2.1 t B _ 2 _ rc (Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 (.inl (.inl rfl))))).1 V hV
  have bm : b ∈ adjoin (Qb p) S := by
    rw [mem_adjoin_Qb_iff_mem_adjoin_union_Cs, ← forall_Fx_apply_eq_iff_mem_field w.ev hp tr ((mem_adjoin_Qb_iff_mem_adjoin_union_Cs S t).1 tm), Fx_adjoin_eq, ← e]
    exact sh.2.2.1
  have bV : b ∈ V := ((sh.2.2.2.1 _ sh.2.1.1.2.2).2.2 V ⟨v, hV.2.1, rfl⟩).1
  obtain ⟨h, hm, h1, h2⟩ := pl p X hp _ V fg ne v
  have r0 : 0 < ‖r‖ := norm_pos_iff.2 sh.1
  obtain ⟨C, c1⟩ := h2 t tm hV.2.1 (‖r‖ / p ^ 8) (by positivity)
  obtain ⟨C', c2⟩ := h2 b bm bV (1 / 2) (by positivity)
  refine ⟨h, hm, max C C', Fx_adjoin_Qb_eq_Fx_union_Cs S ▸ h1, fun W m k => ?_⟩
  obtain ⟨a1, a2⟩ := c1 W m fun a => (le_max_left _ _).trans (k a)
  obtain ⟨-, a3⟩ := c2 W m fun a => (le_max_right _ _).trans (k a)
  refine sp p X hp _ l t B V r b ch' (.inl rfl) rc sh W ⟨⟨m, a1, ?_⟩, ?_⟩ ((le_div_iff₀ (by positivity)).1 a2)
  · exact mem_closedBall_iff_norm.2 (a2.trans (div_le_self r0.le (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le))))
  · rw [← sub_add_sub_cancel _ (X.ev V b)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by linarith) sh.2.1.2)
end ProPGrothendieck.SurfaceActionWeightCriterion
