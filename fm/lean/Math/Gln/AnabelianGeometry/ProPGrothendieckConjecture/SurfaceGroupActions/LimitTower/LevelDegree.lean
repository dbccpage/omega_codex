import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelDegreeDividesIndex

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
theorem allTowerSecondProperty_holds : allTowerSecondProperty := by
  intro k _ _ _ Q _ _ _ _ _ _ L _ _ af N n h ⟨i1, i2, i3, hn⟩
  have : CompactSpace N.toSubgroup := isCompact_iff_compactSpace.1 N.isClosed.isCompact
  obtain ⟨o1, o2, o3⟩ := ProfiniteSurfaceGroupLocal.place_orbits_holds k _ N.toSubgroup L _ _ (lin_comp_subtype h N.toSubgroup) (fix_comp_subtype_fx h N.toSubgroup)
  have c5 : ∀ O O' : Place k L, O.1.comap ((fx k af N).val : fx k af N →+* L) = O'.1.comap ((fx k af N).val : fx k af N →+* L) ↔
      ∃ d ∈ N, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O' := fun O O' =>
    (o3 O O').trans ⟨fun ⟨d, hd⟩ => ⟨d.1, d.2, hd⟩, fun ⟨d, h1, h2⟩ => ⟨⟨d, h1⟩, h2⟩⟩
  have c6 : ∀ (O : Place k L) (m : ℕ), 2 * n < m → ∃ f ∈ fx k af N, dN k af N f = m ∧
      ∀ O' : Place k L, f ∉ O'.1 ↔ ∃ d ∈ N, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O' := fun O m hm => by
    obtain ⟨P, hP⟩ := o2 O
    obtain ⟨f, h1, -, h2⟩ := exists_single_pole_of_order P m (hn ▸ hm)
    refine ⟨f.1, f.2, (relfinrank_adjoin_coe_eq_finrank _ f).trans h1, fun O' => ?_⟩
    obtain ⟨V, hV⟩ := o2 O'
    rw [← c5, hP, hV]
    have : f.1 ∈ O'.1 ↔ f ∈ V.1 := by rw [← hV]; rfl
    rw [this, h2]
    exact ⟨fun e => by rw [e], fun e => Subtype.ext e.symm⟩
  refine ⟨fun f hf g hg => ?_, fun f hf => ⟨?_, fun N' e => ?_⟩, exists_algebraMap_eq_of_forall_mem_place, ?_, fun O O' => ?_, c6, ?_⟩
  · have a := finrank_adjoin_add_le (k := k) (⟨f, hf⟩ : fx k af N) ⟨g, hg⟩
    have b := finrank_adjoin_mul_le (k := k) (⟨f, hf⟩ : fx k af N) ⟨g, hg⟩
    simp only [← relfinrank_adjoin_coe_eq_finrank] at a b
    exact ⟨a, b⟩
  · refine ((relfinrank_adjoin_coe_eq_finrank _ ⟨f, hf⟩).congr_left.trans (finrank_adjoin_eq_zero_iff _)).trans ⟨fun ⟨c, hc⟩ => ⟨c, congrArg Subtype.val hc⟩,
      fun ⟨c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩
  · have a := relfinrank_mul_relfinrank (adjoin_simple_le_iff.2 hf) (fx_le_fx_of_le h (N := N) (N' := N') e)
    have : Finite (Q ⧸ N'.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N'.isOpen
    have b : 0 < N'.toSubgroup.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have c := relfinrank_fx_dvd_index h N N' e
    unfold dN
    rw [← a, mul_comm N'.toSubgroup.index]
    exact ⟨Nat.le_mul_of_pos_right _ (Nat.pos_of_dvd_of_pos c b), Nat.mul_le_mul_left _ (Nat.le_of_dvd b c)⟩
  · have e : fx k (af.comp N.toSubgroup.subtype) ⊤ = fx k af N := by
      unfold fx
      congr 1
      exact Set.ext fun z => ⟨fun hz d hd => hz ⟨d, hd⟩ trivial, fun hz d _ => hz d.1 d.2⟩
    obtain ⟨x, -, -, hx⟩ := (finiteOrbitsTranscendenceOne_holds k N.toSubgroup L _ (lin_comp_subtype h N.toSubgroup)).2.2 n (by rw [e]; exact ⟨i1, i2, i3, hn⟩)
    exact rational_residue_of_isAlgebraic k L x hx
  · rw [← c5]
    exact ⟨fun a => ValuationSubring.ext _ _ fun z => a z.1 z.2, fun a f hf => SetLike.ext_iff.1 a ⟨f, hf⟩⟩
  · obtain ⟨P⟩ := exists_place (k := k) (F := fx k af N)
    obtain ⟨O, -⟩ := o1 P
    obtain ⟨u, hu, a, -⟩ := c6 O (2 * n + 1) (by omega)
    obtain ⟨v, hv, b, -⟩ := c6 O (2 * n + 2) (by omega)
    refine ⟨u, hu, v, hv, a, b, le_antisymm (adjoin_le_iff.2 (Set.insert_subset hu (Set.singleton_subset_iff.2 hv))) ?_⟩
    have a' := relfinrank_dvd_of_le_left (fx k af N) (adjoin.mono k {u} {u, v} (by simp))
    have b' := relfinrank_dvd_of_le_left (fx k af N) (adjoin.mono k {v} {u, v} (by simp))
    unfold dN at a b
    rw [a] at a'
    rw [b] at b'
    exact relfinrank_eq_one_iff.1 (Nat.dvd_one.1 ((Nat.dvd_add_right a').1 b'))
end ProPGrothendieck.SurfaceActionLimitTower.C
