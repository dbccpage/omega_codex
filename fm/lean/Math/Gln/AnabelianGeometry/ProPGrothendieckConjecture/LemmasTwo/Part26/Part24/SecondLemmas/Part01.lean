import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL IsRiemannGenus)
theorem n9_of (km : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (_ : LayerLevelsStatement) (rC : CurvesPositiveChar.ReductionBasicStatement) (_ : CurvesPositiveChar.ReductionExists) (_ : CurvesPositiveChar.HS) (_ : CurvesPositiveChar.RiemannRochWithForms) (_ : CurvesPositiveChar.ReductionPointsAndForms) (_ : CurvesPositiveChar.ReductionDivisorsAndGenus) (_ : CurvesPositiveChar.DeckGroupsReduce) (f9 : CurvesPositiveChar.F9) : N9 := by
  intro p hp X ζ V z n a S hS nz
  obtain ⟨k, _, ρ, rc⟩ := (rC p).1
  obtain ⟨_, _, -⟩ := (rC p).2 k ρ rc
  obtain ⟨Y, d, r, t, K, R, dx, ht, hK, gY, -⟩ := v3_red km tl z n rc (le_refl V.toSubgroup)
  obtain ⟨-, -, gn, ga, -⟩ := km p X V.toOpenSubgroup _ rfl
  obtain ⟨-, up, key, sc⟩ := points_parameters_and_sections_of_reduction p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x gn ga X.gd.2.2.1 ((tl p X ζ V z n).2 _ le_rfl).1 k ρ Y d r K rc R hK
  obtain ⟨_, _, g2, -⟩ := X.sq.2 V.toOpenSubgroup p hp.out
  have s1 := fun h m => (sc _ h (hS h m).1).1 (hS h m).2
  obtain ⟨A, π, hA, -, e₀⟩ := CurvesPositiveChar.exists_surjective_residue_ringHom R X.gd.1 X.gd.2.1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (Nat.sub_pos_of_lt hp.out.one_lt)
  refine (f9 p k Y d _ dx _ t K gY ht hK g2 X.odd a (r '' S) (S.finite_toSet.image r) (by rintro _ ⟨h, m, rfl⟩; exact (s1 h m).2) fun P => ?_).mono fun w cl y hy => ?_
  · obtain ⟨W, s, o, u⟩ := up P
    obtain ⟨h, m, e⟩ := nz W s o.1 u
    obtain ⟨t1, t2, t3⟩ := (key W P s o u).2.2 (p ^ a)
    obtain ⟨e1, e2⟩ := (div_mem_place_iff_ord_reduction R o (hS h m).1 (s1 h m).1 t1 t2).2.1 e
    refine ⟨_, ⟨h, m, rfl⟩, fun b => ?_⟩
    have := b.resolve_left e1 P
    rw [e2, t3, Finsupp.sub_apply, Finsupp.single_eq_same] at this
    omega
  obtain ⟨y1, y2⟩ := (sc _ y hy.1).1 hy.2
  obtain ⟨I, _, h, b, b1, e⟩ : ∃ (I : Type) (_ : Fintype I) (h : I → S) (b : I → Fin (p - 1) → Y.F), (∀ i j, b i j ∈ LL (p ^ (a + w) • K)) ∧ r y = ∑ i, r (h i) ^ p ^ w * ∏ j, b i j := by
    have := cl y2
    generalize r y = x at this
    induction this using AddSubgroup.closure_induction with
    | mem x m =>
      obtain ⟨_, ⟨h, m, rfl⟩, b, b1, rfl⟩ := m
      exact ⟨Unit, inferInstance, fun _ => ⟨h, m⟩, fun _ => b, fun _ => b1, by simp⟩
    | zero => exact ⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim, fun e => e.elim, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨I, _, h, b, b1, rfl⟩ := hx
      obtain ⟨I', _, h', b', b1', rfl⟩ := hy
      exact ⟨I ⊕ I', inferInstance, Sum.elim h h', Sum.elim b b', fun i => i.rec b1 b1', by rw [Fintype.sum_sum_type]; rfl⟩
    | neg x _ hx =>
      obtain ⟨I, _, h, b, b1, rfl⟩ := hx
      refine ⟨I, ‹_›, h, fun i j => c • b i j, fun i j => (C.mem_riemannRochSpace _ _).1 (Submodule.smul_mem _ c ((C.mem_riemannRochSpace _ _).2 (b1 i j))), ?_⟩
      simp only [Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow, hc]
      simp
  choose B B1 B2 B3 using fun i j => R.2.2 (b i j)
  let q := (Fintype.equivFin I).symm
  refine ⟨_, h ∘ q, B ∘ q, fun i j => ⟨B1 _ j, (sc _ _ (B1 _ j)).2 ⟨B2 _ j, B3 _ j ▸ b1 _ j⟩⟩, ?_⟩
  let x : A := ⟨y, (hA _).2 ⟨hy.1, y1⟩⟩ - ∑ i, ⟨h i, (hA _).2 ⟨(hS _ (h i).2).1, (s1 _ (h i).2).1⟩⟩ ^ p ^ w * ∏ j, ⟨B i j, (hA _).2 ⟨B1 i j, B2 i j⟩⟩
  have := (residueMap_eq_zero_iff R ((hA _).1 x.2).1 ((hA _).1 x.2).2).1 ((e₀ x).symm.trans (by
    rw [map_sub, map_sum, e₀, e, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_prod, e₀]
    simp only [e₀, B3]))
  rw [show ∑ i, ((h ∘ q) i).1 ^ p ^ w * ∏ j, (B ∘ q) i j = _ from q.sum_comp fun i => (h i).1 ^ p ^ w * ∏ j, B i j]
  simpa [x] using this
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
