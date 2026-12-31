import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
noncomputable section

theorem pt_finOpen {G : Type} [Group G] [TopologicalSpace G] {ι : Type} (s : Finset ι)
    (N : ι → Subgroup G) (h : ∀ i ∈ s, IsOpen (N i : Set G)) :
    ∃ W : Subgroup G, IsOpen (W : Set G) ∧ ∀ i ∈ s, W ≤ N i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨W, hW, hWs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨W ⊓ N a, ?_, ?_⟩
    · rw [Subgroup.coe_inf]; exact hW.inter (h a (Finset.mem_insert_self a s))
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact inf_le_right
      · exact inf_le_left.trans (hWs i hi)

theorem pt_rat {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra (RatFunc K) L]
    [IsScalarTower K (RatFunc K) L] (r : RatFunc K) :
    algebraMap (RatFunc K) L r ∈
      IntermediateField.adjoin K ({algebraMap (RatFunc K) L RatFunc.X} : Set L) := by
  set S := IntermediateField.adjoin K ({algebraMap (RatFunc K) L RatFunc.X} : Set L) with hS
  have hp : ∀ f : Polynomial K, algebraMap (RatFunc K) L (algebraMap (Polynomial K) (RatFunc K) f) ∈ S := by
    intro f
    refine Polynomial.induction_on f ?_ ?_ ?_
    · intro a
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      exact S.algebraMap_mem a
    · intro f g hf hg
      rw [map_add, map_add]
      exact S.add_mem hf hg
    · intro n a ih
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine S.mul_mem ih ?_
      rw [RatFunc.algebraMap_X]
      exact IntermediateField.subset_adjoin K _ (Set.mem_singleton _)
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact S.div_mem (hp _) (hp _)

theorem pt_Gens (p : ℕ) [Fact p.Prime] (h : In p) : GeneratorsOpenStabiliser p := by
  classical
  intro X A T V B0 hV hB0
  have := (h.gal X A T V hV).1
  let bs := Module.finBasis (RatFunc (Qb p)) (T.M V)
  let B : Finset T.KK := B0 ∪ Finset.univ.image (fun i => ((bs i : T.M V) : T.KK)) ∪ {T.x}
  have hbB : ∀ i, ((bs i : T.M V) : T.KK) ∈ B := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hxB : T.x ∈ B := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hBM : ∀ b ∈ B, b ∈ T.M V := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hB0 b hb
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
        exact (bs i).2
    · rw [Finset.mem_singleton.mp hb]
      exact (T.M V).algebraMap_mem RatFunc.X
  choose N U hN hU hact using T.cont
  obtain ⟨WN, hWN, hWNs⟩ := pt_finOpen B N (fun b _ => hN b)
  obtain ⟨WU, hWU, hWUs⟩ := pt_finOpen B U (fun b _ => hU b)
  obtain ⟨U1, hU1, hU1e⟩ := T.img (V ⊓ WN) (by rw [Subgroup.coe_inf]; exact hV.inter hWN)
  refine ⟨B, (U1 ⊓ WU).comap (padicInertiaSubgroup p).subtype, ?_, ?_, hBM, ?_, ?_⟩
  · intro b hb
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
  · rw [Subgroup.coe_comap, Subgroup.coe_inf]
    exact (hU1.inter hWU).preimage continuous_subtype_val
  · intro a ha
    have hr : ∀ r : RatFunc (Qb p),
        algebraMap (RatFunc (Qb p)) T.KK r ∈ IntermediateField.adjoin (Qb p) (B : Set T.KK) := by
      intro r
      refine IntermediateField.adjoin.mono (Qb p) _ _ ?_ (pt_rat r)
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy, Finset.mem_coe]
      exact hxB
    have key := congrArg (fun y : T.M V => (y : T.KK)) (bs.sum_repr ⟨a, ha⟩)
    simp only [IntermediateField.coe_sum, Algebra.smul_def] at key
    rw [← key]
    refine IntermediateField.sum_mem _ (fun i _ => IntermediateField.mul_mem _ (hr _) ?_)
    exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (hbB i))
  · intro u hu
    have hu' : (u : padicAbsGaloisGroup p) ∈ U1 ⊓ WU := hu
    obtain ⟨e, he1, he2⟩ := hU1e _ hu'.1
    refine ⟨e, he1.1, he2, fun b hb => hact b e (hWNs b hb he1.2) ?_⟩
    rw [he2]
    exact hWUs b hb hu'.2

end
end AbsoluteGrothendieck.TowerFormsPoints.PT
