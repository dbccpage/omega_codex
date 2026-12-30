import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.DistinguishedOperator.OperatorsNearOne

namespace AbsoluteGrothendieck.LeglessGraphSystems.DistinguishedOperator
open Filter Topology AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.Ba AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
open AbsoluteGrothendieck.LevelTreeComparison (cj)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {κ : E →* MulAut F} {ι : F →* E}

theorem operators_near_one_act_by_conj (o : OperatorSystem E κ ι) (hκ : Continuous fun z : E × F => κ z.1 z.2) (hι : Continuous ι) (T : SubgroupTreeData F)
    {N : Subgroup F} (hN : IsOpen (N : Set F)) (hK : IsOpen {e : E | PreservesSubgroup (κ e) N})
    (en : ∀ e : E, PreservesSubgroup (κ e) N → ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 →
      T.AreEndsOfEdge N (cA (κ e) C) (cA (κ e) V1) (cA (κ e) V2))
    (cl : ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 →
      IsClosed (C : Set F) ∧ IsClosed (V1 : Set F) ∧ IsClosed (V2 : Set F))
    (fin : ∃ S : Set (Subgroup F × Subgroup F × Subgroup F), S.Finite ∧ ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 →
      ∃ t ∈ S, T.AreEndsOfEdge N t.1 t.2.1 t.2.2 ∧ ∃ u ∈ N, C = cj u t.1 ∧ V1 = cj u t.2.1 ∧ V2 = cj u t.2.2) :
    ∀ᶠ e in 𝓝 (1 : E), (∀ f : F, κ e f * f⁻¹ ∈ N) ∧ ∀ C V1 V2 : Subgroup F, T.AreEndsOfEdge N C V1 V2 → ∃ m ∈ N,
      cA (κ e) C = cj m C ∧ cA (κ e) V1 = cj m V1 ∧ cA (κ e) V2 = cj m V2 := by
  obtain ⟨S, hS, hc⟩ := fin
  have : Finite S := hS.to_subtype
  have k1 : (1 : E) ∈ {e : E | PreservesSubgroup (κ e) N} := by
    show PreservesSubgroup (κ 1) N
    rw [map_one]; exact preserves_subgroup_one N
  have h2 : ∀ᶠ e in 𝓝 (1 : E), ∀ t ∈ S, T.AreEndsOfEdge N t.1 t.2.1 t.2.2 → ∃ m ∈ N,
      cA (κ e) t.1 = cj m t.1 ∧ cA (κ e) t.2.1 = cj m t.2.1 ∧ cA (κ e) t.2.2 = cj m t.2.2 := by
    refine (eventually_all_finite hS).2 fun t _ => ?_
    by_cases ht : T.AreEndsOfEdge N t.1 t.2.1 t.2.2
    · obtain ⟨c1, c2, c3⟩ := cl _ _ _ ht
      have h := mem_nhds_one_of_finite_relation hK k1 (isClosed_setOf_image_eq_conj_triple o hκ hι (N.isClosed_of_isOpen hN) c1 c2 c3)
        (fun (e : E) (r : S) => ∃ u ∈ N, cA (κ e) t.1 = cj u r.1.1 ∧ cA (κ e) t.2.1 = cj u r.1.2.1 ∧
          cA (κ e) t.2.2 = cj u r.1.2.2) (fun x hx => ?_) ?_
      · exact Filter.mem_of_superset h fun e he _ => he
      · obtain ⟨r, hr, -, hu⟩ := hc _ _ _ (en x hx _ _ _ ht)
        exact ⟨⟨r, hr⟩, hu⟩
      · rintro x hx y r ⟨u, hu, a1, a2, a3⟩ ⟨u', hu', b1, b2, b3⟩
        exact ⟨_, (preserves_subgroup_inv hx _).2 (N.mul_mem hu' (N.inv_mem hu)), image_inv_mul_eq_conjSubgroup a1 b1, image_inv_mul_eq_conjSubgroup a2 b2, image_inv_mul_eq_conjSubgroup a3 b3⟩
    · exact Eventually.of_forall fun _ h => absurd h ht
  filter_upwards [eventually_operator_mul_inv_mem hκ hN, h2, hK.mem_nhds k1] with e h1 he hk
  refine ⟨h1, fun C V1 V2 hE => ?_⟩
  obtain ⟨t, ht, hEt, u, hu, rfl, rfl, rfl⟩ := hc _ _ _ hE
  obtain ⟨m, hm, a1, a2, a3⟩ := he t ht hEt
  exact ⟨_, N.mul_mem (N.mul_mem ((hk u).2 hu) hm) (N.inv_mem hu), image_conjSubgroup_eq_conjSubgroup a1, image_conjSubgroup_eq_conjSubgroup a2, image_conjSubgroup_eq_conjSubgroup a3⟩

omit [IsTopologicalGroup F] [CompactSpace F] [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace F] in
theorem operator_preserves_of_mul_inv_mem {N : Subgroup F} {e : E} (h : ∀ f : F, κ e f * f⁻¹ ∈ N) : PreservesSubgroup (κ e) N := fun f =>
  ⟨fun hf => by simpa using N.mul_mem (N.inv_mem (h f)) hf, fun hf => by simpa using N.mul_mem (h f) hf⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.DistinguishedOperator
