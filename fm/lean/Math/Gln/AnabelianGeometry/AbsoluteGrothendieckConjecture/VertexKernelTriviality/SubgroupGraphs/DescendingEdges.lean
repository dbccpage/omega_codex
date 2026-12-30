import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.SurvivingEdgePaths

namespace AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]
variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {g : ℕ} {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E} {σ : E}
  {u : ℤ_[p]}
variable {M A : OpenSubgroup F}

def distToAlive (p : ℕ) [Fact p.Prime] (T : SubgroupTreeData F) (M A V : Subgroup F) : ℕ :=
  walkDist (HasNontrivialEdgeStabiliser p T A M) (fun V W : Subgroup F => ∃ C : Subgroup F, T.AreEndsOfEdge M C V W) V
def isDescendingEdge (p : ℕ) [Fact p.Prime] (T : SubgroupTreeData F) (M A C V : Subgroup F) : Prop :=
  ∃ W : Subgroup F, T.AreEndsOfEdge M C V W ∧ distToAlive p T M A W < distToAlive p T M A V

theorem distToAlive_autImage (b : SubgroupGraphAllLevels p T g κ ι σ u) {e : E} (hM : PreservesSubgroup (κ e) M) (hA : PreservesSubgroup (κ e) A) (V : Subgroup F) :
    distToAlive p T M A (cA (κ e) V) = distToAlive p T M A V := by
  have key : ∀ e : E, PreservesSubgroup (κ e) M → PreservesSubgroup (κ e) A → ∀ (n : ℕ) (V : Subgroup F),
      walkTo (HasNontrivialEdgeStabiliser p T A M) (fun V W : Subgroup F => ∃ C : Subgroup F, T.AreEndsOfEdge M C V W) n V →
      walkTo (HasNontrivialEdgeStabiliser p T A M) (fun V W : Subgroup F => ∃ C : Subgroup F, T.AreEndsOfEdge M C V W) n (cA (κ e) V) :=
    fun e hM hA => walkTo_map (cA (κ e)) (fun V ⟨hV, X, hX, hle, hne⟩ => ⟨(b.one M).eV e hM V hV, _,
      (b.one M).eE e hM X hX, autImage_mono _ hle, fun h => hne ((stabiliserImage_autImage_eq_pResidual_iff (b.operatorDatum.cont e) hA).1 h)⟩)
      fun V W ⟨C, h⟩ => ⟨_, en_cA_of_kp (b.one M) hM h⟩
  refine congrArg sInf (Set.ext fun n => ⟨fun h => ?_, key e hM hA n V⟩)
  have := key e⁻¹ (by rw [map_inv]; exact preserves_subgroup_inv hM) (by rw [map_inv]; exact preserves_subgroup_inv hA) n _ h
  rwa [map_inv, autImage_inv_autImage] at this
theorem descendingEdge_autImage (b : SubgroupGraphAllLevels p T g κ ι σ u) {e : E} (hM : PreservesSubgroup (κ e) M) (hA : PreservesSubgroup (κ e) A) {C V : Subgroup F}
    (h : isDescendingEdge p T M A C V) : isDescendingEdge p T M A (cA (κ e) C) (cA (κ e) V) := by
  obtain ⟨W, h1, h2⟩ := h
  exact ⟨_, en_cA_of_kp (b.one M) hM h1, by rwa [distToAlive_autImage b hM hA, distToAlive_autImage b hM hA]⟩
theorem descendingEdge_conj (b : SubgroupGraphAllLevels p T g κ ι σ u) (hMA : Nle M A) {s : F} (hs : s ∈ A) {C V : Subgroup F}
    (h : isDescendingEdge p T M A C V) : isDescendingEdge p T M A (cj s C) (cj s V) := by
  have := descendingEdge_autImage b (e := ι s) ((preserves_operator_inclusion_iff b.operatorDatum).2 (hMA.2 hs)) ((preserves_operator_inclusion_iff b.operatorDatum).2 (le_normaliser_self _ hs)) h
  rwa [autImage_operator_inclusion b.operatorDatum, autImage_operator_inclusion b.operatorDatum] at this
theorem descendingEdge_vertex_unique (a : T.Ax p (nil F) g) {C V V' : Subgroup F} (h : isDescendingEdge p T M A C V)
    (h' : isDescendingEdge p T M A C V') : V' = V := by
  obtain ⟨W, h1, h2⟩ := h
  obtain ⟨W', h3, h4⟩ := h'
  rcases edge_ends_eq_or_swap (a.1 M) h1 h3 with e | ⟨rfl, rfl⟩
  · exact e.1
  · omega
theorem descendingEdge_not_iv_and_im_eq_op (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) (hMA : Nle M A) {C V : Subgroup F}
    (h : isDescendingEdge p T M A C V) : ¬ InvertsEdge T A M C ∧ Im p A C = LevelTreeComparison.Op p A := by
  obtain ⟨W, h1, h2⟩ := h
  refine ⟨fun ⟨s, hs, V1, V2, h3, _, h4⟩ => ?_, by_contra fun hne => ?_⟩
  · have := distToAlive_autImage b (e := ι s) ((preserves_operator_inclusion_iff b.operatorDatum).2 (hMA.2 hs)) ((preserves_operator_inclusion_iff b.operatorDatum).2 (le_normaliser_self _ hs)) V1
    rw [autImage_operator_inclusion b.operatorDatum, h4] at this
    rcases edge_ends_eq_or_swap (a.1 M) h1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have : distToAlive p T M A V ≤ 0 := Nat.sInf_le (s := {n : ℕ | walkTo _ _ n V})
      (show HasNontrivialEdgeStabiliser p T A M V from ⟨h1.2.1, C, h1.1, h1.2.2.2.2.1, hne⟩)
    omega
theorem exists_descendingEdge_of_not_alive (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) (hMA : Nle M A) {V : Subgroup F}
    (hV : V ∈ T.VertexSubgroups M) (h : ¬ HasNontrivialEdgeStabiliser p T A M V) : ∃ C : Subgroup F, isDescendingEdge p T M A C V := by
  obtain ⟨V1, v1, -⟩ := exists_al_im_mem_Vt a b hMA
  obtain ⟨W, ⟨C, h1⟩, h2⟩ := exists_rel_walkDist_lt (R := fun V W : Subgroup F => ∃ C : Subgroup F, T.AreEndsOfEdge M C V W)
    ((a.1 M).conn (fun W => ∃ n : ℕ, walkTo (HasNontrivialEdgeStabiliser p T A M) _ n W) (fun W _ s hs ⟨n, hn⟩ => ⟨n, walkTo_map (cj s)
      (fun V ⟨hV, X, hX, hle, hne⟩ => ⟨(a.1 M).eqV s (le_normaliser_self _ hs) V hV, _, (a.1 M).eqE s (le_normaliser_self _ hs) X hX,
        cj_le_cj_of_le s hle, fun h => hne (MarkedExtensionTwoLevels.subgroup_eq_of_cj_eq (g := s) (by
          rw [← MarkedExtensionTwoLevels.Im_cj_eq_cj_Im p (le_normaliser_self _ (hMA.1 hs)), h, MarkedExtensionTwoLevels.cj_Op_eq_self_of_mem_nz p (le_normaliser_self _ (hMA.1 hs))]))⟩)
      (fun V W ⟨C, h⟩ => ⟨_, edge_ends_conj (a.1 M) (le_normaliser_self _ hs) h⟩) n W hn⟩)
      (fun C U U' hC ⟨n, hn⟩ => ⟨n + 1, U, ⟨C, edge_ends_symm hC⟩, hn⟩) V1 v1.1 V hV ⟨0, v1⟩) h
  exact ⟨C, W, h1, h2⟩

theorem descendingEdge_unique_up_to_conj (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) (hMA : Nle M A) {C C' V : Subgroup F} {m : F}
    (hm : m ∈ A) (h : isDescendingEdge p T M A C V) (h' : isDescendingEdge p T M A C' (cj m V)) :
    ∃ s ∈ A, C' = cj s C ∧ cj m V = cj s V := by
  classical
  obtain ⟨r, Y, y1, y2, -⟩ := (a.1 M).finV
  obtain ⟨n1, Vr, hVr⟩ := exists_conj_representatives_of_finite (T.VertexSubgroups M) A (Set.range Y) (Set.finite_range Y) fun X hX => by
    obtain ⟨i, ⟨s, hs, e⟩, -⟩ := y2 X hX
    exact ⟨_, ⟨i, rfl⟩, y1 i, s, hMA.1 hs, e⟩
  obtain ⟨S, s1, s2⟩ := (a.1 M).finE
  obtain ⟨n2, Cr, hCr⟩ := exists_conj_representatives_of_finite (T.Ed M) A (Prod.fst '' S) (s1.image _) fun X hX => by
    obtain ⟨V1, V2, h⟩ := (b.one M).ends X hX
    obtain ⟨t, t1, t2, s, hs, e, -⟩ := s2 _ _ _ h
    exact ⟨_, ⟨t, t1, rfl⟩, t2.1, s, hMA.1 hs, e⟩
  have inv : ∀ {s : F}, s ∈ A → s⁻¹ ∈ A := fun hs => A.toSubgroup.inv_mem hs
  have mul : ∀ {s t : F}, s ∈ A → t ∈ A → s * t ∈ A := fun hs ht => A.toSubgroup.mul_mem hs ht
  have hf : ∀ (i : Fin n1) (j : Fin n2), (∃ s ∈ A, isDescendingEdge p T M A (cj s (Cr j)) (Vr i)) → j ∈ Finset.univ.filter
      fun j : Fin n2 => ¬ InvertsEdge T A M (Cr j) ∧ Im p A (Cr j) = LevelTreeComparison.Op p A := fun i j ⟨s, hs, h⟩ => by
    have := descendingEdge_conj b hMA (inv hs) h
    rw [cj_inv_cj_eq_self] at this
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, descendingEdge_not_iv_and_im_eq_op a b hMA this⟩
  obtain ⟨i, ⟨t, ht, rfl⟩, -⟩ := hVr.2 V h.choose_spec.1.2.1
  obtain ⟨j, ⟨s, hs, rfl⟩, -⟩ := hCr.2 C h.choose_spec.1.1
  obtain ⟨j', ⟨s', hs', rfl⟩, -⟩ := hCr.2 C' h'.choose_spec.1.1
  have r1 : ∃ s ∈ A, isDescendingEdge p T M A (cj s (Cr j)) (Vr i) := ⟨t⁻¹ * s, mul (inv ht) hs, by
    have := descendingEdge_conj b hMA (inv ht) h
    rwa [cj_inv_cj_eq_self, ← cj_mul_eq_cj_cj] at this⟩
  have r2 : ∃ s ∈ A, isDescendingEdge p T M A (cj s (Cr j')) (Vr i) := ⟨(m * t)⁻¹ * s', mul (inv (mul hm ht)) hs', by
    have := descendingEdge_conj b hMA (inv (mul hm ht)) h'
    rwa [← cj_mul_eq_cj_cj m, cj_inv_cj_eq_self, ← cj_mul_eq_cj_cj] at this⟩
  obtain rfl : j = j' := rel_right_unique_of_left_unique _ _ (fun (i : Fin n1) (j : Fin n2) => ∃ s ∈ A,
      isDescendingEdge p T M A (cj s (Cr j)) (Vr i)) ((b.two M A hMA).cnt n1 n2 Vr Cr hVr hCr)
    (fun i hi => by
      obtain ⟨X, hX⟩ := exists_descendingEdge_of_not_alive a b hMA (hVr.1 i) (Finset.mem_filter.1 hi).2
      obtain ⟨j, ⟨s, hs, rfl⟩, -⟩ := hCr.2 X hX.choose_spec.1.1
      exact ⟨j, hf i j ⟨s, hs, hX⟩, s, hs, hX⟩)
    (fun i i' j ⟨s, hs, h⟩ ⟨s', hs', h'⟩ => by
      have := descendingEdge_conj b hMA (mul hs' (inv hs)) h
      rw [← cj_mul_eq_cj_cj, inv_mul_cancel_right] at this
      exact (hVr.2 _ (hVr.1 i')).unique ⟨_, mul hs' (inv hs), descendingEdge_vertex_unique a this h'⟩
        ⟨1, A.toSubgroup.one_mem, (cj_one_eq_self _).symm⟩) (hf i j r1) (hf i j' r2) r1 r2
  have := descendingEdge_conj b hMA (mul hs' (inv hs)) h
  have e : cj (s' * s⁻¹) (cj s (Cr j)) = cj s' (Cr j) := by rw [← cj_mul_eq_cj_cj, inv_mul_cancel_right]
  rw [e] at this
  exact ⟨_, mul hs' (inv hs), e.symm, descendingEdge_vertex_unique a this h'⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
