import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.WalksAndDistances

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

theorem stabiliserImage_autImage_eq_pResidual_iff {φ : MulAut F} (hc : Continuous φ) {N X : Subgroup F} (h : PreservesSubgroup φ N) :
    Im p N (cA φ X) = LevelTreeComparison.Op p N ↔ Im p N X = LevelTreeComparison.Op p N := by
  rw [stabiliserImage_autImage_of_preserves hc h]
  conv_lhs => rw [← autImage_pResidual_of_preserves (p := p) hc h]
  exact ⟨autImage_inj, fun e => by rw [e]⟩

theorem stabiliserImage_ne_pResidual_of_alive (b : SubgroupGraphTransition p T g M A) {V : Subgroup F} (h : HasNontrivialEdgeStabiliser p T A M V) : Im p A V ≠ LevelTreeComparison.Op p A := by
  obtain ⟨hV, X, hX, hle, hne⟩ := h
  intro e
  refine hne (le_antisymm ?_ le_sup_right)
  rw [← e]
  exact sup_le_sup_right (le_inf inf_le_left (b.fix X hX V hV hle fun h => hne (b.dead X h))) _

theorem exists_conj_eq_of_prime_pow_conj_eq (b : SubgroupGraphAllLevels p T g κ ι σ u) (hMA : Nle M A) {e : E} (hM : PreservesSubgroup (κ e) M) (hA : PreservesSubgroup (κ e) A) {j : ℕ}
    {X V W : Subgroup F} (hX : T.AreEndsOfEdge M X V W) (hne : Im p A X ≠ LevelTreeComparison.Op p A) (hI : Im p A V ∈ T.Ed A)
    (hj : ∃ m ∈ A, cA (κ (e ^ p ^ j)) X = cj m X ∧ cA (κ (e ^ p ^ j)) V = cj m V)
    (hV : ∃ m ∈ A, cA (κ e) V = cj m V) : ∃ m ∈ A, cA (κ e) X = cj m X ∧ cA (κ e) V = cj m V := by
  obtain ⟨X1, X2, h12⟩ := (b.two M A hMA).mid V hX.2.1 hI
  have hr : Equivalence fun P Q : Subgroup F × Subgroup F => ∃ s ∈ A, P.1 = cj s Q.1 ∧ P.2 = cj s Q.2 :=
    ⟨fun P => ⟨1, A.toSubgroup.one_mem, (cj_one_eq_self _).symm, (cj_one_eq_self _).symm⟩,
      fun ⟨s, hs, e1, e2⟩ => ⟨s⁻¹, A.toSubgroup.inv_mem hs, by rw [e1, cj_inv_cj_eq_self], by rw [e2, cj_inv_cj_eq_self]⟩,
      fun ⟨s, hs, e1, e2⟩ ⟨t, ht, f1, f2⟩ => ⟨s * t, A.toSubgroup.mul_mem hs ht, by rw [e1, f1, cj_mul_eq_cj_cj],
        by rw [e2, f2, cj_mul_eq_cj_cj]⟩⟩
  have hs : ∀ (k : ℕ) (Y : Subgroup F), cA (κ (e ^ (k + 1))) Y = cA (κ e) (cA (κ (e ^ k)) Y) := fun k Y => by
    rw [pow_succ', autImage_operator_mul]
  have h0 : ∀ Y : Subgroup F, cA (κ (e ^ 0)) Y = Y := fun Y => by rw [pow_zero, map_one, autImage_one]
  have hk : ∀ k : ℕ, ∃ s ∈ A, cA (κ (e ^ k)) V = cj s V := fun k => by
    induction k with
    | zero => exact ⟨1, A.toSubgroup.one_mem, by rw [h0, cj_one_eq_self]⟩
    | succ k ih =>
      obtain ⟨s, s1, s2⟩ := ih
      obtain ⟨m, m1, m2⟩ := hV
      exact ⟨κ e s * m, A.toSubgroup.mul_mem ((hA s).2 s1) m1, by rw [hs, s2, cA_cj_eq_cj_cA, m2, cj_mul_eq_cj_cj]⟩
  have := rel_one_zero_of_odd hr (fun k : ℕ => (cA (κ (e ^ k)) X, cA (κ (e ^ k)) V)) (X1, V) (X2, V)
    (fun i k ⟨s, s1, e1, e2⟩ => ⟨κ e s, (hA s).2 s1, (hs i X).trans (by
      rw [hs, ← cA_cj_eq_cj_cA]; exact congrArg _ e1), (hs i V).trans (by
      show _ = cj _ (cA (κ (e ^ (k + 1))) V)
      rw [hs, ← cA_cj_eq_cj_cA]; exact congrArg _ e2)⟩)
    (fun k => by
      obtain ⟨s, s1, s2⟩ := hk k
      have kp : ∀ N : Subgroup F, PreservesSubgroup (κ e) N → s ∈ SubgroupNormaliser N → PreservesSubgroup (κ (ι s⁻¹ * e ^ k)) N := fun N h1 h2 => by
        rw [map_mul, map_pow]
        exact preserves_subgroup_mul ((preserves_operator_inclusion_iff b.operatorDatum).2 ((SubgroupNormaliser N).inv_mem h2)) (preserves_subgroup_pow h1 k)
      have e1 : cA (κ (ι s⁻¹ * e ^ k)) V = V := by rw [autImage_operator_mul, autImage_operator_inclusion b.operatorDatum, s2, cj_inv_cj_eq_self]
      obtain ⟨o, ho, h⟩ := h12 _ ((b.one M).eE _ (kp M hM (hMA.2 s1)) X hX.1)
        (by conv_rhs => rw [← e1]
            exact autImage_mono _ hX.2.2.2.2.1)
        (fun h => hne ((stabiliserImage_autImage_eq_pResidual_iff (b.operatorDatum.cont _) (kp A hA (le_normaliser_self _ s1))).1 h))
      rw [autImage_operator_mul, autImage_operator_inclusion b.operatorDatum] at h
      have key : ∀ Y : Subgroup F, cj s⁻¹ (cA (κ (e ^ k)) X) = cj o Y → ∃ t ∈ A, cA (κ (e ^ k)) X = cj t Y ∧
          cA (κ (e ^ k)) V = cj t V := fun Y hY => ⟨s * o, A.toSubgroup.mul_mem s1 ho.1, by
        rw [cj_mul_eq_cj_cj, ← hY, ← cj_mul_eq_cj_cj, mul_inv_cancel, cj_one_eq_self], by rw [cj_mul_eq_cj_cj, mem_Nm_iff_cj_eq.1 ho.2, s2]⟩
      exact h.imp (key X1) (key X2))
    (((Fact.out : p.Prime).odd_of_ne_two b.odd).pow (n := j)) (by simpa only [h0] using hj)
  simpa only [h0, pow_one] using this

theorem exists_al_im_mem_Vt (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) (hMA : Nle M A) :
    ∃ V : Subgroup F, HasNontrivialEdgeStabiliser p T A M V ∧ Im p A V ∈ T.VertexSubgroups A := by
  obtain ⟨V, hV⟩ := (b.one A).ne
  obtain ⟨C, hC, -⟩ := (b.one A).flag V hV
  obtain ⟨V1, V2, e⟩ := (b.one A).ends C hC
  obtain ⟨⟨C', U, U', h, e1, e2⟩, -⟩ := (a.2 M A hMA).chE C V1 V2 e
  exact ⟨U, ⟨h.2.1, C', h.1, h.2.2.2.2.1, e1 ▸ ((a.1 A).sub C (Or.inr hC)).1.ne'⟩, e2 ▸ e.2.1⟩

theorem exists_path_to_vertex_over_vertex (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) (hMA : Nle M A) {e : E} (hM : PreservesSubgroup (κ e) M)
    (hA : PreservesSubgroup (κ e) A) {j : ℕ} (hj : ∀ C U U' : Subgroup F, T.AreEndsOfEdge M C U U' →
      ∃ m ∈ A, cA (κ (e ^ p ^ j)) C = cj m C ∧ cA (κ (e ^ p ^ j)) U = cj m U) {V : Subgroup F}
    (hal : HasNontrivialEdgeStabiliser p T A M V) (hV : ∃ m ∈ A, cA (κ e) V = cj m V) : ∃ V0 ∈ T.VertexSubgroups M, Im p A V0 ∈ T.VertexSubgroups A ∧
      Relation.ReflTransGen (edgeStepMovedByConj T M A (κ e)) V V0 := by
  let P : Subgroup F → Prop := fun V => V ∈ T.VertexSubgroups M ∧ Im p A V ∈ T.VertexSubgroups A
  let R : Subgroup F → Subgroup F → Prop := fun V W => ∃ X : Subgroup F, T.AreEndsOfEdge M X V W ∧ Im p A X ≠ LevelTreeComparison.Op p A
  have inv : ∀ s ∈ A, ∀ W : Subgroup F, (∃ n : ℕ, walkTo P R n W) → ∃ n : ℕ, walkTo P R n (cj s W) :=
    fun s hs W ⟨n, h⟩ => ⟨n, walkTo_map (cj s) (fun V hV => ⟨(a.1 M).eqV s (hMA.2 hs) V hV.1, by
      rw [MarkedExtensionTwoLevels.Im_cj_eq_cj_Im p (le_normaliser_self _ hs)]; exact (a.1 A).eqV s (le_normaliser_self _ hs) _ hV.2⟩)
      (fun V W ⟨X, x1, x2⟩ => ⟨cj s X, edge_ends_conj (a.1 M) (hMA.2 hs) x1, fun h => x2 (MarkedExtensionTwoLevels.subgroup_eq_of_cj_eq (g := s) (by
        rw [← MarkedExtensionTwoLevels.Im_cj_eq_cj_Im p (le_normaliser_self _ hs), h, MarkedExtensionTwoLevels.cj_Op_eq_self_of_mem_nz p (le_normaliser_self _ hs)]))⟩) n W h⟩
  obtain ⟨V1, v1, v2⟩ := exists_al_im_mem_Vt a b hMA
  obtain ⟨n, hn⟩ := ((b.two M A hMA).con (fun W => ∃ n : ℕ, walkTo P R n W)
    (fun W _ s hs => ⟨fun h => by simpa only [cj_inv_cj_eq_self] using inv s⁻¹ (A.toSubgroup.inv_mem hs) _ h, inv s hs W⟩)
    (fun X U U' hX hne => ⟨fun ⟨n, h⟩ => ⟨n + 1, U, ⟨X, edge_ends_symm hX, hne⟩, h⟩,
      fun ⟨n, h⟩ => ⟨n + 1, U', ⟨X, hX, hne⟩, h⟩⟩) V1 V v1 hal).1 ⟨0, v1.1, v2⟩
  clear hal
  induction n generalizing V with
  | zero => exact ⟨V, hn.1, hn.2, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    obtain ⟨W, ⟨X, hX, hne⟩, hW⟩ := hn
    rcases (b.two M A hMA).tri V hX.2.1 with h | h | h
    · exact ⟨V, hX.2.1, h, Relation.ReflTransGen.refl⟩
    · obtain ⟨m, hm, e1, e2⟩ := exists_conj_eq_of_prime_pow_conj_eq b hMA hM hA hX hne h (hj X V W hX) hV
      have hst := edgeStepMovedByConj_of_eq_conj (a.1 M) hMA.2 hX (en_cA_of_kp (b.one M) hM hX) hm e1 e2
      have ⟨_, _, m', hm', _, _, e3⟩ := hst
      obtain ⟨V0, c1, c2, c3⟩ := ih ⟨m', hm', e3⟩ hW
      exact ⟨V0, c1, c2, c3.head hst⟩
    · exact absurd h (stabiliserImage_ne_pResidual_of_alive (b.two M A hMA) ⟨hX.2.1, X, hX.1, hX.2.2.2.2.1, hne⟩)

end
end AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
