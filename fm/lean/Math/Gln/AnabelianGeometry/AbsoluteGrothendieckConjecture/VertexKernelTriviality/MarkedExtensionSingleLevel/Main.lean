import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.MarkedExtensionSingleLevel.CharacterCountInvariance

namespace AbsoluteGrothendieck.VertexKernelTriviality.Ba
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ cE)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem markedExtension_singleLevel_of_levelTrees (h1 : LevelTreeComparison.LevelTrees p) (h2 : LevelTreeComparison.OneCaseStatement p) (h3 : LevelTreeComparison.LevelKernelGroupsProperty p) : OneLevelProperties p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA N
  obtain ⟨-, -, -, hL⟩ := h1 hp Γ E π g n α β x hA N N.isOpen
  obtain ⟨o1, -, -, -, oE, oC, oZ, -, -, ⟨k, Ce, rp1, rp2⟩, oT, -, -, r, Vs, de, v1, v2, v3⟩ :=
    h2 hp Γ E π g n α β x hA N N.isOpen
  obtain ⟨-, hK⟩ := h3 hp Γ E π g n α β x hA N N.isOpen
  have eqV : ∀ h ∈ SubgroupNormaliser (N : Subgroup π.ker), ∀ V ∈ LevelTreeComparison.LevelVertices π x N, cj h V ∈ LevelTreeComparison.LevelVertices π x N := by
    intro h hh V hV
    have := (hL (h : E) V).1 hV
    rwa [cE_ker_coe, cE_ker_coe, conjSubgroup_eq_of_mem_normaliser hh] at this
  have eqE : ∀ h ∈ SubgroupNormaliser (N : Subgroup π.ker), ∀ V ∈ LevelTreeComparison.LevelEdges π x N, cj h V ∈ LevelTreeComparison.LevelEdges π x N := by
    intro h hh V hV
    have := (hL (h : E) V).2.1 hV
    rwa [cE_ker_coe, cE_ker_coe, conjSubgroup_eq_of_mem_normaliser hh] at this
  have two : ∀ C V1 V2 : Subgroup π.ker, (treeDataOfMarkedExtension p π x).AreEndsOfEdge N C V1 V2 → ∀ W ∈ LevelTreeComparison.LevelVertices π x N, C ≤ W →
      W = V1 ∨ W = V2 := by
    rintro C V1 V2 ⟨hC, a1, a2, hne, l1, l2⟩ W hW hl
    obtain ⟨U1, -, U2, -, -, -, -, hu⟩ := oE C hC
    have hlt := (o1 C (Or.inr (Or.inl hC))).2.1
    have key : ∀ X ∈ LevelTreeComparison.LevelVertices π x N, C ≤ X → X = U1 ∨ X = U2 := fun X hX hCX =>
      hu X hX (by rw [inf_eq_left.2 hCX]; exact hlt.ne')
    rcases key V1 a1 l1 with e1 | e1 <;> rcases key V2 a2 l2 with e2 | e2 <;> rcases key W hW hl with e3 | e3 <;>
      first | exact absurd (e1.trans e2.symm) hne | exact Or.inl (e3.trans e1.symm) | exact Or.inr (e3.trans e2.symm)
  have kinv : ∀ V ∈ LevelTreeComparison.LevelVertices π x N, ∀ s : π.ker, CentralisesModProPResidual p N V s → CentralisesModProPResidual p N V s⁻¹ := fun V hV s hs =>
    ((hK V hV).2.1 _).1 (inv_mem (((hK V hV).2.1 s).2 hs))
  refine ⟨eqV, eqE, fun u hu V _ => treeData_dg_cj π x hu V, ?_, two, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun V hV => (hK V hV).1, ?_⟩
  · rintro X (hX | hX)
    · exact (o1 X (Or.inl hX)).2
    · exact (o1 X (Or.inr (Or.inl hX))).2
  · intro j f
    have hC := (oZ j f).1
    obtain ⟨V, hV, hl, hu⟩ := oC _ hC
    have hlt := (o1 _ (Or.inr (Or.inr hC))).2.1
    exact ⟨V, ⟨hV, hl⟩, fun W hW => hu W hW.1 fun e => hlt.ne' ((inf_eq_left.2 hW.2).symm.trans e)⟩
  · intro j f V hV hl s hs
    have hm : s ∈ LevelTreeComparison.nz (N : Subgroup π.ker) ⊓ LevelTreeComparison.nz (CuspGroupAtLevel p N (x j) f) :=
      ⟨hs.1, mem_Nm_of_Kc_of_Kc_inv hs (kinv V hV s hs) le_sup_right hl⟩
    have hm2 := (oZ j f).2.le hm
    obtain ⟨o, ho, ha⟩ := exists_mul_mem_of_mem_sup_of_le_normaliser (le_trans inf_le_right (Nm_le_Nm_Op _)) hm2
    exact ⟨o, memProPResidual_le_self _ ho, inv_conj_mem_procyclic_of_mem ha.1⟩
  · intro b b1 b2 V1 a1 V2 a2
    refine (oT N b N.isOpen le_rfl (fun V hV u hu => ⟨fun hb => ?_, b1 V hV u hu⟩) ?_ V1 a1 V2 a2).1
    · have := b1 _ (eqV u (le_normaliser_self _ hu) V hV) u⁻¹ (inv_mem hu) hb
      rwa [conjSubgroup_inv_conjSubgroup] at this
    · intro C hC U1 c1 U2 c2 l1 l2
      by_cases e : U1 = U2
      · rw [e]
      · exact ⟨b2 C U1 U2 ⟨hC, c1, c2, e, l1, l2⟩, b2 C U2 U1 ⟨hC, c2, c1, Ne.symm e, l2, l1⟩⟩
  · choose A hA1 B hB1 hne lA lB _ using fun i : Fin k => oE (Ce i) (rp1 i)
    refine ⟨Set.range (fun i : Fin k => (Ce i, A i, B i)) ∪ Set.range (fun i : Fin k => (Ce i, B i, A i)),
      (Set.finite_range _).union (Set.finite_range _), fun C V1 V2 hE => ?_⟩
    obtain ⟨i, ⟨u, hu, rfl⟩, -⟩ := rp2 C hE.1
    have ta := two _ V1 V2 hE _ (eqV u (le_normaliser_self _ hu) _ (hA1 i)) (conjSubgroup_le_conjSubgroup u (lA i))
    have tb := two _ V1 V2 hE _ (eqV u (le_normaliser_self _ hu) _ (hB1 i)) (conjSubgroup_le_conjSubgroup u (lB i))
    rcases ta with ta | ta <;> rcases tb with tb | tb
    · exact absurd (conjSubgroup_injective u (ta.trans tb.symm)) (hne i)
    · exact ⟨_, Or.inl ⟨i, rfl⟩, ⟨rp1 i, hA1 i, hB1 i, hne i, lA i, lB i⟩, u, hu, rfl, ta.symm, tb.symm⟩
    · exact ⟨_, Or.inr ⟨i, rfl⟩, ⟨rp1 i, hB1 i, hA1 i, (hne i).symm, lB i, lA i⟩, u, hu, rfl, tb.symm, ta.symm⟩
    · exact absurd (conjSubgroup_injective u (ta.trans tb.symm)) (hne i)
  · refine ⟨r + 1, Vs, fun i => (v1 i).1, v2, ?_⟩
    rw [← v3]
    exact Finset.sum_congr rfl fun i _ => treeData_dg_eq_of_Rk π x (v1 i).2.2
  · intro V hV
    obtain ⟨i, ⟨u, hu, rfl⟩, -⟩ := v2 V hV
    rw [treeData_dg_cj π x hu, treeData_dg_eq_of_Rk π x (v1 i).2.2]
    exact (v1 i).2.1
  · intro V hV s hs
    obtain ⟨m, m1, m2⟩ := (hK V hV).2.2.1 s hs
    exact ⟨m, m1, memProPResidual_le_self _ m2⟩
  · rintro C V1 V2 ⟨hC, -, a2, -, -, l2⟩ s hs t ht
    obtain ⟨-, kk, -, -, kn⟩ := hK V2 a2
    obtain ⟨ν, -, hν⟩ := kn C (Or.inl hC) l2 (LevelTreeComparison.nz (N : Subgroup π.ker))
      (Subgroup.isOpen_mono (le_normaliser_self _) N.isOpen) le_rfl
    obtain ⟨c1, d1, e1⟩ := hν s hs
    obtain ⟨c2, d2, e2⟩ := hν t ht
    exact (kk _).1 (commutator_mem_of_congr_commuting (fun a ha => (kk _).2 (Kc_conj_of_mem_Nm ((kk a).1 ha) hs.1.1 hs.2))
      (fun a ha => (kk _).2 (Kc_conj_of_mem_Nm ((kk a).1 ha) ht.1.1 ht.2)) ((kk _).2 e1) ((kk _).2 e2) (mul_comm_of_mem_procyclic₂ d1 d2))

end
end AbsoluteGrothendieck.VertexKernelTriviality.Ba
