import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.ProcyclicCharacterVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.Exactness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.VanishingFlags

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def conjIntoHom {A N : Subgroup F} (hA : A ≤ N) (n : N) (S : Subgroup N) (h : ∀ t : A, n⁻¹ * ⟨t, hA t.2⟩ * n ∈ S) : A →* S :=
  MonoidHom.mk' (fun t => ⟨_, h t⟩) fun s t => Subtype.ext (Subtype.ext (by simp [mul_assoc]))
theorem character_conj_eq_of_eq_on_generator {A N O : Subgroup F} (hN : A ≤ N) (hO : N ≤ nz O) (hA : IsClosed (A : Set F)) {ν : F} (hν : ν ∈ A)
    (h : ∀ s ∈ A, ∃ c ∈ Cyc ν, ∃ m : ℕ, Nat.Coprime p m ∧ (s * c⁻¹) ^ m ∈ O) (n1 n2 : N) {S1 S2 : Subgroup N}
    (h1 : ∀ t : A, n1⁻¹ * ⟨t, hN t.2⟩ * n1 ∈ S1) (h2 : ∀ t : A, n2⁻¹ * ⟨t, hN t.2⟩ * n2 ∈ S2)
    (χ : charactersKilling p (O.subgroupOf N) S1) (χ' : charactersKilling p (O.subgroupOf N) S2)
    (e : characterExtendZero χ'.1 (n2⁻¹ * ⟨ν, hN hν⟩ * n2) = characterExtendZero χ.1 (n1⁻¹ * ⟨ν, hN hν⟩ * n1)) (t : N) (ht : (t : F) ∈ A) :
    characterExtendZero χ'.1 (n2⁻¹ * t * n2) = characterExtendZero χ.1 (n1⁻¹ * t * n1) := by
  have c : ∀ (n : N) (S : Subgroup N) (h : ∀ t : A, n⁻¹ * ⟨t, hN t.2⟩ * n ∈ S), Continuous (conjIntoHom hN n S h) :=
    fun n S h => ((continuous_const.mul (continuous_subtype_val.subtype_mk _)).mul continuous_const).subtype_mk _
  have o : ∀ (n : N) (d : A), (d : F) ∈ O → n⁻¹ * ⟨d, hN d.2⟩ * n ∈ O.subgroupOf N := fun n d hd => by
    simpa [Subgroup.mem_subgroupOf] using conj_mem_of_mem_normaliser₂ (hO (N.inv_mem n.2)) hd
  have k := character_eq_one_of_procyclic hA hν h (χ'.1.comp (conjIntoHom hN n2 S2 h2) / χ.1.comp (conjIntoHom hN n1 S1 h1))
    ((χ'.2.1.comp_continuous (c _ _ _)).div (χ.2.1.comp_continuous (c _ _ _)))
    (fun d hd => div_eq_one.2 ((χ'.2.2 _ (o n2 d hd)).trans (χ.2.2 _ (o n1 d hd)).symm))
    (div_eq_one.2 (Multiplicative.toAdd.injective
      ((characterExtendZero_of_mem _ (h2 ⟨ν, hν⟩)).symm.trans (e.trans (characterExtendZero_of_mem _ (h1 ⟨ν, hν⟩)))))) ⟨t, ht⟩
  exact (characterExtendZero_of_mem _ (h2 ⟨t, ht⟩)).trans ((congrArg Multiplicative.toAdd (div_eq_one.1 k)).trans
    (characterExtendZero_of_mem _ (h1 ⟨t, ht⟩)).symm)
end
section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n : ℕ}
    {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N' : Subgroup π.ker} {a b : ℕ} {V : Fin a → Subgroup π.ker}
    {C : Fin b → Subgroup π.ker}
theorem exists_connected_level_graphDatum (hL : LevelTrees p) (h1 : OneCaseStatement p) (hp : p ≠ 2) (H : IsMarkedProfiniteSurfaceExtension p π α β x) (ho : IsOpen (N' : Set π.ker))
    (hle : N' ≤ N) (hn : N ≤ nz N') (hV : IsConjugacyRepresentatives (LevelVertices π x N') N V) (hC : IsConjugacyRepresentatives (LevelEdges π x N') N C) :
    ∃ D : GraphActionData N a b, Sp (LevelVertices π x N') (LevelEdges π x N') V C D ∧ D.Con p ∧ Nonempty (Fin a) ∧
      ∀ j : Fin b, Inv π x N N' (C j) ↔ ∃ t ∈ D.R j, D.SwapsEnds j t := by
  obtain ⟨a1, -, -, -, a5, -, -, -, -, -, a11, -, -, r, V0, de, a14, -⟩ := h1 hp Γ E π g n α β x H N' ho
  obtain ⟨D, hD⟩ := exists_Dt_Sp_of_invariant_families hV hC (fun s hs X => (conj_mem_levelVertices_and_levelEdges p hL hp H ho (hn hs) X).1)
    (fun s hs X => (conj_mem_levelVertices_and_levelEdges p hL hp H ho (hn hs) X).2) fun X hX => by
      obtain ⟨V1, v1, V2, v2, ne, l1, l2, k⟩ := a5 X hX
      exact ⟨V1, v1, V2, v2, ne, l1, l2, fun W hW hl => k W hW (by
        rw [inf_eq_left.2 hl]; exact (a1 X (Or.inr (Or.inl hX))).2.1.ne')⟩
  refine ⟨D, hD, graphDatum_connected_of_invariant hD (Subgroup.isOpen_mono hle ho) ho a11, ⟨(hD.exists_eq_conj_vertex (a14 0).1).choose⟩, fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, V1, V2, ⟨-, v1, v2, ne, l1, l2⟩, e1, e2⟩
    have ht : (⟨s, hs⟩ : N) ∈ D.R j := hD.mem_edgeStabiliser_iff_conj_eq.2 e1
    refine ⟨_, ht, (hD.fixes_or_swaps ht).resolve_left fun h => ne ?_⟩
    have k : cj s (D.e1 V j) = D.e1 V j ∧ cj s (D.e2 V j) = D.e2 V j := hD.fx.1 h
    rcases hD.un j _ v1 l1 with e | e <;> rw [← e2, e]
    exacts [k.1.symm, k.2.symm]
  · rintro ⟨t, ht, h⟩
    exact ⟨t, t.2, _, _, ⟨hC.1 j, hD.m1 j, hD.m2 j, hD.ne j, hD.l1 j, hD.l2 j⟩, hD.mem_edgeStabiliser_iff_conj_eq.1 ht, (hD.swapsEnds_iff.1 h).2⟩
end
variable (p) in
theorem rank_lower_bound_of_levelTrees (hL : LevelTrees p) (h1 : OneCaseStatement p) (hK : LevelKernelGroupsProperty p) (hE : Exa_Cut p) : A_Cut p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N N' ho hle hn a b V C h hV hC hh
  have := compactSpace_ker_of_continuous p H.2.1
  have hoN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hle ho
  have hcN := N.isClosed_of_isOpen hoN
  have : CompactSpace N := isCompact_iff_compactSpace.1 hcN.isCompact
  obtain ⟨D, hD, hc, ⟨i0⟩, hI⟩ := exists_connected_level_graphDatum hL h1 hp H ho hle hn hV hC
  have he := Exa_of_exists_potential hD hoN ho fun U η => hE hp Γ E π g n α β x H N' U η
  have a1 := (h1 hp Γ E π g n α β x H N' ho).1
  have k1 := (hK hp Γ E π g n α β x H N' ho).2
  choose ν n1 n2 using fun j : Fin b => (k1 _ (hD.m1 j)).2.2.2.2 (C j) (Or.inl (hC.1 j)) (hD.l1 j) N hoN hn
  have fx : ∀ (j : Fin b) (t : (N ⊓ nz (C j) ⊓ nz (D.e1 V j) : Subgroup π.ker)), D.FixesEnds j ⟨t, t.2.1.1⟩ := fun j t =>
    (hD.fixes_or_swaps (hD.mem_edgeStabiliser_iff_conj_eq.2 (mem_normaliser_iff_conj_eq.1 t.2.1.2))).resolve_right fun h =>
      hD.ne j ((mem_normaliser_iff_conj_eq.1 t.2.2).symm.trans (hD.swapsEnds_iff.1 h).2)
  have k := character_rank_lower_bound (J := Finset.univ.filter fun j : Fin b => ¬ Inv π x N N' (C j)) (O := (Op p N').subgroupOf N) hp hc he
    (fun j hj t ht h => (Finset.mem_filter.1 hj).2 ((hI j).2 ⟨t, ht, h⟩)) i0 (fun j => ⟨ν j, (n1 j).1.1⟩)
    (fun j χ χ' e t ht hf => character_conj_eq_of_eq_on_generator (inf_le_left.trans inf_le_left) (hn.trans (normaliser_le_normaliser_proPResidual N'))
      ((hcN.inter (isClosed_normaliser_of_isClosed (a1 _ (Or.inr (Or.inl (hC.1 j)))).1)).inter (isClosed_normaliser_of_isClosed (a1 _ (Or.inl (hD.m1 j))).1))
      (n1 j) (fun s hs => (n2 j s hs).imp fun c hc => ⟨hc.1, (k1 _ (hD.m1 j)).2.2.1 _ hc.2⟩) _ _
      (fun t => (fx j t).1) (fun t => (fx j t).2) χ χ' e t
      ⟨⟨t.2, mem_normaliser_iff_conj_eq.2 (hD.mem_edgeStabiliser_iff_conj_eq.1 ht)⟩, mem_normaliser_iff_conj_eq.2 (hD.fx.1 hf).1⟩)
    (h := h) (fun i => by
      rw [hD.st, ← Subgroup.inf_subgroupOf_left (nz (V i)) N]; exact hasCharacterRank_subgroupOf inf_le_left (hh i))
    (card_characters_open_subgroup H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 hoN)
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun j : Fin b => Inv π x N N' (C j)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
