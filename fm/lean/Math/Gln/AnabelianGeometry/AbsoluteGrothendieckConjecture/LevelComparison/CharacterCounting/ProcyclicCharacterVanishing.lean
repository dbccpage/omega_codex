import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.RankLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Freeness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.OpenSubgroupQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.ProjectiveLifts

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
omit [IsTopologicalGroup F] in
theorem card_characters_subgroupOf_eq {N A : Subgroup F} (h : A ≤ N) (P : F → Prop) :
    Nat.card {χ : A.subgroupOf N →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧
      ∀ d : A.subgroupOf N, P ((d : N) : F) → χ d = 1} =
    Nat.card {χ : A →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ ∀ d : A, P d → χ d = 1} := by
  have c1 : Continuous (Subgroup.subgroupOfEquivOfLe h) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have c2 : Continuous (Subgroup.subgroupOfEquivOfLe h).symm := (continuous_subtype_val.subtype_mk _).subtype_mk _
  refine Nat.card_congr ⟨fun χ => ⟨χ.1.comp (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom,
    χ.2.1.comp_continuous c2, fun d hd => χ.2.2 _ hd⟩, fun χ => ⟨χ.1.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom,
    χ.2.1.comp_continuous c1, fun d hd => χ.2.2 _ hd⟩, fun χ => rfl, fun χ => rfl⟩
omit [IsTopologicalGroup F] in
theorem hasCharacterRank_subgroupOf {N A O : Subgroup F} (h : A ≤ N) {m : ℕ} (hr : HasCharacterRank p O A m) :
    HasCharacterRank p (O.subgroupOf N) (A.subgroupOf N) m := (card_characters_subgroupOf_eq h (· ∈ O)).trans hr
theorem card_characters_open_subgroup [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (h1 : 1 ≤ n) (h2 : 3 ≤ 2 * g + n) (h : ProfiniteSurfaceGroupLocal.PreAll α β x) {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    Nat.card {χ : U →* Multiplicative (ZMod p) // IsLocallyConstant χ} = p ^ (U.index * (2 * g + n - 2) + 1) := by
  have k := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_fr F g n α β x h1 h
  rw [show 2 * g + n - 1 = 2 * g + n - 2 + 1 by omega] at k
  obtain ⟨e, he⟩ := k
  obtain ⟨F1, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.ProLQuotients.gr_up p F U hU).1
  exact (ProfiniteSurfaceGroupLocal.ProLQuotients.gr_rank (fun l _ => PuncturedLineInertia.ProPGroups.projective_freeness_holds l) p F _ e U F1 q he hU hq).2
theorem card_characters_open_subgroup_of_subgroup [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (h1 : 1 ≤ n) (h2 : 3 ≤ 2 * g + n) (h : ProfiniteSurfaceGroupLocal.PreAll α β x) {N : Subgroup F} (hN : IsOpen (N : Set F))
    {U : Subgroup N} (hU : IsOpen (U : Set N)) :
    Nat.card {χ : U →* Multiplicative (ZMod p) // IsLocallyConstant χ} =
      p ^ (U.index * N.index * (2 * g + n - 2) + 1) := by
  have k := card_characters_open_subgroup (p := p) h1 h2 h (U := U.map N.subtype) (hN.isOpenEmbedding_subtypeVal.isOpenMap _ hU)
  have k2 := card_characters_subgroupOf_eq (p := p) (Subgroup.map_subtype_le U) fun _ => False
  have e : (U.map N.subtype).subgroupOf N = U := Subgroup.comap_map_eq_self_of_injective N.subtype_injective U
  rw [Subgroup.index_map_subtype] at k
  rw [e] at k2
  simpa [k] using k2
theorem isClosed_normaliser_of_isClosed {X : Subgroup F} (h : IsClosed (X : Set F)) : IsClosed (nz X : Set F) := by
  have : (nz X : Set F) = ⋂ c : X, ({s : F | s * c * s⁻¹ ∈ X} ∩ {s : F | s⁻¹ * c * s ∈ X}) := by
    ext s
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hs c => ⟨conj_mem_of_mem_normaliser₂ hs c.2, by simpa using conj_mem_of_mem_normaliser₂ (inv_mem hs) c.2⟩, fun hs => ?_⟩
    rw [mem_normaliser_iff_conj_eq]
    exact le_antisymm (by rintro _ ⟨c, hc, rfl⟩; exact (hs ⟨c, hc⟩).1) fun c hc => mem_cj_iff.2 (hs ⟨c, hc⟩).2
  rw [this]
  exact isClosed_iInter fun c => (h.preimage (by fun_prop)).inter (h.preimage (by fun_prop))
theorem character_eq_one_of_procyclic {A O : Subgroup F} (hA : IsClosed (A : Set F)) {ν : F} (hν : ν ∈ A)
    (h : ∀ s ∈ A, ∃ c ∈ Cyc ν, ∃ m : ℕ, Nat.Coprime p m ∧ (s * c⁻¹) ^ m ∈ O)
    (χ : A →* Multiplicative (ZMod p)) (h1 : IsLocallyConstant χ) (h2 : ∀ d : A, (d : F) ∈ O → χ d = 1)
    (h3 : χ ⟨ν, hν⟩ = 1) (s : A) : χ s = 1 := by
  obtain ⟨c, hc, m, hm, k⟩ := h s s.2
  have hcl : IsClosed ((χ.ker.map A.subtype : Subgroup F) : Set F) :=
    hA.isClosedEmbedding_subtypeVal.isClosedMap _ (h1.isClosed_fiber 1)
  have hm' : ν ∈ χ.ker.map A.subtype := ⟨⟨ν, hν⟩, h3, rfl⟩
  obtain ⟨c, hd, rfl⟩ := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hm') hcl hc
  have e := h2 ((s * c⁻¹) ^ m) k
  have hc' : χ c = 1 := hd
  rw [map_pow, map_mul, map_inv, hc', inv_one, mul_one] at e
  have e2 : χ s ^ p = 1 := Multiplicative.toAdd.injective (by simp)
  have e3 := pow_gcd_eq_one.2 ⟨e2, e⟩
  rwa [(hm : Nat.gcd _ _ = 1), pow_one] at e3
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
