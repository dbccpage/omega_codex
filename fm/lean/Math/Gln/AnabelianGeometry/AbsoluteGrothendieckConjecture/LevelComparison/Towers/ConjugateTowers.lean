import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Towers.StabiliserAction

namespace AbsoluteGrothendieck.LevelTreeComparison.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {n : ℕ}
  {x : Fin n → π.ker}
variable {N V : Subgroup π.ker} {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {q : V →* D} {g1 n1 : ℕ} {y : Fin n1 → D}
  {X : Fin n1 → Subgroup π.ker} {EU : Subgroup E} {KK : Type} [Field KK] [Algebra (Qb p) KK]

omit [T2Space E] [CompactSpace E] [TotallyDisconnectedSpace E] in
theorem tw_rk [CompactSpace V] {O : Subgroup π.ker} (qc : Continuous q) (qs : Function.Surjective q)
    (ker : ∀ d : V, q d = 1 ↔ (d : π.ker) ∈ O) {α β : Fin g1 → D} (hM : MarkSys p α β y) :
    HasCharacterRank p O V (2 * g1 + n1 - 1) := by
  have hq := qc.isClosedMap.isQuotientMap qc qs
  rw [HasCharacterRank, ← ProfiniteSurfaceGroupLocal.ProLQuotients.gr_mark_count p α β y hM]
  symm
  refine Nat.card_eq_of_bijective (fun χ => ⟨χ.1.comp q, χ.2.comp_continuous qc, fun d hd => by
    rw [MonoidHom.comp_apply, (ker d).2 hd, map_one]⟩) ⟨fun χ χ' h => Subtype.ext (MonoidHom.ext fun w => ?_), ?_⟩
  · obtain ⟨u, rfl⟩ := qs w
    exact DFunLike.congr_fun (congrArg Subtype.val h) u
  · rintro ⟨χ, h1, h2⟩
    obtain ⟨ψ, hψ⟩ := tw_lift qs χ fun u hu => h2 u ((ker u).1 hu)
    refine ⟨⟨ψ, fun s => hq.isOpen_preimage.1 ?_⟩, Subtype.ext (MonoidHom.ext hψ)⟩
    have : q ⁻¹' (ψ ⁻¹' s) = χ ⁻¹' s := Set.ext fun u => by simp [hψ]
    rw [this]; exact h1 s

variable (x) in
def hasMarkedTowerAction (N V : Subgroup π.ker) : Prop :=
  ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : IsTopologicalGroup D) (_ : CompactSpace D) (_ : T2Space D)
    (_ : TotallyDisconnectedSpace D) (q : V →* D) (g1 n1 : ℕ) (y : Fin n1 → D) (X : Fin n1 → Subgroup π.ker)
    (EU : Subgroup E) (KK : Type) (_ : Field KK) (_ : Algebra (Qb p) KK) (af : D →* RingAut KK) (B : Subgroup E)
    (Φ : (B ⊓ Sv π N V : Subgroup E) →* RingAut KK), vertexMarkedQuotient x N V q g1 y X EU ∧ ProfiniteSurfaceGroupLocal.IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1 ∧
      IsOpen (B : Set E) ∧ tw_Sd N V q EU af (B ⊓ Sv π N V) Φ ∧ ∀ u : V, ((u : π.ker) : E) ∈ B

theorem vertexMarkedQuotient.conj (H : vertexMarkedQuotient x N V q g1 y X EU) {V2 : Subgroup π.ker} {f : π.ker} (hf : f ∈ N)
    (h : V = cE π (f : E) V2) (h1 : IsClosed (V2 : Set π.ker)) (h2 : N ⊓ nz V2 = V2) (h3 : Op p N ≤ V2) :
    vertexMarkedQuotient x N V2 (q.comp (vertexConjHom h)) g1 y (fun c : Fin n1 => cE π (f : E)⁻¹ (X c)) EU := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p H.pc
  have : CompactSpace V2 := isCompact_iff_compactSpace.1 h1.isCompact
  have hN : cE π (f : E) N = N := by rw [cE_coe_eq_cj, cj_eq_self_of_mem hf]
  have hN' : cE π (f : E)⁻¹ N = N := by conv_lhs => rw [← hN, cE_inv_cE]
  have qc : Continuous (q.comp (vertexConjHom h)) :=
    H.qc.comp (((continuous_conjNormal_ker₂ π _).comp continuous_subtype_val).subtype_mk _)
  have qs : Function.Surjective (q.comp (vertexConjHom h)) := H.qs.comp (vertexConjHom_surjective h)
  have ker : ∀ d : V2, q.comp (vertexConjHom h) d = 1 ↔ (d : π.ker) ∈ Op p N := fun d => by
    rw [MonoidHom.comp_apply, H.ker]
    conv_lhs => rw [← hN, ← cE_Op_comm]
    exact conjNormal_mem_cE_iff π _
  obtain ⟨α, β, hM⟩ := H.mr
  refine ⟨H.pc, qc, qs, ker, H.pro, H.mr, fun c => ⟨?_, ?_, fun d => ?_⟩, fun Y hY hV => ?_, tw_rk qc qs ker hM, h1, h2,
    h3, H.tr, H.nF, H.eo, H.em, H.en, H.no⟩
  · simpa only [hN'] using H.tr (f : E)⁻¹ _ (H.fl c).1
  · rw [← cE_le_cE_iff π (e := (f : E)), cE_cE_inv, ← h]; exact (H.fl c).2.1
  · rw [mem_cE_iff, inv_inv, MonoidHom.comp_apply, ← (H.fl c).2.2]; rfl
  · refine (existsUnique_congr fun c => ⟨?_, ?_⟩).1
      (H.ls (cE π (f : E) Y) (by simpa only [hN] using H.tr (f : E) _ hY) (h ▸ (cE_le_cE_iff π).2 hV))
    · rintro ⟨a, ha, e⟩
      exact ⟨_, (mem_cE_iff π).1 (h ▸ ha), by rw [← cE_cj_eq_cj_conjNormal, ← e, cE_inv_cE]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, h ▸ (conjNormal_mem_cE_iff π _).2 ha, by rw [cE_cj_eq_cj_conjNormal, cE_cE_inv]⟩

theorem hasMarkedTowerAction.conj (P : hasMarkedTowerAction x N V) {V2 : Subgroup π.ker} {f : π.ker} (hf : f ∈ N)
    (h : V = cE π (f : E) V2) (h1 : IsClosed (V2 : Set π.ker)) (h2 : N ⊓ nz V2 = V2) (h3 : Op p N ≤ V2) :
    hasMarkedTowerAction x N V2 := by
  obtain ⟨D, _, _, _, _, _, _, q, g1, n1, y, X, EU, KK, _, _, af, B, Φ, H, hG, hB, hS, hV⟩ := P
  have H2 := H.conj hf h h1 h2 h3
  have hfE : (f : E) ∈ EU := (H.em f).2 hf
  have hs : ∀ d : E, d ∈ Sv π N V2 ↔ f * d * (f : E)⁻¹ ∈ Sv π N V := fun d => by
    refine and_congr ?_ ?_
    · exact ((mul_mem_cancel_right ((MarkedGraphOfGroups.ExtensionNormaliser π N).inv_mem (H.en hfE))).trans (mul_mem_cancel_left (H.en hfE))).symm
    · change d ∈ MarkedGraphOfGroups.ExtensionNormaliser π V2 ↔ _ ∈ MarkedGraphOfGroups.ExtensionNormaliser π V
      rw [mem_extNormaliser_iff_conj_eq, mem_extNormaliser_iff_conj_eq, h, cE_mul_left, cE_mul_left, cE_inv_cE, cE_eq_cE_iff]
  let B2 : Subgroup E := B.comap (MulAut.conj (f : E)).toMonoidHom
  have hB2 : IsOpen (B2 : Set E) := hB.preimage (IsTopologicalGroup.continuous_conj _)
  let c : (B2 ⊓ Sv π N V2 : Subgroup E) →* (B ⊓ Sv π N V : Subgroup E) :=
    ((MulAut.conj (f : E)).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun d => ⟨d.2.1, (hs d).1 d.2.2⟩
  have hp : ∀ d : E, π (f * d * (f : E)⁻¹) = π d := fun d => by
    rw [map_mul, map_mul, map_inv, show π (f : E) = 1 from f.2]; simp
  have hV2 : ∀ u : V2, ((u : π.ker) : E) ∈ B2 := fun u => hV (vertexConjHom h u)
  refine ⟨D, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, g1, n1, y, _, EU, KK, _, _, af, B2,
    Φ.comp c, H2, hG, hB2, ⟨fun d hd => ⟨?_, hd.2⟩, (B2.isClosed_of_isOpen hB2).inter H2.isClosed_levelVertexStabiliser,
      Subgroup.isOpen_mono ?_ hS.op, fun w => ?_, fun d => ?_, fun w => (hS.st w).preimage ?_,
      fun u d hd => hS.eq (vertexConjHom h u) (c d) ?_⟩, hV2⟩
  · exact (mul_mem_cancel_left hfE).1 ((mul_mem_cancel_right (EU.inv_mem hfE)).1 (hS.le (c ⟨d, hd⟩).2).1)
  · rintro _ ⟨d, hd, rfl⟩
    have e : f * ((f : E)⁻¹ * d * f) * (f : E)⁻¹ = d := by group
    refine ⟨(f : E)⁻¹ * d * f, ⟨?_, (hs _).2 (e.symm ▸ hd.2)⟩, congrArg Γ.subtype (by rw [← hp, e])⟩
    change f * ((f : E)⁻¹ * d * f) * (f : E)⁻¹ ∈ B
    rw [e]; exact hd.1
  · obtain ⟨u, rfl⟩ := H2.qs w
    exact ⟨u, rfl, hV2 u, (H2.vS u).2⟩
  · rw [← hp]; exact hS.semi (c d)
  · exact ((IsTopologicalGroup.continuous_conj (f : E)).comp continuous_subtype_val).subtype_mk _
  · change f * (d : E) * (f : E)⁻¹ = _
    rw [hd]; rfl

end
end AbsoluteGrothendieck.LevelTreeComparison.Tw
