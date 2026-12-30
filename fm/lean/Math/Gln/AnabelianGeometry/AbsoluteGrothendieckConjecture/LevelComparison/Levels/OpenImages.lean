import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.EulerCharacteristic

namespace AbsoluteGrothendieck.LevelTreeComparison.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]
  {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N2 : Subgroup π.ker}
variable {L : Lv x N}

theorem isRigidMarkedGraph_of_isProPLevelWithTree (hp : p ≠ 2) (h : L.IsProPLevelWithTree π) : IsRigidMarkedGraph p L.α1 L.β1 L.y L.G :=
  ⟨hp, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
theorem mem_vt_iff_exists_pre {X : Subgroup π.ker} : X ∈ L.vt ↔ ∃ Y ∈ conjVertexGroups L.G, L.pre Y = X :=
  ⟨fun ⟨v, f, h⟩ => ⟨_, ⟨v, f, rfl⟩, h.symm⟩, by rintro ⟨_, ⟨v, f, rfl⟩, rfl⟩; exact ⟨v, f, rfl⟩⟩
theorem mem_ed_iff_exists_pre {X : Subgroup π.ker} : X ∈ L.ed ↔ ∃ Y ∈ conjCyclicGroups L.G.c, L.pre Y = X :=
  ⟨fun ⟨v, f, h⟩ => ⟨_, ⟨v, f, rfl⟩, h.symm⟩, by rintro ⟨_, ⟨v, f, rfl⟩, rfl⟩; exact ⟨v, f, rfl⟩⟩
theorem mem_cu_iff_exists_pre {X : Subgroup π.ker} : X ∈ L.cu ↔ ∃ Y ∈ conjCyclicGroups L.y, L.pre Y = X :=
  ⟨fun ⟨v, f, h⟩ => ⟨_, ⟨v, f, rfl⟩, h.symm⟩, by rintro ⟨_, ⟨v, f, rfl⟩, rfl⟩; exact ⟨v, f, rfl⟩⟩
theorem mem_edges_union_cusps_iff {X : Subgroup π.ker} : X ∈ L.ed ∪ L.cu ↔ ∃ Y ∈ conjCyclicGroups L.G.c ∪ conjCyclicGroups L.y, L.pre Y = X := by
  simp only [Set.mem_union, mem_ed_iff_exists_pre, mem_cu_iff_exists_pre, or_and_right, exists_or]

theorem levelPreimage_cyc_eq_sup (h : L.IsProPLevelWithTree π) (u : N) : L.pre (Cyc (L.q u)) = Cyc (u : π.ker) ⊔ Op p N := by
  have hN := N.isClosed_of_isOpen h.1
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  refine le_antisymm (fun a ha => ?_) (sup_le (procyclic_le_of_isClosed₄ (pre_closed L hN h.2.1.1
    (Subgroup.isClosed_topologicalClosure _)) ((mem_pre' L u).2 (self_mem_procyclic _))) (proPResidual_le_levelPreimage L h.2.1 _))
  obtain ⟨ha, h2⟩ := (mem_levelPreimage_iff L).1 ha
  rw [← procyclic_map_of_continuous L.q h.2.1.1] at h2
  obtain ⟨d, hd, h2⟩ := h2
  rw [← mul_inv_cancel_left (d : π.ker) a]
  exact Subgroup.mul_mem_sup (CuspGroups₂.grp_map_mem N.subtype continuous_subtype_val hd)
    ((mem_proPResidual_iff_map_eq_one h.2.1 (d⁻¹ * ⟨a, ha⟩)).2 (by rw [map_mul, map_inv, h2, inv_mul_cancel]))
omit [CompactSpace E] in
theorem conj_cyc_inf_sup_proPResidual {s : π.ker} (hs : s ∈ nz N) (f z : π.ker) :
    cj s ((Cyc (f * z * f⁻¹) ⊓ N) ⊔ Op p N) = (Cyc ((s * f) * z * (s * f)⁻¹) ⊓ N) ⊔ Op p N := by
  rw [cj_sup_distrib, cj_inf_distrib, cj_Op_of_mem_nz hs, mem_normaliser_iff_conj_eq.1 hs, Cyc_conj_eq_cj, Cyc_conj_eq_cj, cj_mul_left]
theorem levelPreimage_conj_cusp_eq (h : L.IsProPLevelWithTree π) (b : Fin L.n1) (u : N) {z : π.ker} (hz : z ∈ Cyc (x (L.cb b))) :
    L.pre (cj (L.q u) (Cyc (L.y b))) =
      (Cyc ((u * L.tb b * z) * x (L.cb b) * (u * L.tb b * z)⁻¹) ⊓ N) ⊔ Op p N := by
  rw [pre_cj_q_eq_cj_pre, ← h.2.2.2.2.1 b ⟨_, cu_mem_of_isOpen h.1 _ _⟩ rfl, levelPreimage_cyc_eq_sup h, procyclic_cuspElement_eq_inf h.1,
    conj_cyc_inf_sup_proPResidual (Subgroup.le_normalizer u.2), Cyc_conj_eq_cj, Cyc_conj_eq_cj, cj_mul_left _ z, cj_eq_self_of_mem hz]
theorem cusp_mem_and_normaliser_eq (hp : p ≠ 2) (h : L.IsProPLevelWithTree π) (c : Fin n) (f : π.ker) : (Cyc (f * x c * f⁻¹) ⊓ N) ⊔ Op p N ∈ L.cu ∧
    nz N ⊓ nz ((Cyc (f * x c * f⁻¹) ⊓ N) ⊔ Op p N) = (Cyc (f * x c * f⁻¹) ⊓ nz N) ⊔ Op p N := by
  obtain ⟨b, ⟨rfl, u, hu, z, hz, hf⟩, -⟩ := h.2.2.2.1 c f
  have h1 := levelPreimage_conj_cusp_eq h b ⟨u, hu⟩ hz
  rw [← hf] at h1
  refine ⟨⟨b, _, h1.symm⟩, le_antisymm (fun s hs => ?_) (sup_le (fun w hw => ⟨hw.2, mem_normaliser_iff_conj_eq.2 ?_⟩)
    (le_inf ((proPResidual_le₂ N).trans Subgroup.le_normalizer) (le_sup_right.trans Subgroup.le_normalizer)))⟩
  · obtain ⟨s1, s2⟩ := Subgroup.mem_inf.1 hs
    obtain ⟨b', ⟨e0, u', hu', z', hz', hf'⟩, -⟩ := h.2.2.2.1 (L.cb b) (s * f)
    have h2 := levelPreimage_conj_cusp_eq h b' ⟨u', hu'⟩ (e0 ▸ hz')
    rw [← hf', e0, ← conj_cyc_inf_sup_proPResidual s1, mem_normaliser_iff_conj_eq.1 s2, ← h1, levelPreimage_inj L h.2.1.2.1] at h2
    obtain ⟨m1, -, m3⟩ := cuspDifferenceLowersWeight_holds₂ p hp _ _ _ _ _ _ h.2.2.1 h.2.2.2.2.2.1
    obtain ⟨rfl, m4⟩ := m3 b' b ((L.q ⟨u, hu⟩)⁻¹ * L.q ⟨u', hu'⟩) _ (m1 b').1 (self_mem_procyclic _) (by
      simpa [mul_assoc] using mem_cj_iff.1 (h2.le (mul_mul_inv_mem_conjSubgroup _ (self_mem_procyclic _))))
    have h3 : u' * u⁻¹ ∈ (Cyc (f * x (L.cb b') * f⁻¹) ⊓ N) ⊔ Op p N := by
      rw [← h1]
      refine (mem_pre' L (⟨u', hu'⟩ * ⟨u, hu⟩⁻¹)).2 ?_
      rw [mem_cj_iff]; simpa [mul_assoc] using m4
    have h4 : (u' * u⁻¹)⁻¹ * s = f * (z⁻¹ * z') * f⁻¹ := by
      rw [eq_mul_inv_of_mul_eq hf', hf]
      group
    rw [← mul_inv_cancel_left (u' * u⁻¹) s]
    refine mul_mem (sup_le_sup_right (inf_le_inf_left _ Subgroup.le_normalizer) _ h3) (Subgroup.mem_sup_left
      ⟨?_, (nz N).mul_mem ((nz N).inv_mem (Subgroup.le_normalizer (N.mul_mem hu' (N.inv_mem hu)))) s1⟩)
    rw [h4, Cyc_conj_eq_cj]
    exact mul_mul_inv_mem_conjSubgroup f (mul_mem (inv_mem hz) hz')
  · rw [cj_sup_distrib, cj_inf_distrib, cj_Op_of_mem_nz hw.2, mem_normaliser_iff_conj_eq.1 hw.2, cj_eq_self_of_mem hw.1]

theorem card_locallyConstant_characters_eq {A B : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group B] [TopologicalSpace B] [T2Space B]
    (r : A →* B) (hr : Continuous r) (hs : Function.Surjective r) (P : A → Prop) (hk : ∀ d : A, P d ↔ r d = 1) :
    Nat.card {χ : A →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ ∀ d : A, P d → χ d = 1} =
      Nat.card (ProfiniteSurfaceGroupLocal.ProLQuotients.locallyConstantZModChars p B) := by
  refine (Nat.card_eq_of_bijective (fun χ : ProfiniteSurfaceGroupLocal.ProLQuotients.locallyConstantZModChars p B => (⟨χ.1.comp r,
    (show IsLocallyConstant χ.1 from χ.2).comp_continuous hr, fun d hd => by simp [(hk d).1 hd]⟩ :
      {χ : A →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ ∀ d : A, P d → χ d = 1}))
    ⟨fun a b hab => Subtype.ext (MonoidHom.ext fun d => ?_), fun χ => ?_⟩).symm
  · obtain ⟨d, rfl⟩ := hs d
    exact DFunLike.congr_fun (congrArg Subtype.val hab) d
  · obtain ⟨t, ht⟩ := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_lift r hs χ.1 fun d hd => χ.2.2 d ((hk d).2 hd)
    refine ⟨⟨t, fun s => (hr.isClosedMap.isQuotientMap hr hs).isOpen_preimage.1 ?_⟩, Subtype.ext (MonoidHom.ext ht)⟩
    rw [← Set.preimage_comp, show t ∘ r = χ.1 from funext ht]
    exact χ.2.1 s
theorem hasCharacterRank_levelPreimage_vertexGroup (h : L.IsProPLevelWithTree π) (v : Fin (L.G.r + 1)) :
    HasCharacterRank p (Op p N) (L.pre (L.G.D v)) (2 * L.G.gv v + L.G.nv v - 1) := by
  obtain ⟨s1, s2, -⟩ := h.2.2.2.2.2.2.1.1.1 v
  have : CompactSpace (L.pre (L.G.D v)) := isCompact_iff_compactSpace.1
    (pre_closed L (N.isClosed_of_isOpen h.1) h.2.1.1 s1).isCompact
  let r : L.pre (L.G.D v) →* L.G.D v := (L.q.comp (Subgroup.inclusion (pre_leN L _))).codRestrict _
    fun d => (mem_pre' L _).1 d.2
  have hr : Continuous r := (h.2.1.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hs : Function.Surjective r := fun d => by
    obtain ⟨u, hu⟩ := h.2.1.2.1 d
    exact ⟨⟨u, (mem_pre' L u).2 (hu ▸ d.2)⟩, Subtype.ext hu⟩
  have hk : ∀ d : L.pre (L.G.D v), (d : π.ker) ∈ Op p N ↔ r d = 1 := fun d =>
    (mem_proPResidual_iff_map_eq_one h.2.1 ⟨d, pre_leN L _ d.2⟩).trans ⟨fun a => Subtype.ext a, fun a => congrArg Subtype.val a⟩
  rw [HasCharacterRank, ← ProfiniteSurfaceGroupLocal.ProLQuotients.gr_mark_count p _ _ _ s2]
  exact card_locallyConstant_characters_eq r hr hs _ hk

theorem isOpen_map_subgroupOf_level (h : L.IsProPLevelWithTree π) {U : Subgroup π.ker} (hU : IsOpen (U : Set π.ker)) :
    IsOpen (((U.subgroupOf N).map L.q : Subgroup L.F1) : Set L.F1) := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen h.1).isCompact
  refine (h.2.1.1.isClosedMap.isQuotientMap h.2.1.1 h.2.1.2.1).isOpen_preimage.1 ?_
  exact Subgroup.isOpen_mono (Subgroup.le_comap_map L.q (U.subgroupOf N)) (hU.preimage continuous_subtype_val)
end
end AbsoluteGrothendieck.LevelTreeComparison.Lv
