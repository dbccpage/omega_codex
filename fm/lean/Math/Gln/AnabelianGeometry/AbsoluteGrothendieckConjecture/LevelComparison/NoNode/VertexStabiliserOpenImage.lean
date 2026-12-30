import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.InducedActions

namespace AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] {π : E →* Γ}

omit [IsTopologicalGroup E] [CompactSpace E] in
theorem isClosed_ker_of_continuous (h : Continuous π) : IsClosed (π.ker : Set E) := by
  rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage h
omit [CompactSpace E] in
theorem isClosed_extensionNormaliser (h : Continuous π) {V : Subgroup π.ker} (hV : IsClosed (V : Set π.ker)) :
    IsClosed (ExtensionNormaliser π V : Set E) :=
  isClosed_normaliser_of_isClosed₂ ((isClosed_ker_of_continuous h).isClosedEmbedding_subtypeVal.isClosedMap _ hV)
theorem isOpen_range_levelVertexStabiliser (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (h : Continuous π) (hs : Function.Surjective π)
    {EU : Subgroup E} {N' V' : Subgroup π.ker} (hEU : IsOpen (EU : Set E)) (hN : IsOpen (ExtensionNormaliser π N' : Set E))
    (hV : IsClosed (V' : Set π.ker)) (hle : ∀ u ∈ N', (u : E) ∈ EU) {r : ℕ} (V : Fin r → Subgroup π.ker)
    (hr : ∀ e ∈ ExtensionNormaliser π N', ∃ (i : Fin r), ∃ u ∈ N', cE π e V' = cj u (V i)) :
    IsClosed ((EU ⊓ Sv π N' V' : Subgroup E) : Set E) ∧
      IsOpen ((prj π (EU ⊓ Sv π N' V')).range : Set (padicAbsGaloisGroup p)) := by
  have hcl : IsClosed ((EU ⊓ Sv π N' V' : Subgroup E) : Set E) :=
    (EU.isClosed_of_isOpen hEU).inter (((ExtensionNormaliser π N').isClosed_of_isOpen hN).inter (isClosed_extensionNormaliser h hV))
  refine ⟨hcl, ?_⟩
  set A : Subgroup E := EU ⊓ Sv π N' V' with hA
  let φ : E →* padicAbsGaloisGroup p := Γ.subtype.comp π
  have hφ : Continuous φ := continuous_subtype_val.comp h
  have e1 : (prj π A).range = A.map φ := by
    ext σ
    exact ⟨fun ⟨a, ha⟩ => ⟨a, a.2, ha⟩, fun ⟨a, ha, e⟩ => ⟨⟨a, ha⟩, e⟩⟩
  have e2 : φ.range = Γ := by
    ext σ
    refine ⟨fun ⟨a, ha⟩ => ha ▸ (π a).2, fun hσ => ?_⟩
    obtain ⟨a, ha⟩ := hs ⟨σ, hσ⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  let B : Subgroup E := EU ⊓ ExtensionNormaliser π N'
  have hB : IsOpen (B : Set E) := hEU.inter hN
  choose i u hu hi using fun e : B => hr e e.2.2
  have hfin : Finite (B ⧸ (A ⊔ φ.ker).subgroupOf B) := by
    refine Finite.of_injective (fun t => i t.out) fun t t' e => ?_
    rw [← t.out_eq', ← t'.out_eq']
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    have e' : i t.out = i t'.out := e
    generalize t.out = a at e'
    generalize t'.out = b at e'
    have hw : u a * (u b)⁻¹ ∈ N' := N'.mul_mem (hu a) (N'.inv_mem (hu b))
    have h1 : (a : E)⁻¹ * (u a * (u b)⁻¹ : π.ker) * b ∈ A := by
      refine ⟨EU.mul_mem (EU.mul_mem (EU.inv_mem a.2.1) (hle _ hw)) b.2.1,
        (ExtensionNormaliser π N').mul_mem ((ExtensionNormaliser π N').mul_mem ((ExtensionNormaliser π N').inv_mem a.2.2)
          ((coe_NE π).2 (Subgroup.le_normalizer hw))) b.2.2, (mem_extNormaliser_iff_conj_eq π).2 ?_⟩
      rw [cE_mul_left, cE_mul_left, hi b, cE_coe_eq_cj, cj_mul_left, cj_inv_cj₂, ← e', ← hi a, cE_inv_cE]
    have h2 : (b : E)⁻¹ * ((u a * (u b)⁻¹ : π.ker) : E)⁻¹ * b ∈ φ.ker := by
      have : π ((u a * (u b)⁻¹ : π.ker) : E) = 1 := (u a * (u b)⁻¹).2
      show ((π _ : Γ) : padicAbsGaloisGroup p) = 1
      rw [map_mul, map_mul, map_inv, map_inv, this]
      simp
    convert Subgroup.mul_mem_sup h1 h2 using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have : Finite (E ⧸ B) := B.quotient_finite_of_isOpen hB
  have : Finite (padicAbsGaloisGroup p ⧸ Γ) := Γ.quotient_finite_of_isOpen hΓ
  have h3 : ((A ⊔ φ.ker) ⊓ B).index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index (inf_le_right : (A ⊔ φ.ker) ⊓ B ≤ B), Subgroup.inf_relIndex_right]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite
  have h4 : (A ⊔ φ.ker).index ≠ 0 := ne_zero_of_dvd_ne_zero h3 (Subgroup.index_dvd_of_le inf_le_left)
  have : (A.map φ).FiniteIndex := ⟨by
    rw [Subgroup.index_map, e2]
    exact mul_ne_zero h4 Subgroup.index_ne_zero_of_finite⟩
  rw [e1]
  refine Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_
  rw [Subgroup.coe_map]
  exact (hcl.isCompact.image hφ).isClosed

end
end AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
