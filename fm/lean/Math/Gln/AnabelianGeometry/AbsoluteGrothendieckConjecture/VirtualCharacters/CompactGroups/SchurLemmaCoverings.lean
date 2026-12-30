import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.FiniteGroupStatements

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.CompactGroupCharacters
open AbsoluteGrothendieck.VirtualCharacterLemmas

theorem schurLemmaMatrix_holds₂ : SchurLemmaMatrix := by
  intro G _ d ρ M hρ hM
  have : Nonempty (Fin d) := ⟨⟨0, hρ.1⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨c, ?_⟩
  have hW := hρ.2 (Module.End.eigenspace (Matrix.toLin' M) c) (by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    simp only [Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hM g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul])
  rcases hW with h | h
  · exact absurd h hc
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have : v ∈ Module.End.eigenspace (Matrix.toLin' M) c := by rw [h]; trivial
    rw [Module.End.mem_eigenspace_iff] at this
    rw [this]; simp

theorem lin_main : CommutativeIrreducibleDegreeOne := by
  intro G _ d ρ hρ hc
  have hd := hρ.1
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : Fin d → ℂ)
  have hW := hρ.2 (Submodule.span ℂ {v}) (by
    intro g w hw
    obtain ⟨c, hc'⟩ := schurLemmaMatrix_holds₂ G d ρ (ρ g) hρ (hc g)
    rw [hc', Matrix.smul_mulVec, Matrix.one_mulVec]
    exact Submodule.smul_mem _ _ hw)
  rcases hW with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.mp h) hv
  · have h1 := finrank_span_singleton (K := ℂ) hv
    rw [h, finrank_top] at h1
    simpa using h1

theorem tw_main : IrreducibleLinearTwist := by
  rintro G _ ξ μ ⟨d, ρ, hρ, hξ⟩
  let σ : G →* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun g => μ g • ρ g
      map_one' := by simp
      map_mul' := by intro g h; simp [smul_smul, mul_comm] }
  refine ⟨d, σ, ⟨hρ.1, fun W hW => hρ.2 W fun g v hv => ?_⟩, fun g => ?_⟩
  · have h1 := W.smul_mem (μ g⁻¹) (hW g v hv)
    have h2 : μ g⁻¹ * μ g = 1 := by rw [← map_mul]; simp
    have h3 : (σ g).mulVec v = μ g • (ρ g).mulVec v := Matrix.smul_mulVec _ _ _
    rwa [h3, smul_smul, h2, one_smul] at h1
  · simp [σ, hξ]

variable (l : ℕ) [hl : Fact l.Prime]

theorem le_index {G : Type} [Group G] [Fintype G] (hG : IsPGroup l G) (K : Subgroup G)
    (hK : K ≠ ⊤) : l * Nat.card K ≤ Fintype.card G := by
  obtain ⟨k, hk⟩ := hG.index K
  have h1 : K.index ≠ 1 := fun h => hK (Subgroup.index_eq_one.mp h)
  have hk0 : k ≠ 0 := by rintro rfl; exact h1 (by simpa using hk)
  have h2 : l ≤ K.index := by rw [hk]; exact Nat.le_self_pow hk0 l
  rw [← Nat.card_eq_fintype_card, ← K.index_mul_card]
  exact Nat.mul_le_mul_right _ h2

theorem den_main : PGroupSubgroupOfSmallIndexEqTop l := by
  intro G _ _ K hG h
  by_contra hK
  exact absurd (le_index l hG K hK) (not_le.mpr h)

theorem cov_main : PGroupNotCoveredByFew l := by
  classical
  intro G _ _ ι s K hG hs hcov
  by_contra hno
  push Not at hno
  have h1 : (Finset.univ : Finset G) ⊆ s.biUnion fun i => Finset.univ.filter (· ∈ K i) := by
    intro g _
    obtain ⟨i, hi, hg⟩ := hcov g
    exact Finset.mem_biUnion.mpr ⟨i, hi, by simpa using hg⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h3 : l * Fintype.card G ≤ ∑ i ∈ s, Fintype.card G := by
    calc l * Fintype.card G ≤ l * ∑ i ∈ s, (Finset.univ.filter (· ∈ K i)).card :=
          Nat.mul_le_mul_left _ (by simpa using h2)
      _ = ∑ i ∈ s, l * Nat.card (K i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ _ := Finset.sum_le_sum fun i hi => le_index l hG _ (hno i hi)
  rw [Finset.sum_const, smul_eq_mul] at h3
  have := Nat.le_of_mul_le_mul_right h3 Fintype.card_pos
  omega

end AbsoluteGrothendieck.VirtualCharacterLemmas.CompactGroupCharacters
