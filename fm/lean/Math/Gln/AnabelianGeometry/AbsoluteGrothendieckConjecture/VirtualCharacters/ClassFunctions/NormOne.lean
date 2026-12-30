import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.ClassFunctions.BesselInequality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.CompactGroups.VirtualCharacters

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.X
open AbsoluteGrothendieck.VirtualCharacterLemmas

theorem normOneVirtualIrreducible_of_constituents (hV : VirtualCharacterConstituents) : NormOneVirtualIrreducible := by
  intro P _ _ _ _ θ N0 hθ _ ho0 hinv hnorm hpos
  obtain ⟨N, hN, ho, hf⟩ := CompactGroupCharacters.virtualCharacterFiniteQuotient_holds P θ hθ
  obtain ⟨θ', hθ', e⟩ := hf N le_rfl
  have := CompactGroupCharacters.finite_quot N ho
  have := CompactGroupCharacters.finite_quot N0 ho0
  have := Fintype.ofFinite (P ⧸ N)
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : N0.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hn := CompactGroupCharacters.nrm_main P (fun g => ‖θ g‖ ^ 2) N0 N (fun g x hx => by simp only [hinv g x hx])
    (fun g x hx => by simp only [e, QuotientGroup.mk_mul_of_mem g hx])
  have h0 : (N0.index : ℝ) ≠ 0 := by exact_mod_cast Subgroup.FiniteIndex.index_ne_zero
  rw [hnorm, mul_comm] at hn
  have hn2 := mul_right_cancel₀ h0 hn
  simp only [e, QuotientGroup.out_eq', finsum_eq_sum_of_fintype] at hn2
  obtain ⟨s, m, h1, h2, -, -, h5⟩ := hV _ θ' hθ'
  have hc : (Fintype.card (P ⧸ N) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← hn2, Subgroup.index, Nat.card_eq_fintype_card] at h5
  have h6 : ∑ ξ ∈ s, m ξ ^ 2 = 1 := by
    have := mul_left_cancel₀ hc (h5.symm.trans (mul_one _).symm)
    exact_mod_cast this
  have h7 : ∀ ξ ∈ s, 1 ≤ m ξ ^ 2 := fun ξ hξ => (one_le_sq_iff_one_le_abs _).mpr
    (Int.one_le_abs (h1 ξ hξ).2)
  have h8 : (s.card : ℤ) ≤ 1 := by
    have := Finset.card_nsmul_le_sum s _ _ h7
    simpa [h6] using this
  have h9 : s.card = 1 := by
    have : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at h6
    have := this.card_pos
    omega
  obtain ⟨ξ, rfl⟩ := Finset.card_eq_one.mp h9
  obtain ⟨⟨d, ρ, hρ, eρ⟩, -⟩ := h1 ξ (Finset.mem_singleton_self _)
  simp only [Finset.sum_singleton] at h2 h6
  have hm : m ξ = 1 := by
    rcases (by simpa [sq, mul_self_eq_one_iff] using h6 : m ξ = 1 ∨ m ξ = -1) with h | h
    · exact h
    · exfalso
      rw [e, h2, h, eρ] at hpos
      simp at hpos
      exact absurd hpos (not_lt.mpr (Nat.cast_nonneg d))
  refine ⟨d, ρ.comp (QuotientGroup.mk' N), CompactGroupCharacters.lc_mk N ho ρ, ⟨hρ.1, fun W hW => hρ.2 W ?_⟩,
    fun g => by rw [e, h2, hm, eρ]; simp⟩
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact hW g

theorem unitVirtualCharacterIsHom_of_constituents (hV : VirtualCharacterConstituents) : UnitVirtualCharacterIsHom := by
  intro P _ _ _ _ θ hθ h1 h2
  obtain ⟨d, ρ, hl, -, e⟩ := normOneVirtualIrreducible_of_constituents hV P θ ⊤ hθ inferInstance isOpen_univ
    (fun g x _ => by rw [h1, h1]) (by
      have : Subsingleton (P ⧸ (⊤ : Subgroup P)) := QuotientGroup.subsingleton_quotient_top
      have : Unique (P ⧸ (⊤ : Subgroup P)) := uniqueOfSubsingleton ((1 : P) : P ⧸ (⊤ : Subgroup P))
      rw [finsum_unique]
      simp [h1]) (by simp [h2])
  have hd : d = 1 := by
    have := e 1
    rw [h2] at this
    simpa using this.symm
  subst hd
  refine ⟨?_, fun g h => ?_⟩
  · rw [funext e]; exact hl.comp Matrix.trace
  · simp [e, Matrix.trace_fin_one, Matrix.mul_apply]

end AbsoluteGrothendieck.VirtualCharacterLemmas.X
