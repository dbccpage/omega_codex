import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Decomposition.TraceSplitting

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.IrreducibleDecomposition₃
noncomputable section

open Module

theorem irred_lin {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    (h : Irred ρ) : (lin ρ).IsIrreducible := by
  obtain ⟨hd, hW⟩ := h
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro e
    have e' := congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top (α := Submodule ℂ (Fin d → ℂ)) e'
  · intro W
    rcases hW W.toSubmodule (fun g v hv => by
        simpa [Matrix.toLin'_apply] using W.apply_mem_toSubmodule g hv) with e | e
    · exact Or.inl (Subrepresentation.toSubmodule_injective e)
    · exact Or.inr (Subrepresentation.toSubmodule_injective e)

open Classical in
theorem irreducible_orthonormal_of_inv_eq_conj (hC : CharacterInvEqConj) : IrreducibleCharactersOrthonormal := by
  intro G _ _ ξ η hξi hηi
  obtain ⟨d1, ρ1, h1, e1⟩ := hξi
  obtain ⟨d2, ρ2, h2, e2⟩ := hηi
  have := irred_lin ρ1 h1
  have := irred_lin ρ2 h2
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  have hξ : ξ = (lin ρ1).character := funext fun g => by rw [e1, lin_char]
  have hη : η = (lin ρ2).character := funext fun g => by rw [e2, lin_char]
  have hηc : IsMatrixRepCharacter η := ⟨d2, ρ2, e2⟩
  have key : ip ξ η = (Nat.card G : ℂ)⁻¹ * ∑ g, ξ g * η g⁻¹ := by
    simp only [ip, Nat.card_eq_fintype_card]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hC G η hηc g]
  rw [key]
  split_ifs with h
  · rw [← h, hξ, Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
    simp
  · have t := Representation.char_orthonormal (lin ρ1) (lin ρ2)
    rw [if_neg] at t
    · rw [hξ, hη, t]
    · rintro ⟨φ⟩
      exact h (hξ.trans ((Representation.char_iso φ).symm.trans hη.symm))

end
end AbsoluteGrothendieck.VirtualCharacterLemmas.IrreducibleDecomposition₃
