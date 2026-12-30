import Gln.AbelianVarieties.UniformBounds.RelativeStatements

set_option autoImplicit false
namespace AndrePinkZannierTheory.P
open SiegelZilberPink

theorem exo (n1 : SiegelZilberPink.F.N1) : AndrePinkZannierTheory.ExistsOptimalSubvariety := by
  intro A X 𝓕 Spc hN hS W hW
  obtain ⟨-, -, -, mono, smono⟩ := n1 A X 𝓕 hN
  have key : ∀ U S, IsLeast {S | Spc S ∧ U ⊆ S} S →
      F.defect X 𝓕 Spc U = F.dim X 𝓕 S - F.dim X 𝓕 U := by
    intro U S hL
    have h : sInf {n | ∃ S, Spc S ∧ U ⊆ S ∧ F.dim X 𝓕 S = n} = F.dim X 𝓕 S := by
      refine le_antisymm (Nat.sInf_le ⟨S, hL.1.1, hL.1.2, rfl⟩) (le_csInf ⟨_, S, hL.1.1, hL.1.2, rfl⟩ ?_)
      intro n hn
      obtain ⟨S', h1, h2, h3⟩ := hn
      rw [← h3]
      exact mono _ _ (hL.2 ⟨h1, h2⟩)
    rw [F.defect, h]
  obtain ⟨S0, hS0⟩ := hS.2 W hW
  have dW := key W S0 hS0
  have le0 : F.dim X 𝓕 W ≤ F.dim X 𝓕 S0 := mono _ _ hS0.1.2
  refine ⟨key W, by omega, ⟨fun h0 => ?_, fun hw => ?_⟩, fun V hV => ?_⟩
  · rcases Set.eq_or_ssubset_of_subset hS0.1.2 with e | ss
    · rw [e]; exact hS0.1.1
    · have := (smono W hW).2 S0 (hS.1 S0 hS0.1.1) ss
      omega
  · rw [key W W ⟨⟨hw, subset_rfl⟩, fun S hS' => hS'.2⟩, sub_self]
  · have sub : ∀ U, F.Closed X 𝓕 U → U ⊆ X := by
      rintro U ⟨T, -, rfl⟩ τ hτ
      exact hτ.1
    let P : Set A → Prop := fun U => F.Subvariety X 𝓕 U ∧ W ⊆ U ∧ U ⊆ V ∧
      F.defect X 𝓕 Spc U ≤ F.defect X 𝓕 Spc W
    have hne : ({d | ∃ U, P U ∧ F.dim X 𝓕 U = d} : Set ℕ).Nonempty :=
      ⟨_, W, ⟨hW, subset_rfl, hV, le_rfl⟩, rfl⟩
    have hbd : BddAbove ({d | ∃ U, P U ∧ F.dim X 𝓕 U = d} : Set ℕ) := by
      refine ⟨F.dim X 𝓕 X, ?_⟩
      rintro d ⟨U, hU, rfl⟩
      exact mono _ _ (sub U hU.1.1)
    obtain ⟨U, hU, e⟩ := Nat.sSup_mem hne hbd
    refine ⟨U, ⟨hU.1, hU.2.2.1, fun U' hU' ss hV' => ?_⟩, hU.2.1, hU.2.2.2⟩
    by_contra hc
    have hP : P U' := ⟨hU', hU.2.1.trans ss.subset, hV', (not_lt.1 hc).trans hU.2.2.2⟩
    have h1 : F.dim X 𝓕 U' ≤ F.dim X 𝓕 U := e ▸ le_csSup hbd ⟨U', hP, rfl⟩
    have h2 := (smono U hU.1).2 U' hU' ss
    omega

end AndrePinkZannierTheory.P
