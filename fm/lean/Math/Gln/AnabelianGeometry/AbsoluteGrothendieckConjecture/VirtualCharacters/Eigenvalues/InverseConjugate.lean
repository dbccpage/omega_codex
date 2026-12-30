import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Eigenvalues.TracePowers

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
open ComplexConjugate

set_option autoImplicit false

theorem conj_main : CharacterInvEqConj := by
  intro G _ _ θ ⟨d, ρ, hρ⟩ g
  have hn : 0 < Fintype.card G := Fintype.card_pos
  have hg : (ρ g) ^ Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  obtain ⟨S, S', w, h1, h2, hw, hM⟩ := diag_main d _ (ρ g) hn hg
  have hinv : g⁻¹ = g ^ (Fintype.card G - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel hn, pow_card_eq_one]
  rw [hρ, hρ, hinv, map_pow, pow_conj_diag _ S S' w h1 h2 hM, trace_conj_diag S S' _ h2, hM,
    trace_conj_diag S S' w h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => (conj_root hn (hw i)).symm

end AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
