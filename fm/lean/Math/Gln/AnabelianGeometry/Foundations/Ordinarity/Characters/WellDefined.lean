import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.PairingBimultiplicative

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

theorem pairingCharBimultiplicative_of_pairing (q : ℕ) (hP : WeilPairingExists₂.{u}) (hNG : FixedPointsCoprimePartOrder.{u}) (hDiv : PicZeroDivisible.{u}) :
    PairingCharBimultiplicative.{u} q := by
  intro k F _ _ _ _ _ hq _ hF m hG M M' c c' b hM hM' hc hc' hb
  obtain ⟨hco, -⟩ := pairing_frobeniusModel_N0_coprime_and_mem_T0_iff hNG hq m hG
  have hN := one_le_pairing_level_of_coprime hq m hco
  have hN0 := pairing_N0_cast hq m hco
  have hp := (frobeniusModel_isWeilPairing hP hF m hN hN0).2
  have hex : ∀ x : PicardZero k F, ∃ y, m.N0 • y = x := fun x => hDiv k F hF m.N0 hN x
  refine ⟨pairingChar_eq_weilPairing_of_nsmul_eq hq m hN hp M hM c hc b hb, pairingChar_pow_level_eq_one m hp M hM.1 c hc ⟨b, hb⟩,
    pairingChar_add_left m hp M M' hM.1 hM'.1 c hc ⟨b, hb⟩,
    pairingChar_add_right hq m hN hp M hM c c' hc hc' ⟨b, hb⟩ (hex c')⟩

end O
end PadicSections
