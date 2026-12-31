import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.PairingBimultiplicative
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.SemilinearInvariance
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

theorem pairingCharSemilinearTrivial_of_weilPairing (q : ℕ) (hP : WeilPairingExists₂.{0}) (hNG : FixedPointsCoprimePartOrder.{0}) (hDiv : Pic0DivisibleCharZeroOrAlgOverFinite) :
    PairingCharSemilinearTrivial.{0} q := by
  intro k F _ _ _ _ _ hq hk hF m hG β κ hβk hβπ M hM hβM c hc
  obtain ⟨hco, -⟩ := pairing_frobeniusModel_N0_coprime_and_mem_T0_iff hNG hq m hG
  have hN := one_le_pairing_level_of_coprime hq m hco
  have hN0 := pairing_N0_cast hq m hco
  have hp := (frobeniusModel_isWeilPairing hP hF m hN hN0).2
  have hcomm : ∀ x, PicardZero.push placeDegreeAutInvariant_holds β (m.piP x) =
      m.piP (PicardZero.push placeDegreeAutInvariant_holds β x) := fun x =>
    pairing_pic0_comm placeDegreeAutInvariant_holds β m.pi hβπ x
  have hc' : m.piP c = c := hc
  have hβc : m.piP (PicardZero.push placeDegreeAutInvariant_holds β c) = PicardZero.push placeDegreeAutInvariant_holds β c := by
    rw [← hcomm, hc']
  refine ⟨hβc, ?_⟩
  have hM1 : m.N0 • M = 0 := hM.1
  have hpM := nsmul_frobenius_pic0_eq_zero_of_torsion m M hM1
  have h0 : ∀ y : PicardZero k F, m.N0 • y = 0 → m.eP 0 y = 1 := fun y hy =>
    torsion_pairing_zero_left hN hp.1 hp.2.1 y hy
  obtain ⟨τ, hτ⟩ := pairing_frobenius_exists_ringEquiv_eq_pow_char_pow k hq κ
  have hK : ActsOnConstantsBy β τ := fun c => by rw [hβk, hτ]
  have hinv : ∀ y, m.N0 • y = 0 →
      m.eP (m.piP M) (PicardZero.push placeDegreeAutInvariant_holds β y) = m.eP (m.piP M) y := by
    intro y hy
    have hβy := pairing_tors_push placeDegreeAutInvariant_holds β m.N0 y hy
    apply eq_of_pow_char_pow_eq_of_isAlgClosed_for_frobenius_for_pairing hq κ
    have hgal := hp.2.2.2 placeDegreeAutInvariant_holds β τ hK (m.piP M) y hpM hy
    rw [hτ] at hgal
    rw [← hgal, ← torsion_pairing_nsmul_left hp.2.1 h0 _ _ hpM hβy (q ^ κ), hcomm M, hβM, map_nsmul]
  obtain ⟨B, -, hB⟩ := pairingChar_exists_nsmul_preimage m c (hDiv k F (isCharZeroOrAlgOverFinite_of_pow_eq_self q hq hk) hF m.N0 hN hN0 c)
  have hmem : PicardZero.push placeDegreeAutInvariant_holds β c - c ∈ m.G := by
    change m.piP (PicardZero.push placeDegreeAutInvariant_holds β c - c) = PicardZero.push placeDegreeAutInvariant_holds β c - c
    rw [map_sub, hβc, hc']
  have hb : m.N0 • (PicardZero.push placeDegreeAutInvariant_holds β B - B) = PicardZero.push placeDegreeAutInvariant_holds β c - c := by
    rw [smul_sub, ← map_nsmul, hB]
  rw [pairingChar_eq_weilPairing_of_nsmul_eq hq m hN hp M hM _ hmem _ hb]
  have hy := tors_move m B c hc hB
  have hs : m.piP (PicardZero.push placeDegreeAutInvariant_holds β B - B) - (PicardZero.push placeDegreeAutInvariant_holds β B - B) =
      PicardZero.push placeDegreeAutInvariant_holds β (m.piP B - B) + -(m.piP B - B) := by
    rw [map_sub, map_sub, ← hcomm B]; abel
  have hny : m.N0 • (-(m.piP B - B)) = 0 := by rw [smul_neg, hy, neg_zero]
  rw [hs, skew_pairing_add_right hp.2.1 hp.2.2.1 _ _ _ hpM
    (pairing_tors_push placeDegreeAutInvariant_holds β m.N0 _ hy) hny, hinv _ hy,
    skew_pairing_neg_right hN hp.1 hp.2.1 hp.2.2.1 _ _ hpM hy]
  exact mul_inv_cancel₀ (torsion_pairing_ne_zero hN hp.1 _ _ hpM hy)

end O
end PadicSections
