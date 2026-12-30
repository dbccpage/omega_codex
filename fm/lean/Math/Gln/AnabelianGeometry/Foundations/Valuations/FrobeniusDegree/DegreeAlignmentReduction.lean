import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.FrobeniusOfEveryDegree
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.InactiveCaseLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic

noncomputable section

namespace PadicSections
namespace G

open HE

theorem frobeniiEqualDegree_of_frobeniusPartnerAtLevel : FrobeniusPartnerAtLevel → FrobeniiEqualDegree := by
  intro hSD p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htk e1 MD hC hN1 hN2 hCo hN4 hK3
    s ta W s' ta' W' hs hW hs' hW' m' hm
  have hp : p.Prime := Fact.out
  have : CharP (Cl K) p := TrivialPartnerConstants.charCl (ka := ka) p
  have : CharP D.Om p := (CharP.charP_iff_prime_eq_zero hp).2 (datum_natCast_char_eq_zero (ka := ka) D hR)
  have hO := hR.2.1
  have hSDi := hSD p l hl hpl ka K hK D hR io ch hKo m t ht htk e1 MD hC hN1 hN2 hCo hN4 hK3
  obtain ⟨n, hn1, hA⟩ := FrobeniusDivisibleDegrees.side p l D hl hpl hO io ch t m e1 MD hC hN4 hSDi hs hW m' hm
  obtain ⟨n', hn1', hA'⟩ := FrobeniusDivisibleDegrees.side p l D hl hpl hO io ch t m e1 MD hC hN4 hSDi hs' hW' m' hm
  have hnn : n * n' ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨b, hb, hlc⟩ := OrderModPrimePower.big p l hp hl hpl ((n * n').factorization l)
  have hf := OrderModPrimePower.ord_pos p l b hp hl hpl
  have hd := Nat.ordCompl_pos l hnn
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self (n * n') l
  have hnN : n * n' ∣ orderOf (p : ZMod (l ^ b)) * ordCompl[l] (n * n') := by
    have h := mul_dvd_mul_right hlc (ordCompl[l] (n * n'))
    rwa [hsplit] at h
  have hN1 : 1 ≤ orderOf (p : ZMod (l ^ b)) * ordCompl[l] (n * n') := Nat.mul_pos hf hd
  obtain ⟨ph, hph, hF, hy⟩ := hA b hb _ hN1 ((Dvd.intro _ rfl).trans hnN) (dvd_mul_right _ _)
  obtain ⟨ph', hph', hF', hy'⟩ := hA' b hb _ hN1 ((Dvd.intro_left _ rfl).trans hnN) (dvd_mul_right _ _)
  refine ⟨b, orderOf (p : ZMod (l ^ b)), orderOf (p : ZMod (l ^ b)) * ordCompl[l] (n * n'), hb, hf,
    CyclotomicLevelOrder.Qb_eq_pow_orderOf hp hl hpl hO b,
    (dvd_pow_self l (by omega)).trans (OrderModPrimePower.dvd_pow_ord p l b hp), dvd_mul_right _ _, ?_,
    ph, hph, ph', hph', hF, hF', hy, hy'⟩
  rw [Nat.mul_div_cancel_left _ hf]
  exact (Nat.coprime_ordCompl hl hnn).symm

end G
end PadicSections

end
