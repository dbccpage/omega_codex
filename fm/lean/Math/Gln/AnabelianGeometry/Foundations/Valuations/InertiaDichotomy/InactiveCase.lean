import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaDichotomy.InactiveCaseLemmas

noncomputable section

namespace PadicSections
namespace G
namespace TrivialPartnerCase

open HE Polynomial TrivialPartnerConstants

theorem inact_holds : TrivialPartnersTrivialPart := by
  intro p l _ hl hpl ka K _ _ _ _ _ hF D hR io ch hK m t ht htk e1 MD hC hN1 hN2 hNC hN4 hK3
    s ta hs h0 m' b e hm hb hge P Q hPQ hPt hQt
  obtain ⟨hE1, hDat, hBas, hCj, hLev, -, hC3, hStar⟩ := hC
  haveI := charCl (ka := ka) (K := K) p
  have hconst : ∀ c ∈ kSet (K := K) p, ta c = c := inert_const p ta s hs.2.1
  obtain ⟨hCCeq, h01, -⟩ := hDat
  have hta1 : (ta, (1 : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetLevelZero p D e1 t m := by
    obtain ⟨x, hx⟩ := h01.onto ⟨ta, hs.1⟩
    rw [hCCeq] at hx
    have hx1 := h0 x hx
    subst hx1
    exact hx
  have htae1 : (ta ^ e, (1 : RatFuncZModGaloisGroup p)) ∈ PartnerPairLimitSetLevelZero p D e1 t m := by
    have hm0 : ((⟨ta, hs.1⟩ : (D.Km m).fixingSubgroup), (1 : RatFuncZModGaloisGroup p)) ∈ MD.CC := by
      rw [hCCeq]; exact hta1
    have := h01.pow _ _ _ _ (ProfiniteInteger.ofNat e) hm0 (isProfinitePow_ofNat _ e) (isProfinitePow_ofNat _ e)
    rw [hCCeq] at this
    simpa using this
  have hg : ta ^ e ∈ barPart (K := K) p (GLa l D m' b) := ⟨hge, const_pow p hconst e⟩
  have hpl' : IsProLElement l (ta ^ e) := proL_pow l hs.2.2.1 e
  obtain ⟨-, hB2, -⟩ := hBas m' b hm
  obtain ⟨x, hx⟩ := hB2 (ta ^ e) hge
  have hx1 : x = 1 := by
    obtain ⟨c, y, hy, hyc⟩ := (hCj m' b hm (ta ^ e) hge 1).1 htae1
    have hy1 : y = 1 := by
      calc y = c⁻¹ * (c * y * c⁻¹) * c := by group
        _ = 1 := by rw [← hyc]; group
    subst hy1
    obtain ⟨c', -, hc'⟩ := hC3 m' b hm (ta ^ e) hge (Or.inl ⟨hpl', hg⟩) 1 hy x hx
    simpa using hc'
  subst hx1
  have hchar : (p : D.Om) = 0 := datum_natCast_char_eq_zero (ka := ka) D hR
  haveI : CharP D.Om p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hchar
  have hQb := two_le_Qb p l hl hpl D b
  have hP0 : P ≠ 0 := fun h => hPt (by rw [h, eval_zero])
  have hQ0 : Q ≠ 0 := fun h => hQt (by rw [h, eval_zero])
  have hv : (cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p) ≠ 0 :=
    div_ne_zero (eval_ne p D e1 hE1 P hP0 fun n => (hPQ n).1.2)
      (eval_ne p D e1 hE1 Q hQ0 fun n => (hPQ n).2.2)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((cMapE1 p D e1 P).eval (cX p) / (cMapE1 p D e1 Q).eval (cX p)) (by omega : 0 < Qb l D b - 1)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hw
    exact hv hw.symm
  obtain ⟨z, hzk, hz, hch⟩ := hStar m' b hm hb (ta ^ e) 1 hx P Q hPQ hPt hQt w hw0 hw
  have hz1 : z = 1 := by
    refine hE1.1 hzk (one_kOm p D) ?_
    rw [hz, hE1.2.2.1]
    simp [hw0]
  rw [hch, hz1, hK.1.2.2.1]
  exact ⟨1, Nat.coprime_one_left l, by simp⟩

end TrivialPartnerCase
end G
end PadicSections

end
