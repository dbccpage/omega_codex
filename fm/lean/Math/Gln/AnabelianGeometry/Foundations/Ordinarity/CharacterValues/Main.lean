import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.IndependenceOfData

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V PadicSections.Z

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem exists_isCharDatum [IsAlgClosed k] (hMove : DivisorMovingLemma₂.{u}) (hDP : PrincipalDivisorDegreeZero₄.{u})
    (hF : IsFunField k F) {q : ℕ} (m : FrobeniusModel q k F) (D E : HDiv k F) (hD : D.deg = 0)
    (hA : Pic0ClassOfDegZero D hD ∈ m.A) (hER : m.IsRat E) :
    ∃ p : HDiv k F × F, m.IsCharDatum D E p.1 p.2 := by
  obtain ⟨g, G, hg0, hGd, hGoff⟩ := hMove k F hF D E.support
  have hGP : G ∈ Prin k F := ⟨g, hg0, hGd⟩
  have hD'D : D + G - D ∈ Prin k F := by simpa using hGP
  have hD' := deg_eq_zero_of_sub_mem_prin hDP hF hD'D hD
  have hcl : Pic0ClassOfDegZero (D + G) hD' = Pic0ClassOfDegZero D hD := pic0_mk_eq_iff_sub_mem_prin.2 hD'D
  have hQ : m.Q • (D + G) - HDiv.push m.pi (D + G) ∈ Prin k F := by
    have h1 : m.piP (Pic0ClassOfDegZero (D + G) hD') = m.Q • Pic0ClassOfDegZero (D + G) hD' := by rw [hcl]; exact hA.2
    have h2 : (QuotientAddGroup.mk (⟨HDiv.push m.pi (D + G), deg_push_eq_zero_of_deg_eq_zero m.pi hD'⟩ :
        DegreeZeroDivisors k F) : PicardZero k F) = QuotientAddGroup.mk (m.Q • (⟨D + G, hD'⟩ : DegreeZeroDivisors k F)) := by
      rw [QuotientAddGroup.mk_nsmul]; exact h1
    have h4 := (Prin k F).neg_mem (pic0_mk_eq_iff_sub_mem_prin.1 h2)
    rw [neg_sub] at h4
    exact h4
  obtain ⟨h, hh0, hh⟩ := hQ
  refine ⟨⟨D + G, h⟩, hD'D, hh0, hh, fun V hV => ⟨hGoff V (Finsupp.mem_support_iff.2 hV), ?_⟩⟩
  rw [divisor_push_apply]
  apply hGoff
  rw [Finsupp.mem_support_iff, ← divisor_push_apply, show HDiv.push m.pi E = E from hER]
  exact hV

theorem pairingCharEqEval_of_weilReciprocity (q : ℕ) (hWell : PairingCharBimultiplicative.{u} q) (hWR : WeilReciprocity₂.{u})
    (hMove : DivisorMovingLemma₂.{u}) (hPairStatement : WeilPairingExists₂.{u}) (hDiv : PicZeroDivisible.{u})
    (hEx : ExistsPrincipalDivisor.{u} q) (hD1 : PlacesHaveDegreeOne.{u}) (hDP : PrincipalDivisorDegreeZero₄.{u})
    (hNG : FixedPointsCoprimePartOrder.{u}) : PairingCharEqEval.{u} q := by
  intro k F _ _ _ _ _ hq hfin hF m hG D E hD hE hA hER
  have hq2 : 1 ≤ 2 * q := by have := hq.two_le; omega
  have hcop : m.N0.Coprime (2 * q) := (hNG (PicardZero k F) m.piP (2 * q) hq2 hG).1
  have hN1 : 1 ≤ m.N0 := by
    rcases Nat.eq_zero_or_pos m.N0 with h0 | h0
    · rw [h0, Nat.coprime_zero_left] at hcop; omega
    · exact h0
  have hNk : (m.N0 : k) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff k q] at h0
    have h3 : q ∣ Nat.gcd m.N0 (2 * q) := Nat.dvd_gcd h0 (dvd_mul_left q 2)
    rw [Nat.Coprime.gcd_eq_one hcop] at h3
    exact hq.one_lt.ne' (Nat.dvd_one.1 h3)
  obtain ⟨e0, he0⟩ := hPairStatement k F hF m.N0 hN1 hNk
  have heP : IsWeilPairingOfLevel m.N0 m.eP :=
    (Classical.epsilon_spec (p := fun e => IsWeilPairingOfLevel m.N0 e ∧ WeilPairingProperties₂ m.N0 e) ⟨e0, he0⟩).1
  have hex := exists_isCharDatum hMove hDP hF m D E hD hA hER
  rw [FrobeniusModel.ch, dif_pos hex]
  exact divisorValue_eq_pairingChar_of_isCharDatum hq hfin hF hWell hWR hMove hDiv hEx hD1 hDP m hG hN1 heP D E hD hE hA hER
    _ _ hex.choose_spec

end O
end PadicSections
