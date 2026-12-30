import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.Main
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisorValue_eq_pairingChar_of_isCharDatum_finiteField {q : ℕ} [IsAlgClosed k] [CharP k q] (hq : q.Prime)
    (hfin : ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) (hF : IsFunField k F)
    (hWell : PairingCharBimultiplicative.{0} q) (hWR : WeilReciprocity₂.{0}) (hMove : DivisorMovingLemma₂.{0})
    (hDiv : Pic0DivisibleCharZeroOrAlgOverFinite) (hEx : ExistsPrincipalDivisor.{0} q) (hD1 : PlacesHaveDegreeOne.{0}) (hDP : PrincipalDivisorDegreeZero₄.{0})
    (m : FrobeniusModel q k F) (hG : m.G.Finite) (hN1 : 1 ≤ m.N0) (hNk : (m.N0 : k) ≠ 0) (heP : IsWeilPairingOfLevel m.N0 m.eP)
    (D E : HDiv k F) (hD : D.deg = 0) (hE : E.deg = 0) (hA : Pic0ClassOfDegZero D hD ∈ m.A)
    (hER : m.IsRat E) (D' : HDiv k F) (h : F) (hx : m.IsCharDatum D E D' h) :
    DivisorValue h E = m.chP (Pic0ClassOfDegZero D hD) (Pic0ClassOfDegZero E hE) := by
  classical
  obtain ⟨hD'D, hh0, hh, hoff⟩ := hx
  have hU := exists_uniformizer_of_isAlgClosed (k := k) (F := F) hD1 hDP hF
  have hD' : D'.deg = 0 := deg_eq_zero_of_sub_mem_prin hDP hF hD'D hD
  have hcl : Pic0ClassOfDegZero D' hD' = Pic0ClassOfDegZero D hD := pic0_mk_eq_iff_sub_mem_prin.2 hD'D
  have hNf : m.N0 • D' ∈ Prin k F := by
    have h1 : m.N0 • Pic0ClassOfDegZero D' hD' = 0 := by rw [hcl]; exact hA.1
    rw [Pic0ClassOfDegZero, ← QuotientAddGroup.mk_nsmul] at h1
    exact picZero_mk_eq_zero_iff_principal.1 h1
  obtain ⟨f, hf0, hf⟩ := hNf
  obtain ⟨y, hy⟩ := hDiv k F (isCharZeroOrAlgOverFinite_of_pow_eq_self q hq hfin) hF m.N0 hN1 hNk (Pic0ClassOfDegZero E hE)
  obtain ⟨⟨B0, hB0⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨g, G, hg0, hGd, hGoff⟩ := hMove k F hF B0 (D'.support ∪ (HDiv.push m.pi D').support)
  have hGP : G ∈ Prin k F := ⟨g, hg0, hGd⟩
  have hBB : B0 + G - B0 ∈ Prin k F := by simpa using hGP
  have hBd : (B0 + G).deg = 0 := deg_eq_zero_of_sub_mem_prin hDP hF hBB hB0
  have hBcl : Pic0ClassOfDegZero (B0 + G) hBd = QuotientAddGroup.mk ⟨B0, hB0⟩ := pic0_mk_eq_iff_sub_mem_prin.2 hBB
  have hB : ∀ V, (B0 + G) V ≠ 0 → D' V = 0 ∧ HDiv.push m.pi D' V = 0 := fun V hV => by
    constructor
    · by_contra h0; exact hV (hGoff V (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h0)))
    · by_contra h0; exact hV (hGoff V (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h0)))
  have hb : m.N0 • Pic0ClassOfDegZero (B0 + G) hBd = Pic0ClassOfDegZero E hE := by rw [hBcl]; exact hy
  have hNB : m.N0 • (B0 + G) - E ∈ Prin k F := by
    have h1 := hb
    rw [Pic0ClassOfDegZero, ← QuotientAddGroup.mk_nsmul] at h1
    exact pic0_mk_eq_iff_sub_mem_prin.1 h1
  obtain ⟨k₀, hk0, hk⟩ := hNB
  have hpD : HDiv.push m.pi D' ∈ DegreeZeroDivisors k F := deg_push_eq_zero_of_deg_eq_zero m.pi hD'
  have hpBB : HDiv.push m.pi (B0 + G) - (B0 + G) ∈ DegreeZeroDivisors k F :=
    (DegreeZeroDivisors k F).sub_mem (deg_push_eq_zero_of_deg_eq_zero m.pi hBd) hBd
  have key := characterValue_eq_pairing_key hq hF hWR hEx hD1 hDP hU m m.N0 m.eP heP D' E (B0 + G) hpD hpBB
    hBd hER h f k₀ hh0 hf0 hk0 hh hf hk hoff hB
  have hcG : Pic0ClassOfDegZero E hE ∈ m.G := by
    show m.piP (Pic0ClassOfDegZero E hE) = Pic0ClassOfDegZero E hE
    have e1 : m.piP (Pic0ClassOfDegZero E hE) = Pic0ClassOfDegZero (HDiv.push m.pi E) (deg_push_eq_zero_of_deg_eq_zero m.pi hE) := rfl
    rw [e1]
    apply pic0_mk_eq_iff_sub_mem_prin.2
    show HDiv.push m.pi E - E ∈ Prin k F
    rw [show HDiv.push m.pi E = E from hER, sub_self]
    exact (Prin k F).zero_mem
  have hW := (hWell k F hq hfin hF m hG (Pic0ClassOfDegZero D hD) (Pic0ClassOfDegZero D hD) (Pic0ClassOfDegZero E hE) (Pic0ClassOfDegZero E hE)
    (Pic0ClassOfDegZero (B0 + G) hBd) hA hA hcG hcG hb).1
  rw [hW, key, ← hcl]
  congr 1

theorem pairingCharEqEval_of_fixedPointsCoprimePartOrder (q : ℕ) (hWell : PairingCharBimultiplicative.{0} q) (hWR : WeilReciprocity₂.{0})
    (hMove : DivisorMovingLemma₂.{0}) (hPairStatement : WeilPairingExists₂.{0}) (hDiv : Pic0DivisibleCharZeroOrAlgOverFinite)
    (hEx : ExistsPrincipalDivisor.{0} q) (hD1 : PlacesHaveDegreeOne.{0}) (hDP : PrincipalDivisorDegreeZero₄.{0})
    (hNG : FixedPointsCoprimePartOrder.{0}) : PairingCharEqEval.{0} q := by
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
  exact divisorValue_eq_pairingChar_of_isCharDatum_finiteField hq hfin hF hWell hWR hMove hDiv hEx hD1 hDP m hG hN1 hNk heP D E hD hE hA hER
    _ _ hex.choose_spec

end O
end PadicSections
