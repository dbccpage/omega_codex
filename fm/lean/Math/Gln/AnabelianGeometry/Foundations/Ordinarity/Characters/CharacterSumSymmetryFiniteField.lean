import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.CharacterSumSymmetry
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

theorem charSumNsmulCharEqPow_of_weilPairing (q : ℕ) (hP : WeilPairingExists₂.{0}) (hNG : FixedPointsCoprimePartOrder.{0}) (hDiv : Pic0DivisibleCharZeroOrAlgOverFinite) :
    CharSumNsmulCharEqPow.{0} q := by
  intro k F _ _ _ _ _ hq hfin hF g m hG M hM
  obtain ⟨hco, -⟩ := pairing_frobeniusModel_N0_coprime_and_mem_T0_iff hNG hq m hG
  have hN := one_le_pairing_level_of_coprime hq m hco
  have hN0 := pairing_N0_cast hq m hco
  have hp := (frobeniusModel_isWeilPairing hP hF m hN hN0).2
  have hSc : IsCharZeroOrAlgOverFinite k := isCharZeroOrAlgOverFinite_of_pow_eq_self q hq hfin
  have hWf : (m.W0 g).Finite := hG.subset fun x hx => hx.1
  unfold FrobeniusModel.cM
  have hterm : ∀ x ∈ m.W0 g, m.chP (q • M) x = m.chP M x ^ q := fun x hx =>
    chP_nsmul_left m hN hp M hM.1 x hx.1 (hDiv k F hSc hF m.N0 hN hN0 x) q
  rw [finsum_mem_congr rfl hterm]
  have : Fact q.Prime := ⟨hq⟩
  have : ExpChar k q := ExpChar.prime hq
  have h := (frobenius k q).toAddMonoidHom.map_finsum_mem (fun x => m.chP M x) hWf
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, frobenius_def] at h
  exact h.symm

theorem charSumNegEqUnitMul_of_thetaSymmetry (q : ℕ) (hP : WeilPairingExists₂.{0}) (hNG : FixedPointsCoprimePartOrder.{0}) (hDiv : Pic0DivisibleCharZeroOrAlgOverFinite)
    (hCS : CanonicalClassThetaSymmetry.{0} q) : CharSumNegEqUnitMul.{0} q := by
  intro k F _ _ _ _ _ hq hfin hF g hg m hG M hM
  obtain ⟨hco, -⟩ := pairing_frobeniusModel_N0_coprime_and_mem_T0_iff hNG hq m hG
  have hN := one_le_pairing_level_of_coprime hq m hco
  have hN0 := pairing_N0_cast hq m hco
  have hp := (frobeniusModel_isWeilPairing hP hF m hN hN0).2
  have hSc : IsCharZeroOrAlgOverFinite k := isCharZeroOrAlgOverFinite_of_pow_eq_self q hq hfin
  have hex : ∀ x : PicardZero k F, ∃ y, m.N0 • y = x := fun x => hDiv k F hSc hF m.N0 hN hN0 x
  obtain ⟨K₀, hK₀, hsym⟩ := hCS k F hq hfin hF g hg m
  have hnK := neg_mem_frobeniusFixedClasses m K₀ hK₀
  have hWf : (m.W0 g).Finite := hG.subset fun x hx => hx.1
  refine ⟨m.chP M (-K₀), ?_, ?_⟩
  · intro h0
    have := pairingChar_pow_level_eq_one m hp M hM.1 _ hnK (hex _)
    rw [h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  unfold FrobeniusModel.cM
  rw [mul_finsum_mem' _ _ hWf]
  refine finsum_mem_eq_of_bijOn (fun x => K₀ - x) ⟨?_, ?_, ?_⟩ ?_
  · intro x hx
    exact (hsym x hx.1).1 hx
  · intro x _ y _ hxy
    exact sub_right_injective hxy
  · intro y hy
    refine ⟨K₀ - y, (hsym y hy.1).1 hy, ?_⟩
    simp
  · intro x hx
    have hx' : x ∈ m.G := hx.1
    have hKx : K₀ - x ∈ m.G := by
      rw [sub_eq_add_neg]; exact add_mem_frobeniusFixedClasses m _ _ hK₀ (neg_mem_frobeniusFixedClasses m x hx')
    change m.chP (-M) x = m.chP M (-K₀) * m.chP M (K₀ - x)
    rw [← pairingChar_add_right hq m hN hp M hM _ _ hnK hKx (hex _) (hex _),
      chP_neg_left m hN hp M hM.1 x hx' (hex x)]
    have e := pairingChar_add_right hq m hN hp M hM x (-x) hx' (neg_mem_frobeniusFixedClasses m x hx') (hex _) (hex _)
    rw [add_neg_cancel] at e
    rw [show -K₀ + (K₀ - x) = -x by abel]
    have hz : (0 : PicardZero k F) ∈ m.G := by change m.piP 0 = 0; exact map_zero _
    have e0 : m.chP M 0 = 1 := by
      have h2 := pairingChar_add_right hq m hN hp M hM 0 0 hz hz (hex _) (hex _)
      rw [add_zero] at h2
      have hne : m.chP M 0 ≠ 0 := by
        intro h0
        have := pairingChar_pow_level_eq_one m hp M hM.1 0 hz (hex _)
        rw [h0, zero_pow (by omega)] at this
        exact zero_ne_one this
      have h3 : m.chP M 0 * 1 = m.chP M 0 * m.chP M 0 := by rw [mul_one]; exact h2
      exact (mul_left_cancel₀ hne h3).symm
    rw [e0] at e
    exact (eq_inv_of_mul_eq_one_right e.symm).symm

end

end O
end PadicSections
