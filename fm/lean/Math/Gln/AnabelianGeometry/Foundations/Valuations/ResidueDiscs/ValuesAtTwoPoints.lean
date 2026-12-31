import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.FirstDiscValue
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.SecondDiscValue
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.ValueQuotient
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.UnitOnDisc
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.DiscParameter
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.FreeActionLemmas

noncomputable section

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open ValuationComapComparison

theorem valuation_eq_one_of_isDivOf_of_forall_isUnif {E F : Type} [Field E] [Field F] [Algebra E F] {P : HPlace E F}
    (hunif : ∀ P : HPlace E F, ∃ t : F, IsUnif P t) {f : F} {D : HDiv E F} (hf : IsDivOf E F f D)
    (hD : D P = 0) : P.1.valuation f = 1 := by
  obtain ⟨t, ht⟩ := hunif P
  rw [hf P t ht, hD, zpow_zero]

theorem values_of (hD1 : DiscUnitReduction) (hD2 : DiscParameterReduction) :
    ResidueDiscValueValuation := by
  classical
  intro hC k K _ _ _ _ hK Q s hs l c hl hc hlk Om _ _ _ _ _ F _ _ _ act eta xP cP ev P0 P1 g E Tl tl
    hSet hE T v hTadd hv O V hOV t ht inst R W1 W2 hset hRD hW1 hW2 u1 u2 D1 D2 hout
  have : IsAlgClosed Om := IsAlgClosure.isAlgClosed K
  obtain ⟨hFF, hcPinj, -, -, hetaxP, hetacP, hconDiv, -, -, -⟩ :=
    hC k K hK Q s hs Om F act eta xP cP hSet
  obtain ⟨-, hunifK, hdivK, -, -, -, -⟩ := CBaseT_base k K hK
  obtain ⟨-, hunifF, -, -, -, hdegF, -⟩ := CBaseT_base Om F hFF
  have hp := ringChar_prime_of_frobeniusSemilinearFiniteOrbits hs
  have hQ : 2 ≤ Q := by
    obtain ⟨⟨d, hd, hQd⟩, -, -⟩ := hs
    rw [hQd]
    calc 2 ≤ ringChar k := hp.two_le
      _ = ringChar k ^ 1 := (pow_one _).symm
      _ ≤ ringChar k ^ d := Nat.pow_le_pow_right hp.pos hd
  obtain ⟨hu1, h1a, h1b, h1c, hu2, h2a, h2b, h2c⟩ := hout
  obtain ⟨zA, a1, a2, hzA0, ha10, ha20, hzAv, ha1v, ha2v, hzA⟩ :=
    GenericDiscValue.step1 hD1 hD2 hs hSet hset hRD hunifF hcPinj hconDiv hdivK hunifK hOV ht hQ P1 W1
      hW1 h1a h1b h1c
  obtain ⟨zB, a3, hzB0, ha30, hzBv, ha3v, hzB⟩ :=
    BasePointDiscValue.step2 hD1 hD2 hs hSet hset hRD hunifF hcPinj hconDiv hdivK hunifK hOV ht
      (by omega) P0 P1 hE.1 W2 hW2 h2a h2b h2c
  have hetaW1 := redAt_eta_of_comap_eq hSet hRD hOV hW1
  have hcP0W2 := constantPlace_redAt_self hSet hRD P0 hW2
  have hcP01 : cP P0 ≠ cP P1 := fun h => hE.1 (hcPinj h)
  have hgdiv := hE.2.2.2.2.2.2.1
  have hgη : eta.1.valuation g = 1 := valuation_eq_one_of_isDivOf_of_forall_isUnif hunifF hgdiv (by
    simp [Ne.symm hetaxP, Ne.symm (hetacP P1).1, hE.2.2.2.2.2.2.2.1])
  have hgP : (cP P0).1.valuation g = 1 := valuation_eq_one_of_isDivOf_of_forall_isUnif hunifF hgdiv (by
    simp [(hetacP P0).2, hcP01.symm, hE.2.2.2.2.2.2.2.2.1])
  have hG1η : eta.1.valuation (g * u1 ^ (l ^ c)) = 1 := valuation_eq_one_of_isDivOf_of_forall_isUnif hunifF h1b (by
    simp [Ne.symm hetaxP, Ne.symm (hetacP P1).1, h1c eta hetaW1])
  have hG2P : (cP P0).1.valuation (g * u2 ^ (l ^ c)) = 1 := valuation_eq_one_of_isDivOf_of_forall_isUnif hunifF h2b (by
    simp [(hetacP P0).2, hcP01.symm, h2c (cP P0) hcP0W2])
  have hn0 : l ^ c ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hu1η : eta.1.valuation u1 = 1 := by
    rw [map_mul, hgη, one_mul, map_pow] at hG1η
    exact PadicSections.K.value_eq_one_of_pow_eq_one _ _ hn0 hG1η
  have hu2P : (cP P0).1.valuation u2 = 1 := by
    rw [map_mul, hgP, one_mul, map_pow] at hG2P
    exact PadicSections.K.value_eq_one_of_pow_eq_one _ _ hn0 hG2P
  have vg1 := isValue_unitValueAtPlace eta (hdegF eta) hgη
  have vg2 := isValue_unitValueAtPlace (cP P0) (hdegF _) hgP
  have vu1 := isValue_unitValueAtPlace eta (hdegF eta) hu1η
  have vu2 := isValue_unitValueAtPlace (cP P0) (hdegF _) hu2P
  have n1 := unitValueAtPlace_ne_zero eta u1
  have n2 := unitValueAtPlace_ne_zero (cP P0) u2
  have ng1 := unitValueAtPlace_ne_zero eta g
  have ng2 := unitValueAtPlace_ne_zero (cP P0) g
  have e1 := valueAtPlace_unique (isval_mul vg1 (isVal_pow_of_ne_zero vu1 n1 (l ^ c)) (pow_ne_zero _ n1)) hzA
  have e2 := valueAtPlace_unique (isval_mul vg2 (isVal_pow_of_ne_zero vu2 n2 (l ^ c)) (pow_ne_zero _ n2)) hzB
  obtain ⟨-, hev⟩ := hE.2.1 g ⟨hgη, hgP⟩
  have hev' := value_on_sub_eq_div (hetacP P0).1 hev vg1 vg2
  refine ⟨UnitValueAtPlace eta u1, UnitValueAtPlace (cP P0) u2, n1, n2, vu1, vu2, ?_⟩
  have key : ev g * UnitValueAtPlace eta u1 ^ (l ^ c) / UnitValueAtPlace (cP P0) u2 ^ (l ^ c) =
      (zA * a1 / a2) / (zB * a3) := by
    rw [← e1, ← e2, hev']
    field_simp
  have hvt0 : O.valuation (algebraMap K Om t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 (fun h0 => Voc_unif_ne_zero V ht (by rw [h0, map_zero]))
  rw [key, map_div₀, map_div₀, map_mul, map_mul, hzAv, hzBv, ha1v, ha2v, ha3v, one_mul, one_mul,
    ← zpow_sub₀ hvt0, ← zpow_sub₀ hvt0]
  unfold iV
  congr 1

theorem residueDiscValueValuation_holds : ResidueDiscValueValuation :=
  values_of discUnitReduction_holds discParameterReduction_holds

end FrobeniusTraceConstantExtension
end G
end PadicSections
