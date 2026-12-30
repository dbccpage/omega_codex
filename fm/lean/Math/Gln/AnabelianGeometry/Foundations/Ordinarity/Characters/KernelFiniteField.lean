import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.Kernel
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.AlgebraicOverPrimeField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

theorem pairingCharKernel_of_skewPairingKernel (q : ℕ) (hP : WeilPairingExists₂.{0}) (hPerf : PairingPerfectCharZeroOrAlgOverFinite) (hFin : PicTorsionFiniteCharZeroOrAlgOverFinite)
    (hDiv : Pic0DivisibleCharZeroOrAlgOverFinite) (hAbs : SkewPairingKernelAbstract.{0}) (hNG : FixedPointsCoprimePartOrder.{0}) :
    PairingCharKernel.{0} q := by
  intro k F _ _ _ _ _ hq hk hF m hG c hc hch
  have hSc : IsCharZeroOrAlgOverFinite k := isCharZeroOrAlgOverFinite_of_pow_eq_self q hq hk
  obtain ⟨hco, hT⟩ := pairing_frobeniusModel_N0_coprime_and_mem_T0_iff hNG hq m hG
  have hN := one_le_pairing_level_of_coprime hq m hco
  have hN0 := pairing_N0_cast hq m hco
  have hpair := frobeniusModel_isWeilPairing hP hF m hN hN0
  have hp := hpair.2
  obtain ⟨B, hBeq, hB⟩ := pairingChar_exists_nsmul_preimage m c (hDiv k F hSc hF m.N0 hN hN0 c)
  have hbij : Function.Bijective m.piP := pairing_pic0_bij _ m.pi
  have hfix : m.piP (m.N0 • B) = m.N0 • B := by rw [hB]; exact hc
  have hTF : {x : PicardZero k F | m.N0 • x = 0}.Finite := by
    have := hFin k F hSc hF m.N0 hN hN0
    exact Set.toFinite ((Pic0Tors k F m.N0 : AddSubgroup (PicardZero k F)) : Set (PicardZero k F))
  obtain ⟨y, hy, hyB⟩ := hAbs (PicardZero k F) k m.piP m.N0 m.Q m.eP hbij hN hN0
    hTF hp.1 hp.2.1 hp.2.2.1
    (fun x y hx hy => galois_weilPairing_frobenius_eq_pow hq m hp x y hx hy)
    (hPerf k F hSc hF m.N0 hN hN0 m.eP hpair.1) B hfix
    (fun M hM1 hM2 => by
      have h := hch M ⟨hM1, hM2⟩
      unfold FrobeniusModel.chP at h
      rw [← hBeq] at h
      exact h)
  exact (hT c).2 ⟨y, hy, (hyB.trans hB).symm⟩

end O
end PadicSections
