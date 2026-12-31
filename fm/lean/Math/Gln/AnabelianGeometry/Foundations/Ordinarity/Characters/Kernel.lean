import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.PairingBimultiplicative
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.TorsionFinitenessStatement

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

theorem character_kernel_of_perfect_pairing (q : ℕ) (hP : WeilPairingExists₂.{u}) (hPerf : WeilPairingPerfect₂.{u}) (hTF : PicZeroPrimeToCharTorsionFinite.{u})
    (hDiv : PicZeroDivisible.{u}) (hAbs : SkewPairingKernelAbstract.{u}) (hNG : FixedPointsCoprimePartOrder.{u}) :
    PairingCharKernel.{u} q := by
  intro k F _ _ _ _ _ hq _ hF m hG c hc hch
  obtain ⟨hco, hT⟩ := pairing_frobeniusModel_N0_coprime_and_mem_T0_iff hNG hq m hG
  have hN := one_le_pairing_level_of_coprime hq m hco
  have hN0 := pairing_N0_cast hq m hco
  have hpair := frobeniusModel_isWeilPairing hP hF m hN hN0
  have hp := hpair.2
  obtain ⟨B, hBeq, hB⟩ := pairingChar_exists_nsmul_preimage m c (hDiv k F hF m.N0 hN c)
  have hbij : Function.Bijective m.piP := pairing_pic0_bij _ m.pi
  have hfix : m.piP (m.N0 • B) = m.N0 • B := by rw [hB]; exact hc
  obtain ⟨y, hy, hyB⟩ := hAbs (PicardZero k F) k m.piP m.N0 m.Q m.eP hbij hN hN0
    (hTF k F hF m.N0 hN hN0) hp.1 hp.2.1 hp.2.2.1
    (fun x y hx hy => galois_weilPairing_frobenius_eq_pow hq m hp x y hx hy)
    (hPerf k F hF m.N0 hN hN0 m.eP hpair.1) B hfix
    (fun M hM1 hM2 => by
      have h := hch M ⟨hM1, hM2⟩
      unfold FrobeniusModel.chP at h
      rw [← hBeq] at h
      exact h)
  exact (hT c).2 ⟨y, hy, (hyB.trans hB).symm⟩

end O
end PadicSections
