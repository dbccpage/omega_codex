import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.LongExactSequence
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.KonigLemma
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.LiftableClassCount
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.DualInvariants
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.InvariantsGrowth
import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.SmithNormalFormCount
set_option autoImplicit false

open ArtinSoluble.P PadicHodge Module
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem h1CardUpperBound_of (hL : ArtinGalois.TateEulerIntegralRep.LevEq p) (hD : ArtinGalois.TateEulerIntegralRep.DualInv p) (hG : ArtinGalois.TateEulerIntegralRep.H0Grow p) (hA : FinLES p)
    (hK : Konig p) (hS : LiftSmall p) : ArtinGalois.TateEulerIntegralRep.H1CardUpperBound p := by
  intro hF H m R hI hfd
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨C0, hC0⟩ := hG H m R hI
  obtain ⟨C1, hC1⟩ := hG H m (ArtinGalois.TateEulerIntegralRep.tateDualMatrix p R) (hD H m R hI).1
  obtain ⟨CB, hCB⟩ := hS H m R hI hfd
  set e0 := finrank ℚ_[p] (ArtinGalois.TateEulerLimit.galoisInvariantsSpan H (ArtinGalois.TateEulerLimit.integralMatrixRep p R))
  set e1 := finrank ℚ_[p] (ArtinGalois.TateEulerLimit.galoisInvariantsSpan H (ArtinGalois.TateEulerLimit.integralMatrixRep p (ArtinGalois.TateEulerIntegralRep.tateDualMatrix p R)))
  set d := finrank ℚ_[p] (ArtinGalois.TateEulerLimit.H1F H (ArtinGalois.TateEulerLimit.integralMatrixRep p R))
  set χ := e0 + e1 + m * H.index
  have hpos : ∀ n, 0 < ArtinGalois.TateEulerIntegralRep.h1 p n H R := h1_pos hL hF hI
  have hsplit : ∀ k, p ^ (k * χ) = p ^ (k * e0) * p ^ (k * e1) * ((p ^ k) ^ m) ^ H.index := by
    intro k
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    simp only [χ]
    ring
  have up : ∀ k, ArtinGalois.TateEulerIntegralRep.h1 p k H R ≤ C0 * C1 * p ^ (k * χ) := by
    intro k
    rw [hL hF H m R hI k, hsplit k]
    have a := (hC0 k).1
    have b := (hC1 k).1
    calc ArtinGalois.TateEulerIntegralRep.h0 p k H R * ArtinGalois.TateEulerIntegralRep.h0 p k H (ArtinGalois.TateEulerIntegralRep.tateDualMatrix p R) * ((p ^ k) ^ m) ^ H.index
        ≤ (C0 * p ^ (k * e0)) * (C1 * p ^ (k * e1)) * ((p ^ k) ^ m) ^ H.index := by gcongr
      _ = _ := by ring
  have lo : ∀ k, p ^ (k * χ) ≤ C0 * C1 * ArtinGalois.TateEulerIntegralRep.h1 p k H R := by
    intro k
    rw [hL hF H m R hI k, hsplit k]
    have a := (hC0 k).2
    have b := (hC1 k).2
    calc p ^ (k * e0) * p ^ (k * e1) * ((p ^ k) ^ m) ^ H.index
        ≤ (C0 * ArtinGalois.TateEulerIntegralRep.h0 p k H R) * (C1 * ArtinGalois.TateEulerIntegralRep.h0 p k H (ArtinGalois.TateEulerIntegralRep.tateDualMatrix p R)) * ((p ^ k) ^ m) ^ H.index := by
          gcongr
      _ = _ := by ring
  have mid : ∀ k, p ^ (k * χ) ≤ (C0 * C1) ^ 2 * s1 k H R := by
    intro k
    obtain ⟨j, hj⟩ := hK H m R hI hpos k
    have hfin := finite_of_sub (fun h (hh : h ∈ liftSet k H R) => hh.1) (finite_z1 (hpos k))
    have e1' := hA H m R hI k j (hpos j)
    have e2 : im1 k j H R ≤ s1 k H R := numClasses_mono hj hfin
    have key : p ^ (j * χ) * p ^ (k * χ) ≤ p ^ (j * χ) * ((C0 * C1) ^ 2 * s1 k H R) := by
      calc p ^ (j * χ) * p ^ (k * χ) = p ^ ((k + j) * χ) := by rw [← pow_add]; ring_nf
        _ ≤ C0 * C1 * ArtinGalois.TateEulerIntegralRep.h1 p (k + j) H R := lo (k + j)
        _ ≤ C0 * C1 * (ArtinGalois.TateEulerIntegralRep.h1 p j H R * im1 k j H R) := Nat.mul_le_mul_left _ e1'
        _ ≤ C0 * C1 * ((C0 * C1 * p ^ (j * χ)) * s1 k H R) := by gcongr; exact up j
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)
  refine ⟨C0 * C1 * ((C0 * C1) ^ 2 * CB), fun k => ?_⟩
  calc ArtinGalois.TateEulerIntegralRep.h1 p k H R ≤ C0 * C1 * p ^ (k * χ) := up k
    _ ≤ C0 * C1 * ((C0 * C1) ^ 2 * s1 k H R) := by gcongr; exact mid k
    _ ≤ C0 * C1 * ((C0 * C1) ^ 2 * (CB * p ^ (k * d))) := by gcongr; exact hCB k
    _ = _ := by ring

end
end ArtinGaloisProofs.TorsionH1UpperBound

theorem ArtinGalois.TateEulerIntegralRep.h1CardUpperBoundAllPrimes_holds : ArtinGalois.TateEulerIntegralRep.H1CardUpperBoundAllPrimes := by
  intro q _
  exact ArtinGaloisProofs.TorsionH1UpperBound.h1CardUpperBound_of ArtinGaloisProofs.IntegralLimitGrowth.levEq_holds ArtinGaloisProofs.IntegralLimitGrowth.dualInv_holds
    (ArtinGaloisProofs.IntegralLimitGrowth.h0Grow_of ArtinGaloisProofs.IntegralLimitGrowth.linCount_holds) ArtinGaloisProofs.TorsionH1UpperBound.finLES_holds ArtinGaloisProofs.TorsionH1UpperBound.konig_holds
    ArtinGaloisProofs.TorsionH1UpperBound.liftSmall_holds
