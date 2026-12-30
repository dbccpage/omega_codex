import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.MinorIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.DualNumbers

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.D

open Matrix Finset TrivSqZeroExt

noncomputable section

theorem fst_minor {K : Type*} [CommRing K] {R : ℕ} (m : ℕ) (B0 B1 : Matrix (Fin R) (Fin R) K)
    (I J : Finset (Fin R)) : (sortedMinor m (dualNumberMatrix B0 B1) I J).fst = sortedMinor m B0 I J := by
  unfold sortedMinor
  split_ifs with h
  · have h2 := RingHom.map_det (TrivSqZeroExt.fstHom K K K).toRingHom
      (Matrix.of fun a b : Fin m => dualNumberMatrix B0 B1 (I.orderEmbOfFin h.1 a) (J.orderEmbOfFin h.2 b))
    refine h2.trans ?_
    congr 1
    ext a b
    simp [dualNumberMatrix, RingHom.mapMatrix_apply]
  · rfl

theorem dualNumberMatrix_mulVec {K : Type*} [CommRing K] {R : ℕ} (B0 B1 : Matrix (Fin R) (Fin R) K)
    (r0 r1 : Fin R → K) (h0 : B0 *ᵥ r0 = 0) (h1 : B0 *ᵥ r1 + B1 *ᵥ r0 = 0) :
    dualNumberMatrix B0 B1 *ᵥ (fun j => (inl (r0 j) + DualNumber.eps * inl (r1 j) : DualNumber K)) = 0 := by
  funext a
  have e0 := congrFun h0 a
  have e1 := congrFun h1 a
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.zero_apply] at e0 e1 ⊢
  rw [← Finset.sum_add_distrib] at e1
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_zero, ← e0]
    apply Finset.sum_congr rfl
    intro j _
    simp [dualNumberMatrix]
  · rw [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_zero, ← e1]
    apply Finset.sum_congr rfl
    intro j _
    simp [dualNumberMatrix]

theorem insertionSign_inl {K : Type*} [CommRing K] {R : ℕ} (J' : Finset (Fin R)) (j : Fin R) :
    (insertionSign J' j : DualNumber K) = inl (insertionSign J' j) := by
  unfold insertionSign
  rw [← TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_neg, TrivSqZeroExt.inl_one]

theorem firstOrder_minor_kernel_identity : firstOrderMinorKernelIdentity := by
  intro K _ R m B0 B1 r0 r1 h0 h1 hmin I J' hI hJ
  have hD := minor_kernel_alternating_sum_eq_zero (DualNumber K) R m (dualNumberMatrix B0 B1) _
    (dualNumberMatrix_mulVec B0 B1 r0 r1 h0 h1) I J' hI hJ
  have hs := congrArg TrivSqZeroExt.snd hD
  rw [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_zero] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro j _
  rw [insertionSign_inl, DualNumber.snd_mul, DualNumber.snd_mul, fst_minor, hmin]
  simp [minorEpsCoeff]

theorem firstOrderMinorKernelIdentitySum_holds : firstOrderMinorKernelIdentitySum := by
  intro K _ R m B0 B1 r0 r1 h0 h1 hmin I J' hI hJ
  have := firstOrder_minor_kernel_identity K R m B0 B1 r0 r1 h0 h1 hmin I J' hI hJ
  simp only [minorEpsCoeff_eq K R (m + 1) B0 B1 I] at this
  exact this

theorem firstOrder_minor_identity_of_ker_rank : firstOrderMinorIdentityOfKerRank := by
  intro K _ R g B0 B1 r0 r1 hk h0 h1 I J' hI hJ
  have hmin := minor_eq_zero_of_ker_rank K R g B0 hk
  exact ⟨firstOrder_minor_kernel_identity K R g B0 B1 r0 r1 h0 h1 hmin I J' hI hJ,
    firstOrderMinorKernelIdentitySum_holds K R g B0 B1 r0 r1 h0 h1 hmin I J' hI hJ⟩

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.D
