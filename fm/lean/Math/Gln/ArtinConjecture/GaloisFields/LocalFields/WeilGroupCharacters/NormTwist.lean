import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.DegreeInExtension
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.NormTwistWeilDeligne
open LocalCorrespondence LocalCorrespondence.LF

theorem nrm_im {x y : LF} (j : Ext x y) (n : ℕ) (hn : 1 ≤ n) (hq : y.q = x.q ^ n) (w' : y.W) (w : x.W)
    (h : j.Im w' w) (s : ℂ) : nrm s w = nrm s w' := by
  unfold nrm
  rw [deg_im j n hn hq w' w h, hq, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, mul_assoc, Complex.natCast_cpow_natCast_mul]

end ArtinGaloisProofs.NormTwistWeilDeligne

open LocalCorrespondence LocalCorrespondence.LF in
theorem ArtinGalois.EllipticWhittakerLocal.twistNormClaim_holds : ArtinGalois.EllipticWhittakerLocal.TwistNormClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.TwistNormClaim ArtinGalois.EllipticWhittakerLocal.TwNrmSt
  intro _
  refine ⟨fun x n V s => ⟨ArtinGaloisProofs.NormTwistWeilDeligne.twistWeilDeligne₄ V s, rfl, fun w => rfl⟩, ?_⟩
  rintro x y j n m l V V' U U' s ⟨-, hn, hq⟩ hVN hV hUN hU ⟨hd, J, hspan, hJ⟩
  refine ⟨hd, J, ?_, fun i => ⟨by rw [hUN, hVN]; exact (hJ i).1, fun w' w h => ?_⟩⟩
  · rw [← hspan]
    refine iSup_congr fun i => iSup_congr fun w => ?_
    rw [hU w, Matrix.smul_mul]
    have : (nrm s w • (U.ρ w * J i)).mulVecLin = nrm s w • (U.ρ w * J i).mulVecLin := by
      ext1; simp
    rw [this, LinearMap.range_smul _ _ (ArtinGaloisProofs.NormTwistWeilDeligne.nrm_ne s w)]
  · rw [hU w, hV w', Matrix.smul_mul, (hJ i).2 w' w h, Matrix.mul_smul, ArtinGaloisProofs.NormTwistWeilDeligne.nrm_im j n hn hq w' w h s]
