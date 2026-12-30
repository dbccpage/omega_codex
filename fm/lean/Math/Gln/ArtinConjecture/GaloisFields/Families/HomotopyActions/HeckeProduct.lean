import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.HeckeProductOpenIdeal
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam Matrix
open ArtinGaloisProofs.CochainHomotopyLifting
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeConvolutionHomotopy

theorem lift_all (hI : LiftIn) : H0_hmul := by
  intro B D c W0 C hOK hC hh hh'
  obtain ⟨Rs, hR⟩ := exists_valid (hI.1.1 B) hh
  obtain ⟨Rs', hR'⟩ := exists_valid (hI.1.1 B) hh'
  refine ⟨conv hh hh' Rs Rs' hR hR', fun n => ?_⟩
  obtain ⟨m, hm⟩ := C.bnd
  have := finite_sigma (b := C.rk n) (m := m) (hm n) (fun i => C.rk n (i + 1))
  have hc := hI.2.2.1
  let u : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n) := fun i =>
    C.opH n hh i * C.opH n hh' i - C.opH n (conv hh hh' Rs Rs' hR hR') i
  obtain ⟨k, hk⟩ := limit hc hI.2.2.2 (κ := (i : ℕ) × Fin (C.rk n i) × Fin (C.rk n (i + 1)))
    (fun 𝔞 x => ((u 0).map (Ideal.Quotient.mk 𝔞.1) =
        (Matrix.of fun p q => x ⟨0, p, q⟩) * (C.d n 0).map (Ideal.Quotient.mk 𝔞.1)) ∧
      ∀ i, (u (i + 1)).map (Ideal.Quotient.mk 𝔞.1) =
        (C.d n i).map (Ideal.Quotient.mk 𝔞.1) * (Matrix.of fun p q => x ⟨i, p, q⟩) +
          (Matrix.of fun p q => x ⟨i + 1, p, q⟩) * (C.d n (i + 1)).map (Ideal.Quotient.mk 𝔞.1))
    (by
      rintro 𝔞 𝔟 h x ⟨h1, h2⟩
      let f := Ideal.Quotient.factor h
      refine ⟨?_, fun i => ?_⟩
      · have := congrArg (fun M => Matrix.map M f) h1
        simp only [Matrix.map_mul, map_factor, f] at this
        exact this
      · have := congrArg (fun M => Matrix.map M f) (h2 i)
        simp only [Matrix.map_add f (map_add f), Matrix.map_mul, map_factor, f] at this
        exact this)
    (by
      intro 𝔞
      obtain ⟨k, k0, ks⟩ := hmul_mod hI C hOK.2 hC n 𝔞.1 𝔞.2 hh hh' hR hR'
      refine ⟨fun s => k s.1 s.2.1 s.2.2, ?_, fun i => ?_⟩
      · rw [Matrix.map_sub _ (map_sub _)]; exact k0
      · rw [Matrix.map_sub _ (map_sub _)]; exact ks i)
  refine ⟨fun i => Matrix.of fun p q => k ⟨i, p, q⟩, sep_mat hc _ _ fun 𝔞 => ?_, fun i => sep_mat hc _ _ fun 𝔞 => ?_⟩
  · rw [Matrix.map_mul]; exact (hk 𝔞).1
  · rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]; exact (hk 𝔞).2 i

end ArtinGaloisProofs.HeckeConvolutionHomotopy

namespace ArtinGalois.Fam

theorem h0_hmul_N_holds : ArtinGalois.Fam.H0_hmul_N := by
  unfold ArtinGalois.Fam.H0_hmul_N
  exact ArtinGaloisProofs.HeckeConvolutionHomotopy.lift_all

end ArtinGalois.Fam
