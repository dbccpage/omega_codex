import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.AdjointIdentity
set_option autoImplicit false
open MeasureTheory
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.locAdjP_holds : ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.LocAdjP := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup.LocAdjP
  intro x ψ n V₀ P0 ψ0 hPc μ0 hH μ hμ hμr h W hh hhc hW
  obtain ⟨hcpt, -, -, -, hψc, hmul, hnorm, -⟩ := hPc
  obtain ⟨hprob, hnull, -, hinv⟩ := hH
  have : SecondCountableTopology (x.G n) := SymplecticTransfer.glSecondCountable
  have h1 : ψ0 1 = 1 := by
    have e := hmul 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e
    have hne : ψ0 1 ≠ 0 := by
      intro h0
      have := hnorm 1 (one_mem _)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    exact mul_left_cancel₀ hne (e.symm.trans (mul_one _).symm)
  have hψi : ∀ p ∈ (P0 : Set (x.G n)), (ψ0 p⁻¹)⁻¹ = ψ0 p := by
    intro p hp
    have e := hmul p hp p⁻¹ (inv_mem hp)
    rw [mul_inv_cancel, h1] at e
    rw [eq_inv_of_mul_eq_one_right e.symm, inv_inv]
  exact ArtinGaloisProofs.LocalAdjointness.adj_core (P0 : Set (x.G n)) hcpt ψ0 hψc hψi hnorm μ0 hnull hinv μ h W hh.continuous hhc
    hW.continuous
