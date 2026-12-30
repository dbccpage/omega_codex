import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.HarmonicEigenvector
import Gln.ArtinConjecture.GaloisFields.Families.Matching.NonEisenstein
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField Filter
noncomputable section


open ArtinGaloisProofs.NonEisensteinSystem in
theorem ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.nonEisML_holds : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.NonEisML := by
  unfold ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.NonEisML
  intro _ Q _ Uw S A M
  refine core M.n.succ_pos M.Pi M.S0 _ ?_
  intro v hv
  have hk := ArtinGaloisProofs.WeightConventionPairing.loc_sat M.n.succ_pos M.a (ThetaMeasures.Z.satakeHeckeCharacter Q M.S0 (M.n + 1) A)
    (fun v j => if h : v ∉ M.S0 ∧ 1 ≤ j ∧ j ≤ M.n + 1 then MvPolynomial.X (⟨v, h.1⟩, ⟨j - 1, by omega⟩) else 0)
    M.hLev (fun v hv j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
      have := M.sph (⟨v, hv⟩, ⟨j - 1, by omega⟩)
      simp only [Nat.sub_add_cancel j1] at this
      simp only [dif_pos (show v ∉ M.S0 ∧ 1 ≤ j ∧ j ≤ M.n + 1 from ⟨hv, j1, j2⟩)]
      exact this) M.hPi M.eig v hv
  refine ⟨hk.1, fun k hk' => ?_⟩
  obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk'
  have e := hk.2 k hk'
  rw [dif_pos (show v ∉ M.S0 ∧ 1 ≤ k ∧ k ≤ M.n + 1 from ⟨hv, k1, k2⟩)] at e
  rw [AutomorphicCohomology.heckeEigensystemOfHom, dif_pos (show v ∉ M.S0 ∧ 1 ≤ k ∧ k ≤ M.n + 1 from ⟨hv, k1, k2⟩)]
  exact e
