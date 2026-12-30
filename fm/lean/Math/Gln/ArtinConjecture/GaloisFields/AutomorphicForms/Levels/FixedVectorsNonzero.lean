import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.CongruenceFixedDimension
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology
noncomputable section

theorem ArtinGalois.HidaTowerFiniteness.dimPos_holds : ArtinGalois.HidaTowerFiniteness.DimPos := by
  unfold ArtinGalois.HidaTowerFiniteness.DimPos
  intro B D n χ φ hφ hs
  obtain ⟨hc, -, -, -, ⟨ψ, hψ, h0, hf⟩, -, -⟩ := hφ
  have hn : 0 < D.N := lt_of_le_of_lt (Nat.zero_le _) (ArtinGalois.Fam.lastIndex₂ D).2
  have hex : ∀ w : RamanujanSelberg.Pl D.K, ∃ σ, ArtinGalois.Aut.Loc w φ σ := fun w =>
    ArtinGaloisProofs.LocalComponentExistence₂.loc_ex ⟨D.N, hn, φ, hc⟩ hs w
  choose σ hσ using hex
  refine ⟨_, ?_, σ, hσ, rfl⟩
  refine finprod_induction (p := fun d : ℕ => 0 < d) Nat.one_pos (fun _ _ => Nat.mul_pos) fun w => ?_
  refine finprod_induction (p := fun d : ℕ => 0 < d) Nat.one_pos (fun _ _ => Nat.mul_pos) fun hw => ?_
  exact ArtinGaloisProofs.LocalFixedSpaceDimension.pos_dim hn hc hs hψ h0 w (σ w) (hσ w) (hf w hw)
