import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Weights.SurfaceForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.HodgeTateWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂ AbsoluteGrothendieck.ClosedProPSurfaceNodal.NodalWeights
noncomputable section

theorem hodgeTateWeights_zero_one_of_subgroups (p : ℕ) [Fact p.Prime] : HT_Cut p := by
  intro hp H0 F _ _ _ _ _ _ ρ g α β m A f hH _ hA hS hC _ hk hW hl
  obtain ⟨π, hR⟩ := exists_dual_coordinates_of_surfSys hS
  have hinv : ∀ φ ∈ ht_K p {d : F | ∃ a, d ∈ A a}, ∀ (σ : H0) (z : F),
      φ (iso0_t (ρ σ z)) = φ (iso0_t z) := fun φ hφ σ z =>
    ht_inv hR {d : F | ∃ a, d ∈ A a} z _ (fun l h1 h2 => hl l h1 (fun a d hd => h2 d ⟨a, hd⟩) σ z) hφ.1 hφ.2
  have hGV : ht_K p {d : F | ∃ a, d ∈ A a} ≤ ContinuousPadicComplexHoms p ⊤ := fun φ hφ => hφ.1
  obtain ⟨r, b, hbV, hb, hsp⟩ := ht_dec hp hH hA hR hinv _ le_rfl hGV
    (exists_weight_vectors_mod_killing_homs hR hk hW _ le_rfl fun σ φ hφ => ht_tw_hom hA hφ σ)
  have hd := ht_dual (surfaceSystemForm p α β) (ht_tw ρ) _ _ hp hH (fun σ a b => funext fun u => padicInertia_smul_add _ _ _)
    (fun σ c a => funext fun u => padicInertia_smul_mul _ _ _) hGV (killing_homs_le_span_twist_invariants hR hinv) (fun σ => surfaceSystemForm_twist hS hC σ)
    (surfaceSystemForm_nondegenerate hS) b hbV hb hsp
  intro φ hφ
  refine (sup_le (hd.trans (Submodule.span_mono ?_)) (Submodule.span_mono ?_) : _ ≤ _) (hsp hφ)
  · rintro q ⟨h1, h2⟩
    exact ⟨0, Or.inl rfl, ht_eig h1 fun σ => by rw [h2, chiPow_zero, one_smul]⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨1, Or.inr rfl, ht_eig (hbV j) fun σ => hb σ j⟩

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
