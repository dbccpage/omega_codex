import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftStatements
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

theorem liftSectionOfParts_holds : ArtinAllFieldsProofs.P3_11.LiftSectionOfParts := by
  unfold ArtinAllFieldsProofs.P3_11.LiftSectionOfParts
  intro hwd hes G _ _ _ _ p _ O V M _ _ _ _ _ _ N J Jm J0 t σ hJm hJ0 lam v ell hH _ Ω hΩ φ hφ hsupp
  filter_upwards [hwd p N J Jm J0 t σ hJm hJ0 lam v ell hH Ω hΩ φ hφ hsupp,
    hes hwd p N J Jm J0 t σ hJm hJ0 lam v ell hH Ω hΩ φ hφ hsupp] with l h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end ArtinAllFieldsProofs.P3_11
