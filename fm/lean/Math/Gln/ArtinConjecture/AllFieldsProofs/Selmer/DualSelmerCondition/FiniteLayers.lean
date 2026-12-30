import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualSelmerFiniteLayers
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.EventuallyVersal

theorem good_dualSelmerCondition {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {S₀ S : F.Lev} {y : Arc p n}
    (hg : Good S₀ S y) : ∃ m : ℕ, ∀ (R : Type) [CommRing R] [IsLocalRing R] [Finite R]
      (ι : PowerSeries (ZMod p) →+* R), IsLocalHom ι → ∀ b : Base F n R, (∀ g, b.ρ g = (y ↑g).map ι) →
      DualSelmerCondition S b S₀ (ι PowerSeries.X ^ m) := by
  obtain ⟨m, hm⟩ := hg
  refine ⟨m, fun R _ _ _ ι hι b hb => ?_⟩
  intro z h1 h2 h3 h4 h5
  simp only [hb, Subgroup.coe_inv] at h1 h5 ⊢
  exact hm R ι hι z h1 h2 h3 h4 h5

end ArtinAllFieldsProofs.DualSelmerFiniteLayers
