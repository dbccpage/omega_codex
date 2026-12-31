import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.BasicCocycle
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Separation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem root_sep (s : Seeds D) (a n M : ℕ) :
    ∀ v : TamePrime D.K, v.1 ∈ s.S.primes → ∀ x y, x ≠ y → rootChi O s a n M x (frob v.1) ≠ rootChi O s a n M y (frob v.1) := fun v m x y ne e =>
  have k (i) : kindOf s i (frob v.1) ≠ 0 := by unfold kindOf; split_ifs; exacts [(s.deep _ m v.2).2.1, (s.deep _ m v.2).1]
  chr_ne (O := O) (D := D) a n M ne (k _) (k _) (MvPowerSeries.C_injective e)

end ArtinAllFieldsProofs.GrowthAtP
