import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem eventually_good {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (hN : ¬ p ∣ n + 1) (S₀ : A.Level) (hj : 0 < j)
    (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) : ∀ᶠ S in far A, S₀.1 ≤ S ∧ Good S₀.1 S y := by
  obtain ⟨S₁, h01, hst⟩ := ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain.exists_S₁ S₀ hy
  show ∀ᶠ S in Filter.map Subtype.val Filter.atTop, S₀.1 ≤ S ∧ Good S₀.1 S y
  rw [Filter.eventually_map, Filter.eventually_atTop]
  exact ⟨S₁, fun S hS => ⟨show S₀.1 ≤ S.1 from h01.trans hS, ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain.good_of hN S₀ S₁ S hy h01 hst hS⟩⟩

end ArtinAllFieldsProofs.EventuallyVersal
