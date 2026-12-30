import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Jacobian
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.DualClassVanishing
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.HomomorphismVanishing
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Versal.SmoothVersal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

theorem eventually_smooth {p n j : ℕ} [Fact p.Prime] {D : Setting p} {y : Arc p n} {A : D.Cls} (hN : ¬ p ∣ n + 1)
    (S₀ : A.Level) (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) : ∀ᶠ S in far A, ArtinAllFields.EF.EveryFieldAutomorphy.VersalSolution.Smooth y S := by
  filter_upwards [eventually_good hN S₀ hj hy, eventually_L1 S₀,
    (Filter.eventually_map.2 (Filter.Eventually.of_forall fun S' : A.Level => S'.2) : ∀ᶠ S in far A, D.IsLevel A.set S)]
    with S hS hl hSA
  obtain ⟨hS, hg⟩ := hS
  intro E L c hc hd _ g hg' hm
  exact jacobian S₀ hN hj hy hS hSA hg hl L c hc hd g hg' hm

theorem eventually_versal' {p n j : ℕ} [Fact p.Prime] {D : Setting p} {y : Arc p n} {A : D.Cls} (hN : ¬ p ∣ n + 1)
    (S₀ : A.Level) (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) : ∀ᶠ S in far A, Versal S y := by
  filter_upwards [eventually_smooth hN S₀ hj hy, eventually_good hN S₀ hj hy] with S sm hS
  obtain ⟨P₀, b₀⟩ := ArtinAllFields.EF.EveryFieldAutomorphy.VersalSolution.exists_base (S := S) S₀ hS.1 hj hy
  exact sm.versal b₀

end ArtinAllFieldsProofs.EventuallyVersal
