import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.FlatConfigurations
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.NestingAssembly
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly
def PointR : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ∀ (i : W.Fam) {n r : ℕ} (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ), (∀ p : B.P, nm (bar p) = nm p) → (∃ F : Finset B.P, ∀ p ∉ F, a₀ p = 0 ∧ (∀ k, med k p = 0) ∧ ∀ k, lg k p = 0) →
  ∀ (s : Finset (Fin r)) (ms : Fin (s.card + 1) → ℕ) (θ : s → ℝ) (ξ : Fin (∑ j, ms j) → KindPoint B),
  let g := canon s ms; let α := alv W i s g θ
  integrand W i a₀ ((s.sort).map lg) (List.ofFn med ++ ((sᶜ).sort).map lg) (groupsOfFlatConfig ms (gv W i s θ) ξ) =
    (∏ a, ∏ b, if a < b ∧ g a ≠ g b then pfG W (α a + α b) (ξ a) (ξ b) else 1) * (∏ a, src W a₀ (α a) (ξ a)) *
    (∏ l, ∑ a, if l ∈ s then (if g a = some l then pr (lg l) (chG W (ξ a)) else 0) else pr (lg l) (sh (chG W (ξ a)) (α a))) *
    (∏ k, ∑ a, pr (med k) (sh (chG W (ξ a)) (α a))) * W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (α a)) * ∫ o, ∏ a, W.Γs i (α a) (kindPointMembers (ξ a)) o ∂W.μΩ i
def UnnestingOfPointRNest : Prop := PointR → Nest → ArtinGalois.GroupPermutationAssembly.UnnestingExpansion
end ArtinGalois.NestingAssembly
