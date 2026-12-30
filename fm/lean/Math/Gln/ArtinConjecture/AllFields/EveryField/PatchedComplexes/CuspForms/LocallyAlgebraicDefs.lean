import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeRankDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {p N : ℕ} [Fact p.Prime] {K : CharactersWithLocalConditions.Fld} [NumberField K] {O W : Type} [CommRing O] [AddCommGroup W] [Module ℂ W]

structure IsAlgRep (ι : ℚ_[p] →+* ℂ) (m : Pl K → Fin N → ℤ) (σ : Representation ℂ (GA K N) W) (y : W) : Prop where
  fin : FiniteDimensional ℂ W
  eig : ∀ S : Finset (Pl K), wild p K ⊆ S → ∀ (b : GA K N) (t : ∀ v : Pl K, Fin N → (AdelicSymplecticBasics.Fv K v)ˣ), (∀ v ∈ wild p K, Top.PrincipalSeries₂.Tri (ArithmeticGroupCohomology.localComponentGL v b) (t v)) →
    σ b y = (∏ v ∈ S, ∏ i, ((‖(t v i).1‖ : ℂ) / ι (eps p .univ ℤ_[p] (Top.idele v (t v i))).1) ^ m v i) • y
  dense : ∀ (ℓ : Module.Dual ℂ W) g, (∀ᶠ x in 𝓝 g, ℓ (σ x y) = 0) → ℓ = 0
  top : ∃ ℓ : Module.Dual ℂ W, ∀ l, HidaTheory.Low l → ℓ (σ l y) = 1
  rat : Submodule.span ℂ {ℓ : Module.Dual ℂ W | ∃ f : GA K N → ℚ_[p], Continuous f ∧ ∀ g, ℓ (σ g y) = ι (f g)} = ⊤

def IsModel (X : Side p K) (S : Finset (Pl K)) (ξ : Top.Chars K N ℂ) (ρ : Representation ℂ (ArithmeticGroupCohomology.GLq K N) W) (e : O →+* ℂ) (𝒮 : Submodule O (GA K N → O)) : Prop :=
  ∃ Φ : TensorProduct ℂ (Module.Dual ℂ W) ((series S ξ).ind ℂ) →ₗ[ℂ] GA K N → ℂ, Function.Injective Φ ∧ Φ.range = .span ℂ ((e ∘ ·) '' 𝒮) ∧
    (∀ γ x a, Φ (co S ξ ρ (.id _) γ x) a = Φ x ((X.emb γ)⁻¹ * a)) ∧ ∀ V, S ⊆ V → ∀ a x, Φ (onCo S V ξ ρ (.id _) (.X a) x) = heckeT a.1.1 (a.2 + 1) (Φ x)

end ArtinAllFields.EF.Sh.PatchedCuspForms
