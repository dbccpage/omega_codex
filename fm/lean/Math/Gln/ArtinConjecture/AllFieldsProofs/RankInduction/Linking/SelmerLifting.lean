import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerDualityCount.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinSoluble ArtinSoluble.Tate

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
  {A κ ι ι₁ ι₂ : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι] [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

theorem lift_of_dual (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)
    {ρ : MatRep K.toSubgroup ι κ} {ρ₁ : MatRep K.toSubgroup ι₁ κ} {ρ₂ : MatRep K.toSubgroup ι₂ κ}
    (hρ : ρ.IsRep A S) (hρ₁ : ρ₁.IsRep A S) (hρ₂ : ρ₂.IsRep A S)
    (j : (ι₁ → κ) →ₗ[κ] (ι → κ)) (q : (ι → κ) →ₗ[κ] (ι₂ → κ)) (hj : Function.Injective j) (hq : Function.Surjective q)
    (hex : LinearMap.range j = LinearMap.ker q)
    (hje : ∀ g x, j (ρ₁.lin g x) = ρ.lin g (j x)) (hqe : ∀ g x, q (ρ.lin g x) = ρ₂.lin g (q x))
    (jt : (ι → κ) →ₗ[κ] (ι₁ → κ)) (hjt : ∀ x y, j x ⬝ᵥ y = x ⬝ᵥ jt y)
    (L : Submodule κ (∀ i, ρ.localOneCocycles A (v i))) (L₂ : Submodule κ (∀ i, ρ₂.localOneCocycles A (v i)))
    (hL : ∀ x : ∀ i, ρ.localOneCocycles A (v i), (∀ i, (x i).1 ∈ ρ.localOneCoboundaries (v i)) → x ∈ L)
    (hqL : ∀ x₂ : ∀ i, ρ₂.localOneCocycles A (v i), x₂ ∈ L₂ ↔ ∃ x ∈ L, ∀ i, (x₂ i).1 = fun g => q ((x i).1 g))
    (hdual : ∀ y₁ ∈ (ρ₁.tate A).cocycles A S,
      (∀ (x₁ : ∀ i, ρ₁.localOneCocycles A (v i)), ∀ x ∈ L, (∀ i, (x i).1 = fun g => j ((x₁ i).1 g)) →
        ∑ i, pair A (x₁ i).1 (loc (v i) y₁) = 0) →
      ∃ y ∈ (ρ.tate A).cocycles A S, (∀ x ∈ L, ∑ i, pair A (x i).1 (loc (v i) y) = 0) ∧
        (fun g => jt (y g) - y₁ g) ∈ LinearMap.range (cobd (ρ₁.tate A).lin)) :
    ∀ h₂ ∈ ρ₂.cocycles A S, (∃ x₂ ∈ L₂, ∀ i, (x₂ i).1 = loc (v i) h₂) →
      ∃ h ∈ ρ.cocycles A S, (∃ x ∈ L, ∀ i, (x i).1 = loc (v i) h) ∧
        (fun g => q (h g) - h₂ g) ∈ LinearMap.range (cobd ρ₂.lin) :=
  ArtinAllFieldsProofs.DualSelmerDimensionCount.lift_of_dual' hK hS hv hρ hρ₁ hρ₂ j q hj hq hex hje hqe jt hjt L L₂ hL hqL hdual

end ArtinAllFieldsProofs.TwoBlockLinking
