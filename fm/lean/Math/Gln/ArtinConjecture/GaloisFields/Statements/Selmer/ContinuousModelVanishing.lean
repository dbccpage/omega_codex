import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.AdjointSelmerVanishing
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ContinuousModels
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGalois.Sel
def ContinuousJetCocycles : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (ι : Type) [Finite ι]
  (Q : ℕ → FrobeniusTameData ι) (i : ι) (V : Finset (Ideal Zb)) ρ, 7 ≤ p → Ok δ s F → FiniteDimensional ℚ F → FiniteDimensional ℚ_[p] E →
  IsLift δ s F r₀ → UnrOff δ F (fun P => (p : Zb) ∈ P) r₀ → PlP p F V → (∀ P ∈ V, loc F P ≤ Gal (kF δ F)) →
  (∀ n, (Q n).Ok p n F ∧ ∀ j, (Q n).φ j δ = δ ∧ (Q n).φ j s ≠ s) →
  ArtinGalois.BNodes33.IsContinuousTameTypeDeformation E (DualNumber E) δ s F Q r₀ (fun j => if j = i then 1 + DualNumber.eps else 1) ρ →
  ∃ (c : ℕ) (z₀ : G → Matrix (Fin p) (Fin p) (OE E)), (∀ P ∈ V, IsContinuousIntegralCocycle E δ r₀ (loc F P) z₀ ∧ IsCrystallineCocycle E r₀ F P z₀) ∧
    ∀ m, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∃ z e, Z1 (Gal F) (fun g => am E δ r₀ m g) z ∧
      C1S F (fun P => (p : Zb) ∈ P ∨ Same F P ((Q n).P i)) z ∧ IsProj (push (Ideal.Quotient.mk _) r₀ ((Q n).φ i)) e ∧
      z ((Q n).τ i) = (p : IntegersModPrimePow₃ E m) ^ c • e ∧ ∀ P ∈ V, ∀ g ∈ loc F P, z g = red E m z₀ g
def ContinuousJetCocyclesOfProjectors : Prop := ProjFacts → ContinuousJetCocycles
def ContinuousSelmerVanishingOfCount : Prop := GreenbergWilesSelmerCount → AuxiliaryPlaceReciprocity → CrisBound → ContinuousJetCocycles → DualBd → ProjFacts → SeedStep →
  ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => ArtinGalois.BNodes33.PropB8_2c d10) → ArtinGaloisProofs.SelmerVanishingRigidity.Claims8 →
  ∀ C : ArtinSoluble.Main.Cond, ArtinGalois.BNodes33.ImpLargeC C → ArtinGaloisProofs.SelmerVanishingRigidity.AdjointSelmerVanishes C
end ArtinGalois.Sel
