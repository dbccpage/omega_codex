import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Statement


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Filter Topology Module Matrix Function AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles IsUniversalSurfaceCharacter SurfacePowerSeriesRing)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)

def ForAllSurfaceSubgroupBasesAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p) (U : Subgroup Y.Q) (g : ℕ), (Fin g ⊕ Fin g → U) → Prop) : Prop := SO.ForallSurfaceGroupsAtEveryPrime fun p _ Y => ∀ (U : Subgroup Y.Q) g (x : Fin g ⊕ Fin g → U), IsOpen (U : Set Y.Q) → IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr) → T p Y U g x

def TAAtEveryPrime : Prop := ForAllSurfaceSubgroupBasesAtEveryPrime fun p _ Y U g x => (∃ χ : _ →* SurfacePowerSeriesRing p g, IsUniversalSurfaceCharacter x χ) ∧ g - 1 = U.index * (Y.g - 1) ∧ (∀ ψ : U →* ℂ_[p], Continuous ψ → Set.BijOn (· ∘ x) (ContinuousTwistedCocycles ψ) {w | mu (ψ ∘ x - 1) w = 0} ∧ (ψ ≠ 1 → finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = 2 * g - 1)) ∧
  ∀ A : Set (U → ℂ_[p]), A ⊆ ContinuousTwistedCocycles (1 : U →* ℂ_[p]) → ∃ (h : ℕ) (τ : U →* Multiplicative (PadicIntLattice₂ p h)), Continuous τ ∧ Surjective τ ∧ (∀ y, τ y = 1 ↔ ∀ l ∈ A, l y = 0) ∧ Submodule.span ℤ_[p] (Set.range fun i => (τ (x i)).toAdd) = ⊤ ∧ (A = ContinuousTwistedCocycles (1 : U →* ℂ_[p]) → h = 2 * g)

def DeckMapsPreserveFormAtEveryPrime : Prop := ForAllSurfaceSubgroupBasesAtEveryPrime fun p _ _ U _ x => ∀ u (k : U → U), (∀ y, k y = u * y.1 * u⁻¹) → ∀ l ∈ ContinuousTwistedCocycles (1 : U →* ℂ_[p]), ∀ m ∈ ContinuousTwistedCocycles (1 : U →* ℂ_[p]), mu (l ∘ k ∘ x) (m ∘ k ∘ x) = mu (l ∘ x) (m ∘ x)

def ForAllLevelFreeBoundsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroupAtEveryPrime p) (U O : Subgroup Y.Q) (_ g' h _ _ : ℕ), (Fin g' ⊕ Fin g' → O) → (U →* Multiplicative (PadicIntLattice₂ p 2)) → ((U →* ℂ_[p]) → Prop) → (O →* Multiplicative (PadicIntLattice₂ p h)) → Prop) : Prop := ForAllSurfaceSubgroupBasesAtEveryPrime fun p _ Y U g x => ∀ e S c, IsIsotropicPlane x e →
  ∃ b, ∀ n (O : Subgroup Y.Q) g' h (x' : Fin g' ⊕ Fin g' → O) τ, Lo e S c n τ → IsProPSurfaceGroup p (x' ∘ .inl) (x' ∘ .inr) → T p Y U O g g' h b n x' e (fun ψ => O.subgroupOf U ≤ ψ.ker ∧ Gd S c ψ) τ

def LAAtEveryPrime : Prop := ForAllLevelFreeBoundsAtEveryPrime fun p _ _ U O _ _ _ b n _ e _ τ => ∀ u : U, (¬ ∀ i, (p : ℤ_[p]) ^ (n - b) ∣ (e u).toAdd i) → ∃ ξ, (∀ y z : O, z.1 = u * y * u.1⁻¹ → ξ ⬝ᵥ (τ z).toAdd = ξ ⬝ᵥ (τ y).toAdd) ∧ ∀ y : O, y.1 = u ^ p ^ n → ¬ (p : ℤ_[p]) ^ n ∣ ξ ⬝ᵥ (τ y).toAdd

def SurfaceRankStatementAtEveryPrime : Prop := ForAllLevelFreeBoundsAtEveryPrime fun p _ _ _ _ _ g' h b n _ _ _ _ => 2 * g' ≤ h + b * p ^ n

def DiscFormAuxiliaryStatementAtEveryPrime : Prop := ForAllLevelFreeBoundsAtEveryPrime fun _ _ _ _ _ _ _ _ _ _ x' _ _ τ => ∀ l, IsTangentFormToDisc τ l → (∀ m, IsTangentFormToDisc τ m → mu (l ∘ x') (m ∘ x') = 0) → l = 0

def StableLatticesLargeAtEveryPrime : Prop := ForAllLevelFreeBoundsAtEveryPrime fun p _ Y U _ g _ _ _ _ _ _ R τ => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun _ _ _ α => (∀ ψ, R ψ → IsSimpleOnOpenSubgroups₂ α U ψ) → ∀ B ≠ ⊥, IsStableNearOne α τ B → 2 * g - 2 ≤ finrank ℤ_[p] B

def NonsimplePointsAtEveryPrime : Prop := ForAllAutomorphismActionsAtEveryPrime fun p _ Y _ _ _ α => ∀ G (U : OpenSubgroup Y.Q) h (τ : _ →* Multiplicative (PadicIntLattice₂ p h)), 2 ≤ h → PreservesDisc α G τ → ∃ (S : Finset U.toSubgroup) (c : ℕ) (T : Finset _), (∀ B ∈ T, IsPSaturated B ∧ IsStableNearOne α τ B ∧ ¬ VirtuallySolubleAction.HoldsOffFinitelyManyWalls {y | (τ y).toAdd ∈ B} 1 (IsSimpleOnOpenSubgroups₂ (p := p) α _)) ∧
  ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p U.toSubgroup, τ.ker ≤ ψ.ker → Gd S c ψ → (∀ B ∈ T, ∃ y, (τ y).toAdd ∈ B ∧ ψ y ≠ 1) → IsSimpleOnOpenSubgroups₂ α _ ψ

def PlaneOfSimplePointsAtEveryPrime : Prop := ForAllSurfaceSubgroupBasesAtEveryPrime fun p _ Y U g x => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun _ _ _ α => Kw p α → 7 ≤ g → ∃ e S c, IsIsotropicPlane (p := p) x e ∧ ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p U, e.ker ≤ ψ.ker → Gd S c ψ → IsSimpleOnOpenSubgroups₂ α U ψ

def NPAtEveryPrime : Prop := D.ForallLayerChainDataAtEveryPrime fun p _ G _ _ _ X => ∀ (A : Type) [CommGroup A] [Finite A] (B : Subgroup A) (γ : A → G), X.h ≠ 0 → 2 * X.U.g < X.h + B.index → (∀ l, IsTangentFormToDisc X.τ l → (∀ m, IsTangentFormToDisc X.τ m → mu (l ∘ X.x) (m ∘ X.x) = 0) → l = 0) →
  (∀ a b, ∃ y, X.α (γ (a * b)) = X.α (γ a * γ b) * MulAut.conj y) → (∀ a ∉ B, ∃ ξ n y, X.α (γ a) ^ p ^ n = MulAut.conj y ∧ (∀ v, ξ ⬝ᵥ X.g (γ a) v = ξ ⬝ᵥ v) ∧ ¬ (p : ℤ_[p]) ^ n ∣ ξ ⬝ᵥ (X.τ y).toAdd) → HasNoStableSaturatedModuleAtEveryPrime X

end ProPGrothendieck.MonodromyTensorLemmas.P
