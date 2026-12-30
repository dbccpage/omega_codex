import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Statement

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Filter Topology Module Matrix Function AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles IsUniversalSurfaceCharacter SurfacePowerSeriesRing)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {p : ℕ} [Fact p.Prime] {V Q E : Type} [Group V] [TopologicalSpace V] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {h k : ℕ} {U O : Subgroup Q}
variable (p h) in
abbrev PadicIntLattice₂ : Type := Fin h → ℤ_[p]
def Gd (S : Finset V) (c : ℕ) (ψ : V →* ℂ_[p]) : Prop := ψ ≠ 1 ∧ ∀ a ∈ S, ψ a ^ p ^ c = 1 → ψ a = 1
def IsSurjectiveFiniteIndexOn (L : PadicIntLattice₂ p h →ₗ[ℤ_[p]] PadicIntLattice₂ p k) (T : Finset (Submodule ℤ_[p] (PadicIntLattice₂ p h))) : Prop := Surjective L ∧ ∃ c : ℕ, ∀ B ∈ T, ∀ v, (p : ℤ_[p]) ^ c • v ∈ B.map L
def IsTangentFormToDisc (τ : V →* Multiplicative (PadicIntLattice₂ p h)) (l : V → ℂ_[p]) : Prop := l ∈ ContinuousTwistedCocycles (1 : V →* ℂ_[p]) ∧ ∀ y, τ y = 1 → l y = 0
def IsStableNearOne (α : E →* MulAut Q) (τ : U →* Multiplicative (PadicIntLattice₂ p h)) (B : Submodule ℤ_[p] (PadicIntLattice₂ p h)) : Prop := ∀ᶠ e in 𝓝 1, ∀ y z : U, z = α e y → (τ y).toAdd ∈ B → (τ z).toAdd ∈ B
def Lo (e : U →* Multiplicative (PadicIntLattice₂ p 2)) (S : Finset U) (c n : ℕ) (τ : O →* Multiplicative (PadicIntLattice₂ p h)) : Prop := O ≤ U ∧ (∀ y : U, y.1 ∈ O ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ (e y).toAdd i) ∧ Continuous τ ∧ Surjective τ ∧
  ∀ (y : O) (z : U), z.1 = y → (τ y = 1 ↔ ∀ ψ : U →* ℂ_[p], O.subgroupOf U ≤ ψ.ker → Gd S c ψ → ∀ d ∈ ContinuousTwistedCocycles ψ, d z = 0)
def IsIsotropicPlane {g : ℕ} (x : Fin g ⊕ Fin g → V) (e : V →* Multiplicative (PadicIntLattice₂ p 2)) : Prop := Continuous e ∧ Surjective e ∧ mu (fun i => (e (x i)).toAdd 0) (fun i => (e (x i)).toAdd 1) = 0
end
def SaturatedLatticeQuotients : Prop := ForallPrimesAndRanks fun p _ h => ∀ B, IsPSaturated B → ∃ L : PadicIntLattice₂ p h →ₗ[ℤ_[p]] PadicIntLattice₂ p (h - finrank ℤ_[p] B), Surjective L ∧ L.ker = B
def GeneralLatticeQuotient : Prop := ForallPrimesAndRanks fun p _ h => ∀ k (T : Finset (Submodule ℤ_[p] _)) y y', k + 2 ≤ h → (∀ B ∈ T, k + 2 ≤ finrank ℤ_[p] B) → ∃ L : PadicIntLattice₂ p h →ₗ[ℤ_[p]] PadicIntLattice₂ p k, IsSurjectiveFiniteIndexOn L T ∧ L y = 0 ∧ L y' = 0
def IsotropicPlaneStatement : Prop := ForallPrimesAndRanks fun p _ h => ∀ g (b : Fin g ⊕ Fin g → _) (T : Finset (Submodule ℤ_[p] _)), 2 ≤ g → h = 2 * g → Submodule.span ℤ_[p] (Set.range b) = ⊤ → (∀ B ∈ T, 2 ≤ finrank ℤ_[p] B) →
  ∃ L : PadicIntLattice₂ p h →ₗ[ℤ_[p]] PadicIntLattice₂ p 2, IsSurjectiveFiniteIndexOn L T ∧ mu (fun i => L (b i) 0) (fun i => L (b i) 1) = 0
def FormsOnDisc : Prop := ForallPrimesAndRanks fun p _ h => ∀ (V : Type) [Group V] [TopologicalSpace V] [CompactSpace V] (τ : V →* Multiplicative (PadicIntLattice₂ p h)) l, Continuous τ → Surjective τ → ((IsTangentFormToDisc τ l ↔ ∃ ξ, ∀ y, l y = ξ ⬝ᵥ zC p ∘ (τ y).toAdd) ∧
  (IsTangentFormToDisc τ l → Set.range l ⊆ Set.range (zC p) → ∃ ξ, ∀ y, l y = zC p (ξ ⬝ᵥ (τ y).toAdd)))
def ForAllSurfaceSubgroupBases (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (U : Subgroup Y.Q) (g : ℕ), (Fin g ⊕ Fin g → U) → Prop) : Prop := SO.ForallSurfaceGroups fun p _ Y => ∀ (U : Subgroup Y.Q) g (x : Fin g ⊕ Fin g → U), IsOpen (U : Set Y.Q) → IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr) → T p Y U g x
def TA : Prop := ForAllSurfaceSubgroupBases fun p _ Y U g x => (∃ χ : _ →* SurfacePowerSeriesRing p g, IsUniversalSurfaceCharacter x χ) ∧ g - 1 = U.index * (Y.g - 1) ∧ (∀ ψ : U →* ℂ_[p], Continuous ψ → Set.BijOn (· ∘ x) (ContinuousTwistedCocycles ψ) {w | mu (ψ ∘ x - 1) w = 0} ∧ (ψ ≠ 1 → finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = 2 * g - 1)) ∧
  ∀ A : Set (U → ℂ_[p]), A ⊆ ContinuousTwistedCocycles (1 : U →* ℂ_[p]) → ∃ (h : ℕ) (τ : U →* Multiplicative (PadicIntLattice₂ p h)), Continuous τ ∧ Surjective τ ∧ (∀ y, τ y = 1 ↔ ∀ l ∈ A, l y = 0) ∧ Submodule.span ℤ_[p] (Set.range fun i => (τ (x i)).toAdd) = ⊤ ∧ (A = ContinuousTwistedCocycles (1 : U →* ℂ_[p]) → h = 2 * g)
def DeckMapsPreserveForm : Prop := ForAllSurfaceSubgroupBases fun p _ _ U _ x => ∀ u (k : U → U), (∀ y, k y = u * y.1 * u⁻¹) → ∀ l ∈ ContinuousTwistedCocycles (1 : U →* ℂ_[p]), ∀ m ∈ ContinuousTwistedCocycles (1 : U →* ℂ_[p]), mu (l ∘ k ∘ x) (m ∘ k ∘ x) = mu (l ∘ x) (m ∘ x)
def FormPartsFromBelow : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] (N : Subgroup V) [N.Normal], IsOpen (N : Set V) → ⁅(⊤ : Subgroup V), ⊤⁆ ≤ N → {ψ : V →* ℂ_[p] | N ≤ ψ.ker}.Finite ∧ ∀ l ∈ ContinuousTwistedCocycles (1 : N →* ℂ_[p]),
  ∃ d : (V →* ℂ_[p]) → V → ℂ_[p], (∀ ψ : V →* ℂ_[p], N ≤ ψ.ker → d ψ ∈ ContinuousTwistedCocycles ψ ∧ ∀ y : N, N.index * d ψ y = ∑ᶠ q : V ⧸ N, ψ q.out⁻¹ * l (MulAut.conjNormal q.out y)) ∧ ∀ y : N, l y = ∑ᶠ ψ ∈ {ψ : V →* ℂ_[p] | N ≤ ψ.ker}, d ψ y
def ForAllLevelFreeBounds (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (U O : Subgroup Y.Q) (_ g' h _ _ : ℕ), (Fin g' ⊕ Fin g' → O) → (U →* Multiplicative (PadicIntLattice₂ p 2)) → ((U →* ℂ_[p]) → Prop) → (O →* Multiplicative (PadicIntLattice₂ p h)) → Prop) : Prop := ForAllSurfaceSubgroupBases fun p _ Y U g x => ∀ e S c, IsIsotropicPlane x e →
  ∃ b, ∀ n (O : Subgroup Y.Q) g' h (x' : Fin g' ⊕ Fin g' → O) τ, Lo e S c n τ → IsProPSurfaceGroup p (x' ∘ .inl) (x' ∘ .inr) → T p Y U O g g' h b n x' e (fun ψ => O.subgroupOf U ≤ ψ.ker ∧ Gd S c ψ) τ
def LA : Prop := ForAllLevelFreeBounds fun p _ _ U O _ _ _ b n _ e _ τ => ∀ u : U, (¬ ∀ i, (p : ℤ_[p]) ^ (n - b) ∣ (e u).toAdd i) → ∃ ξ, (∀ y z : O, z.1 = u * y * u.1⁻¹ → ξ ⬝ᵥ (τ z).toAdd = ξ ⬝ᵥ (τ y).toAdd) ∧ ∀ y : O, y.1 = u ^ p ^ n → ¬ (p : ℤ_[p]) ^ n ∣ ξ ⬝ᵥ (τ y).toAdd
def SurfaceRankStatement : Prop := ForAllLevelFreeBounds fun p _ _ _ _ _ g' h b n _ _ _ _ => 2 * g' ≤ h + b * p ^ n
def DiscFormAuxiliaryStatement : Prop := ForAllLevelFreeBounds fun _ _ _ _ _ _ _ _ _ _ x' _ _ τ => ∀ l, IsTangentFormToDisc τ l → (∀ m, IsTangentFormToDisc τ m → mu (l ∘ x') (m ∘ x') = 0) → l = 0
def StableLatticesLarge : Prop := ForAllLevelFreeBounds fun p _ Y U _ g _ _ _ _ _ _ R τ => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun _ _ _ α => (∀ ψ, R ψ → IsSimpleOnOpenSubgroups₂ α U ψ) → ∀ B ≠ ⊥, IsStableNearOne α τ B → 2 * g - 2 ≤ finrank ℤ_[p] B
def NonsimplePoints : Prop := ForAllAutomorphismActions fun p _ Y _ _ _ α => ∀ G (U : OpenSubgroup Y.Q) h (τ : _ →* Multiplicative (PadicIntLattice₂ p h)), 2 ≤ h → PreservesDisc α G τ → ∃ (S : Finset U.toSubgroup) (c : ℕ) (T : Finset _), (∀ B ∈ T, IsPSaturated B ∧ IsStableNearOne α τ B ∧ ¬ VirtuallySolubleAction.HoldsOffFinitelyManyWalls {y | (τ y).toAdd ∈ B} 1 (IsSimpleOnOpenSubgroups₂ (p := p) α _)) ∧
  ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p U.toSubgroup, τ.ker ≤ ψ.ker → Gd S c ψ → (∀ B ∈ T, ∃ y, (τ y).toAdd ∈ B ∧ ψ y ≠ 1) → IsSimpleOnOpenSubgroups₂ α _ ψ
def PlaneOfSimplePoints : Prop := ForAllSurfaceSubgroupBases fun p _ Y U g x => SO.FiniteOrbits₃.ForallProfiniteActions Y.Q fun _ _ _ α => Kw p α → 7 ≤ g → ∃ e S c, IsIsotropicPlane (p := p) x e ∧ ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p U, e.ker ≤ ψ.ker → Gd S c ψ → IsSimpleOnOpenSubgroups₂ α U ψ
def NP : Prop := D.ForallLayerChainData fun p _ G _ _ _ X => ∀ (A : Type) [CommGroup A] [Finite A] (B : Subgroup A) (γ : A → G), X.h ≠ 0 → 2 * X.U.g < X.h + B.index → (∀ l, IsTangentFormToDisc X.τ l → (∀ m, IsTangentFormToDisc X.τ m → mu (l ∘ X.x) (m ∘ X.x) = 0) → l = 0) →
  (∀ a b, ∃ y, X.α (γ (a * b)) = X.α (γ a * γ b) * MulAut.conj y) → (∀ a ∉ B, ∃ ξ n y, X.α (γ a) ^ p ^ n = MulAut.conj y ∧ (∀ v, ξ ⬝ᵥ X.g (γ a) v = ξ ⬝ᵥ v) ∧ ¬ (p : ℤ_[p]) ^ n ∣ ξ ⬝ᵥ (X.τ y).toAdd) → HasNoStableSaturatedModule X
def DiscLemmasImplication : Prop := (SaturatedLatticeQuotients → TA) ∧ (FormsOnDisc → TA → LA) ∧ (FormsOnDisc → TA → FormPartsFromBelow → PointsOfFlatLemma → SurfaceRankStatement) ∧ (TA → DeckMapsPreserveForm → FormPartsFromBelow → DiscFormAuxiliaryStatement) ∧ (FormsOnDisc → TA → StableLatticesLarge) ∧ (FlatsOfSet → SubPadicFreeCriterion → ConeFrameCocycles → LayerFrames → NonsimplePoints) ∧ (SaturatedLatticeQuotients → IsotropicPlaneStatement → TA → LayerFrames → SimpleAtGeneralPoints → W6 → NonsimplePoints → PlaneOfSimplePoints) ∧ (FormsOnDisc → ConeFrameCocycles → StableModuleVectorLinearAtOne → NP) ∧
  (GeneralLatticeQuotient → TA → LayerFrames → SimpleAtGeneralPoints → NonsimplePoints → PlaneOfSimplePoints → LA → SurfaceRankStatement → DiscFormAuxiliaryStatement → StableLatticesLarge → NP → WeightsGiveSimpleParts)
end ProPGrothendieck.MonodromyTensorLemmas.P
