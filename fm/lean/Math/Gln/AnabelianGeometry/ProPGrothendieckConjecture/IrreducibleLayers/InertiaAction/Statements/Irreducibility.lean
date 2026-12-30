import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.OpenSubgroupRepresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CharactersOfOrderP

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix Multiplicative ProPGrothendieck.IR.J2
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) (O : Subgroup Q)
def IsIrreducibleAlongCharacter (ψ : O →* ℂ_[p]) : Prop := 2 ≤ Module.finrank ℂ_[p] (TwistedFirstCohomology ψ) ∧ ∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ HomologyTrivialStabilizer₂ p G O, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ
def HasInfiniteOrderInHomology (y : Q) : Prop := ∃ l : Q → ℤ_[p], IsZeroExtendedHom O l ∧ l y ≠ 0
def KernelsIrreducibleAtGeneralCharacter : Prop := ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Q) e (τ : E →* Matrix (Fin e) (Fin e) ℤ_[p]) (Y : Finset O), Continuous τ →
  (Continuous fun z : E × Q => κ z.1 z.2) → G = cs κ.range → (∀ y ∈ Y, HasInfiniteOrderInHomology p O y) → ∃ ψ ψ' : O →* ℂ_[p], Continuous ψ ∧ ψ * ψ' = 1 ∧ (∀ y ∈ Y, ψ y ≠ 1) ∧
    IsIrreducibleAlongCharacter p (cs (τ.ker.map κ)) O ψ ∧ IsIrreducibleAlongCharacter p (cs (τ.ker.map κ)) O ψ'
end
def ForallStableOpenLayer (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n), Subgroup X.E → Subgroup X.F → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] g n X D O, p ≠ 2 → 2 ≤ g → X.IsGeometricSubgroup D → IsOpenStableSubgroup X O → T p g n X D O
def TA : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (U : OpenSubgroup E) m (τ : U →* Matrix (Fin m) (Fin m) ℚ_[p]), Continuous τ →
  ∃ (e : ℕ) (σ : E →* Matrix (Fin e) (Fin e) ℤ_[p]), Continuous σ ∧ σ.ker ≤ τ.ker.map U.toSubgroup.subtype
def S0 : Prop := ForallStableOpenLayer fun p _ _ n X D O => n = 0 → MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O → ActsIrreduciblyOnLayer p (kernelConjSet X D) O → KernelsIrreducibleAtGeneralCharacter p (kernelConjSet X D) O ∧ (DetectsOrderPTranslations p (kernelConjSet X D) O → CommutatorCharactersIndependent X D O)
def S1 : Prop := ForallStableOpenLayer fun p _ _ n X D O => n ≠ 0 → ActsIrreduciblyOnLayer p (kernelConjSet X D) O → KernelsIrreducibleAtGeneralCharacter p (kernelConjSet X D) O ∧ (DetectsOrderPTranslations p (kernelConjSet X D) O → CommutatorCharactersIndependent X D O)
def LayerFreeFaithfulOnHomology : Prop := ForallStableOpenLayer fun p _ _ n X _ O => (n ≠ 0 → ∃ (h : ℕ) (x : FreeGeneratorIndex h → X.F), IsFreeProPRankAtLeastThree p x) ∧ (∀ q ∉ O, ∃ a ∈ O, HasInfiniteOrderInHomology p O (q * a * q⁻¹ * a⁻¹)) ∧
  ∀ f : X.F →* Multiplicative (ZMod p), Continuous f → f ≠ 1 → (∀ i t, f (X.M.S.c i t) = 1) → O ≤ f.ker → ∀ i, HasInfiniteOrderInHomology p O (X.M.S.c i (ofAdd 1) ^ O.index)
def DualModulesReduction : Prop := ∀ (K L N : Type) [Field K] [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L] [Group N] r (ρ ρ' : N →* Matrix (Fin r) (Fin r) (PowerSeries K)) (B : Matrix (Fin r) (Fin r) (PowerSeries K))
  (z z' : Fin r → K), (∀ u, (ρ' u)ᵀ * B * ρ u = B) → (∀ w, vecMulVec z w ∈ Submodule.span K (Set.range fun u => (ρ u).map PowerSeries.constantCoeff) ∧
    vecMulVec z' w ∈ Submodule.span K (Set.range fun u => (ρ' u).map PowerSeries.constantCoeff)) → (∀ v v', PowerSeries.constantCoeff ∘ v = z → PowerSeries.constantCoeff ∘ v' = z' → v' ⬝ᵥ B *ᵥ v ≠ 0) →
  Submodule.span L (Set.range fun u => (ρ u).map (algebraMap _ L)) = ⊤
def ForallOneMoreCusp (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (_ : Subgroup X.E) (_ : Subgroup X.F) (U : Up X), Subgroup U.P → Prop) : Prop :=
  ForallStableOpenLayer fun p _ g n X D O => n ≤ 1 → LiesInFrattiniSubgroup p O → ∀ U : Up X, T p g n X D O U (O.comap U.A.φ.toMonoidHom)
def U0 : Prop := ForallOneMoreCusp fun p _ _ _ X D O U O₁ => U.fo.IsGeometricSubgroup (up D U) ∧ IsOpenStableSubgroup U.fo O₁ ∧ (HasCommutingPowersOnHomology p (kernelConjSet U.fo (up D U)) O₁ → HasCommutingPowersOnHomology p (kernelConjSet X D) O)
def ClassWithResidueExists : Prop := ForallOneMoreCusp fun p _ _ n _ _ _ U O₁ => ∀ ψ : O₁ →* ℂ_[p], Continuous ψ → ∃ m ∈ ContinuousTwistedCocycles ψ, ∃ y : O₁, IsConj (U.A.N.S.c (Fin.last n) (ofAdd 1)) y.1 ∧ m y ≠ 0
def I1 : Prop := ForallOneMoreCusp fun p _ _ _ X D O U O₁ => KernelsIrreducibleAtGeneralCharacter p (kernelConjSet X D) O → ActsIrreduciblyOnLayer p (kernelConjSet U.fo (up D U)) O₁
def C1 : Prop := ForallOneMoreCusp fun p _ _ _ X _ _ U O₁ => ∀ c : U.P →* Multiplicative (ZMod p), Continuous c → (∀ e, X.M.π (U.A.N.π e) = 1 → ∀ y, c (CuspidalExtension.KernelConj U.A.N e y) = c y) → O₁ ≤ c.ker
def N1 : Prop := ForallOneMoreCusp fun p _ _ _ _ D _ U O₁ => ActsIrreduciblyOnLayer p (kernelConjSet U.fo (up D U)) O₁ → DetectsOrderPTranslations p (kernelConjSet U.fo (up D U)) O₁
def HasNoncommutingFrattiniLayer {p : ℕ} [Fact p.Prime] {g n : ℕ} (X : HyperbolicMarkedExtension p g n) (D : Subgroup X.E) : Prop := ∃ O, IsOpenStableSubgroup X O ∧ LiesInFrattiniSubgroup p O ∧ KernelsIrreducibleAtGeneralCharacter p (kernelConjSet X D) O ∧ ¬ HasCommutingPowersOnHomology p (kernelConjSet X D) O
def V0 : Prop := J2.A0 fun p _ _ X D => IrreducibleOnCofinalLayers p (kernelConjSet X D) → HasNoncommutingFrattiniLayer X D ∧ CofinalCommutatorIndependence X D
def V1 : Prop := ForallOneMoreCusp fun p _ _ _ X D O U _ => KernelsIrreducibleAtGeneralCharacter p (kernelConjSet X D) O → ¬ HasCommutingPowersOnHomology p (kernelConjSet X D) O → HasNoncommutingFrattiniLayer U.fo (up D U) ∧ CofinalCommutatorIndependence U.fo (up D U)
def OfD : Prop := (TA → S0) ∧ (UV → FX → FreeFoxMatrixStatement → FreeFoxMatrixProducts → (TA → LayerFreeFaithfulOnHomology → R1 → FreeTranslateGramDetStatement → S1) ∧ (FreeIrreducibleIffGram → F3 → TA → LayerFreeFaithfulOnHomology → DualModulesReduction → U0 → ClassWithResidueExists → I1) ∧ (LayerFreeFaithfulOnHomology → ClassWithResidueExists)) ∧ (UV → LayerFreeFaithfulOnHomology → T2 → U0 → C1 → N1) ∧ (S0 → V0) ∧ (UV → LayerFreeFaithfulOnHomology → FreeLayerIrreducibilityStatement → S1 → U0 → I1 → N1 → V1) ∧
  (U0 → V0 → V1 → J2.G0 ∧ J2.LayersLiftToTwoPuncturings)
end ProPGrothendieck.IR.LogKillsPowerClasses
