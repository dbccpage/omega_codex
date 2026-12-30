import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.ClosedProPSubgroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferCharacters.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.ProcyclicSubgroups.TorsionModuleLattice

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.E
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification.G ProPGrothendieck.RestrictedRamification.H ProPGrothendieck.RestrictedRamification.B Module Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] (Z : Subgroup G) (c : Multiplicative ℤ_[p] →ₜ* G) (η : G →* ℤ_[p]ˣ) (S : Set X)
def ce (g : G) : End ℤ_[p] (G → PadicQuotientModule p) := LinearMap.funLeft _ _ fun x => g⁻¹ * x * g
def PolynomialKillsCharacters : Prop := ∀ W : OpenNormalSubgroup G, ∀ t ≠ 1, ∃ q : ℤ_[p][X], q ≠ 0 ∧ ∀ φ : G → PadicQuotientModule p, IsSmoothCharacterOn (Z ⊓ W.toSubgroup) φ → VanishesOnSubgroup (Z ⊓ W.toSubgroup) (aeval (ce (p := p) (c t)) q φ)
def IsNormalizingProcyclicFrame : Prop := Continuous η ∧ IsClosed (Z : Set G) ∧ Z ≤ η.ker ∧ η (c (ofAdd 1)) ≠ 1 ∧ ∀ t, c t ∈ Subgroup.normalizer (Z : Set G)
def IsPlaceSystem : Prop := S.Nonempty ∧ (∀ u : G, u • S = S) ∧ (∀ g, ∃ t, η g = η (c t)) ∧ ∀ w ∈ S, IsClosed (stabilizer G w : Set G) ∧ ¬ stabilizer G w ≤ η.ker
def IsSplitTransferFamily (U : Subgroup G) (γ : G) (l : ℤ_[p]) (φ : ∀ V : Subgroup G, V →* Multiplicative (PadicQuotientModule p)) : Prop := ∀ V ∈ Set.Icc Z U, IsOpen (V : Set G) → IsOpen ((φ V).ker : Set V) ∧ (∀ w ∈ S, ∀ v : V, v.1 • w = w → φ V v = 1) ∧
  (γ ∈ Subgroup.normalizer (V : Set G) → ∀ v v' : V, v'.1 = γ * v * γ⁻¹ → (φ V v').toAdd = l • (φ V v).toAdd) ∧
  ∀ V' ≤ U, ∀ (h : V ≤ V') [(V.subgroupOf V').FiniteIndex], ((φ V).comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom).transfer = φ V'
def IsIntegralCocycleFamily (ξ : Subgroup G → G → ℤ_[p]) : Prop := ¬ VanishesOnSubgroup η.ker (ξ ⊤) ∧ ∀ V ≥ Z, IsOpen (V : Set G) → ContinuousOn (ξ V) V ∧ (∀ u ∈ V, ∀ v ∈ V, ξ V (u * v) = ξ V u + η u * ξ V v) ∧ (∀ w ∈ S, ∃ a, ∀ v ∈ V, v • w = w → ξ V v = η v * a - a) ∧
  ∀ V' ≥ V, ∃ W : OpenNormalSubgroup G, ∀ x ∈ W.toSubgroup ⊓ η.ker, ξ V' x = ∑ᶠ q ∈ ((↑) '' (V' : Set G) : Set (G ⧸ V)), η q.out * ξ V (q.out⁻¹ * x * q.out)
end
def ForallProcyclicFrames (T : ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X], Subgroup G → Subgroup G → (Multiplicative ℤ_[p] →ₜ* G) → (G →* ℤ_[p]ˣ) → Set X → Prop) : Prop :=
  ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (X : Type) [MulAction G X] (Z : Subgroup G) c (η : G →* ℤ_[p]ˣ) (S : Set X), IsNormalizingProcyclicFrame Z c η → IsPlaceSystem c η S → T p G X Z (Z ⊔ c.toMonoidHom.range) c η S
def FormOnRootsDetectsClasses : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ U, IsCharacterNearOne U (cy p K M) → ∀ Z ≤ U.toSubgroup, IsClosed (Z : Set (M ≃ₐ[K] M)) → ∀ γ ∈ Subgroup.normalizer (Z : Set (M ≃ₐ[K] M)), ∀ l, IsNontrivialPrincipalUnit l → HasEigenFormOnClasses (cy p K M) Z γ l →
  ∃ d, IsIdealMapOnLayers m U.toSubgroup Z γ l d ∧ ∀ (F : IntermediateField K M) [NumberField F], F.fixingSubgroup ∈ Set.Icc Z U.toSubgroup → ComponentsTrivialAt m (d ∘ up (F := F)) Set.univ
def SplitTransferFamilyExists : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => ∀ U, IsCharacterNearOne U (cy p K M) → ∀ Z ≤ U.toSubgroup, IsClosed (Z : Set (M ≃ₐ[K] M)) → ∀ γ ∈ Subgroup.normalizer (Z : Set (M ≃ₐ[K] M)), ∀ l, IsNontrivialPrincipalUnit l → HasEigenFormOnClasses (cy p K M) Z γ l →
  ∃ φ, IsSplitTransferFamily Z {x : Ideal (𝓞 M) | IsPlaceOver₃ p x} U.toSubgroup γ l φ ∧ ∃ V ∈ Set.Icc Z U.toSubgroup, IsOpen (V : Set (M ≃ₐ[K] M)) ∧ φ V ≠ 1
def TorsionToIntegralValues : Prop := ForallProcyclicFrames fun _ _ G _ _ _ _ _ Z Y c η S => ∀ φ, IsSplitTransferFamily Z S ⊤ (c (ofAdd 1)) (η (c (ofAdd 1))).1 φ → (∃ V ≥ η.ker, IsOpen (V : Set G) ∧ φ V ≠ 1) → ∃ ξ, IsIntegralCocycleFamily Y η S ξ
def IntegralToMeasureCocycle : Prop := ForallProcyclicFrames fun _ _ _ _ _ _ _ _ _ Y _ η S => ∀ ξ, IsIntegralCocycleFamily Y η S ξ → F.HasLocallyCoboundaryMeasureCocycle Y η S
def CutoffOperatorExists : Prop := ForallProcyclicFrames fun p _ G _ _ _ _ _ Z Y c η S => PolynomialKillsCharacters Z c → (∀ U : OpenSubgroup G, (ContinuousCharactersModN p U).Finite) → F.PolynomialKillsSplitCharacters η S → F.HasLocallyCoboundaryMeasureCocycle Y η S → ∃ A, A ⊂ S ∧ A.Nonempty ∧ F.CharactersCutOffOutside η S A
def ChangeOfBaseField : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => ∀ (Z : Subgroup (M ≃ₐ[K] M)) c l, IsNormalizingProcyclicFrame Z c (cy p K M) → PolynomialKillsCharacters Z c → IsNontrivialPrincipalUnit l → HasEigenFormOnClasses (cy p K M) Z (c (ofAdd 1)) l → ∃ (F : IntermediateField K M) (_ : NumberField F) (Z' : Subgroup (M ≃ₐ[F] M)) (c' : _) (η : _ →* ℤ_[p]ˣ) (φ : _),
  η.ker = CyclotomicKernel p F M ∧ IsNormalizingProcyclicFrame Z' c' η ∧ IsPlaceSystem c' η {x : Ideal (𝓞 M) | IsPlaceOver₃ p x} ∧ PolynomialKillsCharacters Z' c' ∧ IsSplitTransferFamily Z' {x : Ideal (𝓞 M) | IsPlaceOver₃ p x} ⊤ (c' (ofAdd 1)) (η (c' (ofAdd 1))).1 φ ∧ ∃ V ≥ η.ker, IsOpen (V : Set (M ≃ₐ[F] M)) ∧ φ V ≠ 1
def OnlyCyclotomicWeight : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ (Z : Subgroup (M ≃ₐ[K] M)) c l, IsNormalizingProcyclicFrame Z c (cy p K M) → PolynomialKillsCharacters Z c → IsNontrivialPrincipalUnit l → ¬ HasEigenFormOnClasses (cy p K M) Z (c (ofAdd 1)) l
def SubOneSurjective : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (J : Subgroup G) (z : Multiplicative ℤ_[p] →ₜ* G), IsClosed (J : Set G) → (∀ t, z t ∈ Subgroup.normalizer (J : Set G) ∧ (z t ∈ J → t = 1)) → (∀ T ≤ J ⊔ z.toMonoidHom.range, H.IndexPCharacterCondition p T) →
  ∀ φ : G → PadicQuotientModule p, IsSmoothCharacterOn J φ → ∃ ψ, IsSmoothCharacterOn J ψ ∧ VanishesOnSubgroup J (φ - (cj ψ (z (ofAdd 1)) - ψ))
def KernelOfSurjectionSmall : Prop := ∀ (p n : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Module ℤ_[p] D] (T s : End ℤ_[p] D) (e : D →+ Fin n → PadicQuotientModule p), (∀ v, (∃ k, (T ^ k) v = 0) ∧ ((∀ k, e ((T ^ k) v) = 0) → v = 0)) → Commute T s → Function.Surjective s →
  ∃ q : ℤ_[p][X], q ≠ 0 ∧ ∀ v, s v = 0 → aeval T q v = 0
def ProcyclicKernelSubgroupClaim : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (χ : G →* ℤ_[p]ˣ) (A : Subgroup G) (c : Multiplicative ℤ_[p] →ₜ* G), Continuous χ → (∀ T ≤ χ.ker, H.IndexPCharacterCondition p T) → IsClosedProP p A → IsClosedFinitelyGenerated A → ¬ A ≤ χ.ker → (∀ t, c t ∈ Subgroup.normalizer (A : Set G) ∧ (c t ∈ A → t = 1)) →
  ∃ (Z : Subgroup G) (h : _) (θ : G → ℤ_[p]), IsNormalizingProcyclicFrame Z h χ ∧ PolynomialKillsCharacters Z h ∧ ContinuousOn θ Z ∧ IsAdditiveOn₂ Z θ ∧ ¬ VanishesOnSubgroup Z θ ∧ VanishesOnSubgroup Z (cj θ (h (ofAdd 1)) - θ)
def ProcyclicFrameCocycleClaim : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (χ : G →* ℤ_[p]ˣ) (Z : Subgroup G) h (θ : G → ℤ_[p]) (u : ℤ_[p]), IsNormalizingProcyclicFrame Z h χ → PolynomialKillsCharacters Z h → ContinuousOn θ Z → IsAdditiveOn₂ Z θ → ¬ VanishesOnSubgroup Z θ → VanishesOnSubgroup Z (cj θ (h (ofAdd 1)) - u • θ) →
  ‖χ (h (ofAdd 1)) * u - 1‖ < 1 ∧ HasEigenFormOnClasses χ Z (h (ofAdd 1)) (χ (h (ofAdd 1)) * u)
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (a c : Multiplicative ℤ_[p] →ₜ* G)
def IsScalingConjugation (u : ℤ_[p]) : Prop := Function.Injective a ∧ (∀ s t, c t = a s → t = 1) ∧ ∀ s, c (ofAdd 1) * a (ofAdd s) * (c (ofAdd 1))⁻¹ = a (ofAdd (u * s))
end
def SolubleProPGroupClaim : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => (∀ (c : Multiplicative ℤ_[p] →ₜ* G) (P : Subgroup G), c ≠ 1 → Function.Injective c ∧ (IsClosedProP p P → (∀ g ∈ P, ∀ t, Commute g (c t)) → ∃ g, P = (Subgroup.zpowers g).topologicalClosure)) →
  ∀ Z : Subgroup G, IsClosedProP p Z → Group.IsSolvable Z → (∃ g, Z = (Subgroup.zpowers g).topologicalClosure) ∨ ∃ a c, ∃ u ≠ (1 : ℤ_[p]), IsScalingConjugation a c u ∧ Z = a.toMonoidHom.range ⊔ c.toMonoidHom.range
def TA : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (X : Type) [MulAction G X] (χ : G →* ℤ_[p]ˣ) (S T : Set X) (U : OpenNormalSubgroup G) a c, IsCharacterNearOne U χ → divisibleKernelCondition χ S U → (∀ y H, IsOpenPartOfStabilizer S U y H → p ^ 2 ≤ (ContinuousCharactersModN p H).encard) → cx χ S U T → (∀ t, a t ∈ U ∧ c t ∈ U ∧ χ (a t) = 1) →
  IsScalingConjugation a c (χ (c (ofAdd 1))).1 → ∃ x ∈ S, x ∉ T ∧ ∀ t, a t • x = x ∧ c t • x = x
def OpenPartCharacterLowerBound : Prop := ForallPlaceConditions fun p _ _ _ _ _ _ _ S U _ => ∀ y H, IsOpenPartOfStabilizer S U y H → p ^ 2 ≤ (ContinuousCharactersModN p H).encard
def ClosedProPImplications : Prop := TorsionEmbeddingZMod → ExtensionAndConjugateSums → (FormOnRootsDetectsClasses → SplitTransferFamilyExists) ∧ TorsionToIntegralValues ∧ IntegralToMeasureCocycle ∧ CutoffOperatorExists ∧ (SplitTransferFamilyExists → ChangeOfBaseField) ∧ (ChangeOfBaseField → TorsionToIntegralValues → IntegralToMeasureCocycle → CutoffOperatorExists → OnlyCyclotomicWeight) ∧ SubOneSurjective ∧ KernelOfSurjectionSmall ∧ (SubOneSurjective → KernelOfSurjectionSmall → G.GeneratorsIndexGrowth → H.KernelGeneration₂ → ProcyclicKernelSubgroupClaim) ∧ ProcyclicFrameCocycleClaim ∧ TA ∧ (H.CyclotomicKernelTransferProperty → OpenToClosedTransfer → ProcyclicKernelSubgroupClaim → ProcyclicFrameCocycleClaim → OnlyCyclotomicWeight → FgProPNotFibre) ∧ (SolubleProPGroupClaim → ProcyclicFrameCocycleClaim → OnlyCyclotomicWeight → TA → OpenPartCharacterLowerBound → SolubleProPDichotomy)
end ProPGrothendieck.RestrictedRamification.E
