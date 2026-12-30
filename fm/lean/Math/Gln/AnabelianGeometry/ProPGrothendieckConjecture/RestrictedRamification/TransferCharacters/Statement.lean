import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferCharacters.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.SubnormalSubgroups.NormalChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.Part02

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.H
open NumberField Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification.G Module
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (T T' W : Subgroup G)
def IsSmoothCharacterOn (φ : G → B.PadicQuotientModule p) : Prop := IsAdditiveOn₂ T φ ∧ ∃ V : OpenSubgroup G, VanishesOnSubgroup (T ⊓ V.toSubgroup) φ
def IsConjugationInvariantOn (φ : G → B.PadicQuotientModule p) : Prop := ∀ t ∈ T, VanishesOnSubgroup T' (cj φ t - φ)
variable (p)
def CharactersAgreeAt (x y : G) : Prop := ∀ φ : G → B.PadicQuotientModule p, IsSmoothCharacterOn T φ → φ x = φ y
def IsClosedNormalPair : Prop := IsClosed (T : Set G) ∧ IsClosed (T' : Set G) ∧ T' ≤ T ∧ (T'.subgroupOf T).Normal
def Tq : Prop := ∀ U : OpenSubgroup G, ∀ φ ∈ ContinuousCharactersModN p U, ∀ a b : U, a.1 ∈ W → b.1 ∈ W → φ a ≠ 1 → ∀ (j : ℕ) V, V = φ.ker.map U.toSubgroup.subtype ⊓ W →
  (φ b ≠ 1 → CharactersAgreeAt p V (a.1 ^ p) (b.1 ^ p) → ∀ l ∈ ContinuousCharactersModN (p ^ j) U, l a = l b) ∧ ∀ h : b ∈ φ.ker, CharactersAgreeAt p V (a.1 * b.1 * a.1⁻¹) b.1 → ∀ μ ∈ ContinuousCharactersModN (p ^ j) φ.ker, μ.transfer = 1 → μ ⟨b, h⟩ = 1
def ClosedTransferInjective : Prop := ∀ T', IsClosedNormalPair T T' → T'.relIndex T = p → ∀ x ∈ T, ∀ y ∈ T, x ∉ T' → y ∉ T' → CharactersAgreeAt p T' (x ^ p) (y ^ p) → CharactersAgreeAt p T x y
def IndexPCharacterCondition : Prop := ∀ T', IsClosedNormalPair T T' → T'.relIndex T = p → ∀ a ∈ T, ∀ b ∈ T', a ∉ T' → CharactersAgreeAt p T' (a * b * a⁻¹) b → ∀ μ : G → B.PadicQuotientModule p, IsSmoothCharacterOn T' μ → (∀ x ∈ T, x ∉ T' → μ (x ^ p) = 0) → μ b = 0
def InvariantCharactersExtend : Prop := ∀ ξ : G → B.PadicQuotientModule p, IsSmoothCharacterOn T' ξ → IsConjugationInvariantOn T T' ξ → ∃ l, IsSmoothCharacterOn T l ∧ VanishesOnSubgroup T' (l - ξ)
def WeakExtensionProperty : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [Pf F] (ρ : F →ₜ* G) (A : Subgroup F), IsClosed (A : Set F) → ρ.toMonoidHom.ker ≤ A → A.map ρ.toMonoidHom = T → InvariantCharactersExtend p A ρ.toMonoidHom.ker
def NoFiniteSubmodule : Prop := ∀ l : G → B.PadicQuotientModule p, IsSmoothCharacterOn T' l → VanishesOnSubgroup W l → ∃ g ∈ T, ∃ μ ν, IsSmoothCharacterOn T' μ ∧ VanishesOnSubgroup W μ ∧ IsSmoothCharacterOn T' ν ∧ VanishesOnSubgroup W ν ∧ VanishesOnSubgroup T' (l - p • μ - (cj ν g - ν))
def ClosedSubgroupConditions : Prop := ∀ T : Subgroup G, IsClosed (T : Set G) → (T ≤ W → WeakExtensionProperty p T ∧ ClosedTransferInjective p T) ∧ (W.relIndex T = 0 → NoFiniteSubmodule p T (T ⊓ W) ⊥)
def InvariantCharactersOrderP : Set (T → B.PadicQuotientModule p) := {f | ∃ ξ, IsSmoothCharacterOn T ξ ∧ IsConjugationInvariantOn ⊤ T ξ ∧ VanishesOnSubgroup T (p • ξ) ∧ f = fun x : T => ξ x}
end
def TorsionEmbeddingZMod : Prop := ∀ (p : ℕ) [Fact p.Prime], (∀ j, ∃ ι : ZMod (p ^ j) →+ B.PadicQuotientModule p, Function.Injective ι ∧ ∀ w, p ^ j • w = 0 → w ∈ Set.range ι) ∧ (∀ w : B.PadicQuotientModule p, ∃ j, p ^ j • w = 0) ∧ (∀ f : B.PadicQuotientModule p →+ B.PadicQuotientModule p, ∃ c : ℤ_[p], ∀ w, f w = c • w) ∧
  (∀ (A C : Type) [AddCommGroup A] [AddCommGroup C] (i : A →+ C) (f : A →+ B.PadicQuotientModule p), Function.Injective i → ∃ g : C →+ B.PadicQuotientModule p, g.comp i = f) ∧ (p ≠ 2 → ∃ l : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous l ∧ ¬ p ∣ Nat.card l.ker)
def ExtensionAndConjugateSums : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (T T' : Subgroup G) (ξ : G → B.PadicQuotientModule p), IsClosedNormalPair T T' → IsSmoothCharacterOn T' ξ → (∃ j, VanishesOnSubgroup T' (p ^ j • ξ)) ∧ (∃ (U : OpenSubgroup G) (l : _), T' ≤ U ∧ IsSmoothCharacterOn U.toSubgroup l ∧ VanishesOnSubgroup T' (l - ξ)) ∧
  (VanishesOnSubgroup (T' ⊓ ⁅T, T⁆.topologicalClosure) ξ → ∃ l, IsSmoothCharacterOn T l ∧ VanishesOnSubgroup T' (l - ξ)) ∧ (T'.relIndex T ≠ 0 → ∃ l, IsSmoothCharacterOn T l ∧ VanishesOnSubgroup T' (l - ProPGrothendieck.RestrictedRamification.G.tr T' T ξ)) ∧ (¬ p ∣ T'.relIndex T → IsAdditiveOn₂ T ξ → VanishesOnSubgroup T' ξ → VanishesOnSubgroup T ξ)
def N3 : Prop := ForallAutomorphismPairs fun p m s k K L _ _ _ _ _ σ τ => UnitNormsArePrimePowers p m σ τ s (k + 1) → (∀ q : Ideal (𝓞 L), q.IsMaximal → (m : 𝓞 L) ∉ q → q.inertia (L ≃ₐ[K] L) = ⊥) → ∀ I : Ideal (𝓞 L), IsNonzeroCoprimeIdeal m I → IsRayEquivalent₂ m s I (σ • I) →
  ∃ (t : ℕ) (C : Ideal (𝓞 K)) (w : 𝓞 L), ¬ p ∣ t ∧ IsNonzeroCoprimeIdeal m C ∧ τ • w = w ∧ (m : 𝓞 L) ^ k ∣ w - 1 ∧ (∏ i ∈ Finset.range p, τ ^ i • I) ^ t * Ideal.span {w} = C.map (algebraMap _ _)
def CyclotomicKernelTransferProperty : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => Tq p (CyclotomicKernel p K M)
def OpenToClosedTransfer : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ W : Subgroup G, Tq p W → ∀ T ≤ W, ClosedTransferInjective p T ∧ IndexPCharacterCondition p T
def W1 : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ T T' : Subgroup G, IsClosed (T' : Set G) → T' ≤ T → ¬ p ∣ T'.relIndex T → ∀ R ≤ T', ∀ ξ l : G → B.PadicQuotientModule p, IsClosed (T : Set G) → (R.subgroupOf T).Normal → IsConjugationInvariantOn T R ξ → IsSmoothCharacterOn T' l → VanishesOnSubgroup R (l - ξ) → ∃ l', IsSmoothCharacterOn T l' ∧ VanishesOnSubgroup R (l' - ξ)
def WeakExtensionOfTransfer : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ W : Subgroup G, (∀ T ≤ W, IndexPCharacterCondition p T) → WeakExtensionProperty p W
def ClassesAreNorms : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ (E : IntermediateField K N) [NumberField E] (w : Ideal (𝓞 N)), IsPlaceOver₃ m w → E.fixingSubgroup ⊔ MulAction.stabilizer _ w = ⊤ → ContainsInertiaOutside m E.fixingSubgroup →
  ∀ I, IsNonzeroCoprimeIdeal m I → ∃ (t : ℕ) (J : Ideal (𝓞 E)) (ν : 𝓞 K), ¬ p ∣ t ∧ IsNonzeroCoprimeIdeal m J ∧ IsPrimeToPart m ν (I ^ t * Ideal.relNorm _ J)
def TransferLayers : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => ∀ (T : Subgroup (M ≃ₐ[K] M)) (V : OpenSubgroup (M ≃ₐ[K] M)), IsClosed (T : Set (M ≃ₐ[K] M)) → (CyclotomicKernel p K M).relIndex T = 0 → T ⊓ CyclotomicKernel p K M ≤ V →
  ∃ (U U' : OpenSubgroup (M ≃ₐ[K] M)) (x : Ideal (𝓞 M)), U ≤ V ∧ T ⊓ CyclotomicKernel p K M ≤ U' ∧ IsClosedNormalPair U.toSubgroup U'.toSubgroup ∧ U'.toSubgroup.relIndex U.toSubgroup = p ∧ U.toSubgroup ≤ RootsOfUnityFixer₂ p K M ∧ IsPlaceOver₃ p x ∧
    ¬ U.toSubgroup ⊓ T ≤ U' ∧ ¬ U.toSubgroup ⊓ MulAction.stabilizer _ x ≤ U'
def NoFiniteSubmoduleInfiniteIndex : Prop := AA fun p _ _ K M _ _ _ _ _ _ _ => ∀ T : Subgroup (M ≃ₐ[K] M), IsClosed (T : Set (M ≃ₐ[K] M)) → (CyclotomicKernel p K M).relIndex T = 0 → NoFiniteSubmodule p T (T ⊓ CyclotomicKernel p K M) ⊥
def PrimeToPIndexAscent : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ W W' : Subgroup G, W.Normal → W'.Normal → IsClosedNormalPair W W' → ¬ p ∣ W'.relIndex W → ClosedSubgroupConditions p W' → ClosedSubgroupConditions p W
def ContinuousHomTransferClaim : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [Pf G'] (π : G →ₜ* G') (θ : G →ₜ* Multiplicative ℤ_[p]), Function.Surjective π → ContinuousCharactersModN p π.toMonoidHom.ker = {1} → ClosedSubgroupConditions p θ.toMonoidHom.ker →
  ∃ θ' : G' →ₜ* Multiplicative ℤ_[p], ClosedSubgroupConditions p θ'.toMonoidHom.ker
def GaloisQuotientStatement : Prop := ForallNumberFieldClosures fun p m _ K N _ _ _ _ => ∀ M U : IntermediateField K N, IsGalois K M → IsPClosedUnramifiedOutside p m M → U = NumberFieldCase₂.MaxUnramifiedOutside {v | (m : 𝓞 K) ∈ v} ⊥ → ∃ π : (U ≃ₐ[K] U) →ₜ* (M ≃ₐ[K] M), Function.Surjective π ∧ ContinuousCharactersModN p π.toMonoidHom.ker = {1}
def InfinitelyManySmoothCharacters : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ T T' : Subgroup G, IsClosedNormalPair T T' → T'.relIndex T = p → ClosedTransferInjective p T → {f : T → B.PadicQuotientModule p | ∃ l, IsSmoothCharacterOn T l ∧ f = fun x : T => l x}.Infinite
def LA : Prop := ∀ (p n s : ℕ) [Fact p.Prime] (A : Submodule (PowerSeries ℤ_[p]) (Fin n → PowerSeries ℤ_[p])) (k : Fin s → A), (∀ v, p • v ∈ A → (PowerSeries.X : PowerSeries ℤ_[p]) • v ∈ A → v ∈ A) →
  (∀ (c : Fin s → ℤ_[p]) (a : A), ∑ i, c i • k i = (PowerSeries.X : PowerSeries ℤ_[p]) • a → ∀ i, (p : ℤ_[p]) ∣ c i) → s ≤ n
def LinearEndomorphismBound : Prop := ∀ (p n : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] (T : D →+ D) (e : D →+ Fin n → B.PadicQuotientModule p) (A : AddSubgroup D), (∀ v, (∃ k, T^[k] v = 0) ∧ ((∀ k, e (T^[k] v) = 0) → v = 0) ∧ p • v ∈ A ∧ T v ∈ A) →
  (∀ v ∈ A, ∃ a ∈ A, ∃ b ∈ A, v = p • a + T b) → ENat.card (D ⧸ A) ≤ p ^ n
def ForallPresentations (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F], Subgroup F → ℕ → Prop) : Prop :=
  ForallProfiniteGroupsPrime fun p _ F _ _ _ => ∀ (R : Subgroup F) (d : ℕ) (x : Fin (d + 1) → F), IsProPGroup₂ p F → (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ → IsClosedNormalPair ⊤ R → T p F R d
def NormalGeneratorBound : Prop := ForallPresentations fun p _ F _ _ _ R d => (InvariantCharactersOrderP p R).encard ≤ p ^ d → ∃ r : Fin d → F, R = (Subgroup.normalClosure (Set.range r)).topologicalClosure
def KernelGeneration₂ : Prop := ForallPresentations fun p _ F _ _ _ _ d => ∀ θ : F →ₜ* Multiplicative ℤ_[p], θ ≠ 1 → ∃ (h : F) (y : Fin d → F), θ.toMonoidHom.ker = (Subgroup.closure (Set.range fun i : ℕ × Fin d => (h ^ i.1)⁻¹ * y i.2 * h ^ i.1)).topologicalClosure ∧
  (θ.toMonoidHom.ker ⊔ Subgroup.zpowers h).topologicalClosure = ⊤
def RelationBoundKernelCase : Prop := ForallPresentations fun p _ F _ _ _ R d => ∀ θ : F →ₜ* Multiplicative ℤ_[p], θ ≠ 1 → R ≤ θ.toMonoidHom.ker → InvariantCharactersExtend p θ.toMonoidHom.ker R → NoFiniteSubmodule p ⊤ θ.toMonoidHom.ker R → (InvariantCharactersOrderP p R).encard ≤ p ^ d
def RelationBoundInfiniteCase : Prop := ForallPresentations fun p _ F _ _ _ R d => InvariantCharactersExtend p ⊤ R → {l : F → B.PadicQuotientModule p | IsSmoothCharacterOn ⊤ l ∧ VanishesOnSubgroup R l}.Infinite → (InvariantCharactersOrderP p R).encard ≤ p ^ d
def DeficiencyOneOfConditions : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ θ : G →ₜ* Multiplicative ℤ_[p], ClosedSubgroupConditions p θ.toMonoidHom.ker → HasDeficiencyOneSubgroups p G
def TransferCharacterImplications : Prop := TorsionEmbeddingZMod → ExtensionAndConjugateSums ∧ (LA → LinearEndomorphismBound) ∧ (ExtensionAndConjugateSums → (N3 → CyclotomicKernelTransferProperty) ∧ OpenToClosedTransfer ∧ W1 ∧ (W1 → WeakExtensionOfTransfer ∧ PrimeToPIndexAscent) ∧ (ClassesAreNorms → TransferLayers → NoFiniteSubmoduleInfiniteIndex) ∧ ContinuousHomTransferClaim ∧ InfinitelyManySmoothCharacters ∧ NormalGeneratorBound ∧ (LinearEndomorphismBound → KernelGeneration₂ → RelationBoundKernelCase) ∧ RelationBoundInfiniteCase ∧ (InfinitelyManySmoothCharacters → NormalGeneratorBound → RelationBoundKernelCase → RelationBoundInfiniteCase → DeficiencyOneOfConditions) ∧ (CyclotomicKernelTransferProperty → OpenToClosedTransfer → WeakExtensionOfTransfer → NoFiniteSubmoduleInfiniteIndex → PrimeToPIndexAscent → ContinuousHomTransferClaim → GaloisQuotientStatement → DeficiencyOneOfConditions → FewerRelationsThanGenerators))
end ProPGrothendieck.RestrictedRamification.H
