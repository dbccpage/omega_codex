import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.MaximalUnramifiedOutside
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.ZetaQuotientStatements

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable (p m m' : ℕ) {K M L M' : Type} [Field K] [Field M] [Algebra K M] [Field L] [Field M'] [Algebra L M'] (σ : (M' ≃ₐ[L] M') ≃ₜ* (M ≃ₐ[K] M))
def LocalDegreePowerBelow (F : IntermediateField K M) (x : Ideal (𝓞 M)) : ℕ := Nat.card (𝓞 F ⧸ (Ideal.span {(p : 𝓞 F)} ⊔ x.comap (algebraMap (𝓞 F) _) ^ Module.finrank ℤ (𝓞 F)))
abbrev ClassGroupModPrimesOver (F : Type) [Field F] [NumberField F] : Type := ClassGroup (𝓞 F) ⧸ Subgroup.closure (ClassGroup.mk0 '' {I | IsPlaceOver₃ m I.1})
def ForallCorrespondingLayers (T : ∀ (F : IntermediateField K M) (F' : IntermediateField L M') [NumberField F] [NumberField F'], Prop) : Prop :=
  ∀ (F : IntermediateField K M) (F' : IntermediateField L M') [NumberField F] [NumberField F'], (∀ g, σ g ∈ F.fixingSubgroup ↔ g ∈ F'.fixingSubgroup) → T F F'
def SameSignatureAndLocalDegrees : Prop := ForallCorrespondingLayers σ fun F F' _ _ => InfinitePlace.nrRealPlaces F = InfinitePlace.nrRealPlaces F' ∧ InfinitePlace.nrComplexPlaces F = InfinitePlace.nrComplexPlaces F' ∧
  ∀ x y, IsPlaceOver₃ m x → IsPlaceOver₃ m' y → (∀ g, σ g • x = x ↔ g • y = y) → LocalDegreePowerBelow p F x = LocalDegreePowerBelow p F' y
end
def LocalDegreeComparison : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => AA fun q m' _ L M' _ _ _ _ _ _ _ => q = p → (∀ x : Ideal (𝓞 M), IsPlaceOver₃ m x → IsPlaceWithInfiniteOrbit m K x) → (∀ y : Ideal (𝓞 M'), IsPlaceOver₃ m' y → IsPlaceWithInfiniteOrbit m' L y) →
  ∀ σ : (M' ≃ₐ[L] M') ≃ₜ* (M ≃ₐ[K] M), SameSignatureAndLocalDegrees p m m' σ
def RestrictedRamificationDegrees : Prop := ForallUnramifiedSubfields fun p m _ K _ _ _ _ M => ForallUnramifiedSubfields fun q m' _ L _ _ _ _ M' => q = p → ∀ σ : (M' ≃ₐ[L] M') ≃ₜ* (M ≃ₐ[K] M), SameSignatureAndLocalDegrees p m m' σ ∧ (Nonempty (K ≃+* ℚ) → Nonempty (L ≃+* ℚ)) ∧
  ForallCorrespondingLayers σ fun F F' _ _ => IsTotallyComplex F → Nonempty (ClassGroupModPrimesOver m F ≃* ClassGroupModPrimesOver m' F')
def CocycleDimensionFormula : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ (F : IntermediateField K M) [NumberField F],
  Module.finrank ℚ_[p] (ContinuousTwistedCocycles₂ (cy p K M) F.fixingSubgroup) = {v : Ideal (𝓞 F) | IsPlaceOver₃ m v}.ncard + Fintype.card (InfinitePlace F)
def DL : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ (F E : IntermediateField K M) [NumberField E] (x : Ideal (𝓞 M)), F ≤ E → IsPlaceWithInfiniteOrbit m K x → (∃ ζ : E, IsPrimitiveRoot ζ p) →
  (ContinuousCharactersModN p ↥(E.fixingSubgroup ⊓ stabilizer (M ≃ₐ[K] M) x)).encard = p ^ 2 * LocalDegreePowerBelow p F x ^ E.fixingSubgroup.relIndex (F.fixingSubgroup ⊓ stabilizer _ x)
def ClassFieldExistence : Prop := ∀ (K N : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field N] [Algebra K N] [IsAlgClosure K N], ∃ a : (N ≃ₐ[K] N) →* ClassGroup (𝓞 K), Function.Surjective a ∧ IsOpen (a.ker : Set (N ≃ₐ[K] N)) ∧
  (∀ g (q : Ideal (𝓞 N)) I, q.IsMaximal → IsFrobeniusElementAt g q → I.1 = q.comap (algebraMap _ _) → a g = ClassGroup.mk0 I) ∧
  ∀ V : Subgroup (N ≃ₐ[K] N), IsOpen (V : Set (N ≃ₐ[K] N)) → commutator _ ≤ V → (∀ q : Ideal (𝓞 N), q.IsMaximal → q.inertia _ ≤ V) → a.ker ≤ V
def OfD : Prop := (KummerRootsAndCocycles → CocycleDimensionFormula) ∧ (CompletionsNoCyclicDegreeP → LocalPowersAndCharacters → DL) ∧ (NumberFieldCase₂.H.TotallyComplexCharacterExistence → ClassFieldExistence) ∧ (IsoPreservesDecompositionGroups → CocycleDimensionFormula → DL → LocalDegreeComparison) ∧ (MaximalUnramifiedComparison → LocalDegreeComparison → ClassFieldExistence → RestrictedRamificationDegrees)
end ProPGrothendieck.RestrictedRamification.B
