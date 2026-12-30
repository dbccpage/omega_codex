import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.G
open NumberField Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.NumberFieldCase₂
open scoped Pointwise
section
variable (p : ℕ) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H A : Subgroup G)
def IsSubnormalInOpen : Prop := ∃ U : OpenSubgroup G, A ≤ U ∧ (A.subgroupOf U).IsSubnormal
def IsClosedFinitelyGenerated : Prop := ∃ s : Finset G, H = (Subgroup.closure (s : Set G)).topologicalClosure
def IsPrimeToPIndex : Prop := ∀ V : OpenNormalSubgroup G, ¬ p ∣ (H ⊔ V.toSubgroup).relIndex (A ⊔ V.toSubgroup)
variable (G) in
def IsSubnormalRigid : Prop := Infinite G ∧ ∀ A : Subgroup G, IsSubnormalInOpen A → A ≠ ⊥ → Subgroup.centralizer (A : Set G) = ⊥ ∧ ∀ H, IsClosedFinitelyGenerated H → IsPrimeToPIndex p H A → IsOpen (H : Set G)
end
def IsNotTotallyReal (M : Type) [Field M] : Prop := ∃ φ : M →+* ℂ, ¬ ComplexEmbedding.IsReal φ
def PadicCharacterCondition (p : ℕ) [Fact p.Prime] {K N : Type} [Field K] [Field N] [Algebra K N] (M : IntermediateField K N) : Prop := ∀ (U : OpenSubgroup (N ≃ₐ[K] N)) (z : U →* Multiplicative ℤ_[p]),
  Continuous z → M.fixingSubgroup ≤ U → ∀ g : U, g.1 ∈ M.fixingSubgroup → z g = 1
def UnitsArePthPowers (p : ℕ) (M : Type) [Field M] : Prop := (∃ ζ : M, IsPrimitiveRoot ζ p) ∧ ∀ u : (𝓞 M)ˣ, ∃ v, v ^ p = u
def ForallPrimeNumberFieldPairs (T : ∀ (p : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N], Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N], T p K N
def SubnormalRigidityCriterion : Prop := ForallPrimeNumberFieldPairs fun p _ K N _ _ _ _ => ∀ M : IntermediateField K N, IsGalois K M → (p ≠ 2 ∧ IsNotTotallyReal M ∧ PadicCharacterCondition p M) ∨ UnitsArePthPowers p M → IsSubnormalRigid p (M ≃ₐ[K] M)
def RestrictedRamificationRigidity : Prop := ForallPrimeNumberFieldPairs fun p _ K N _ _ _ _ => ∀ S : Set (Ideal (𝓞 K)), ContainsPrimesAboveP p S → ∀ M : IntermediateField K N,
  (M = MaxUnramifiedOutside S ⊥ ∨ M = SolublePart (MaxUnramifiedOutside S ⊥) ∨ ∃ E : IntermediateField K N, FiniteDimensional K E ∧ IsGalois K E ∧ (p = 2 ∨ IsNotTotallyReal E) ∧ M = PPartOver p E (MaxUnramifiedOutside S E)) → IsGalois K M ∧ IsSubnormalRigid p (M ≃ₐ[K] M)
def ForallPrimeTopologicalGroups (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [Pf G], T p G
def C1 : Prop := ForallPrimeTopologicalGroups fun p _ G _ _ _ => IsSubnormalRigid p G → (∀ A : Subgroup G, IsSubnormalInOpen A → IsClosedFinitelyGenerated A → A = ⊥ ∨ IsOpen (A : Set G)) ∧ ∀ U : OpenSubgroup G, IsSubnormalRigid p U.toSubgroup ∧ Subgroup.centralizer (U : Set G) = ⊥ ∧
  ∀ (A B : Type) [Group A] [Group B], Nonempty (U ≃* A × B) → Subsingleton A ∨ Subsingleton B
def C2 : Prop := ForallPrimeTopologicalGroups fun p _ G _ _ _ => IsSubnormalRigid p G → ∀ A : Subgroup G, IsSubnormalInOpen A → A ≠ ⊥ → Infinite A ∧ ¬ Group.IsSolvable A ∧ (∃ V : OpenNormalSubgroup G, p ∣ V.toSubgroup.relIndex A) ∧ ∀ B, IsSubnormalInOpen B → B ≠ ⊥ → A ⊓ B ≠ ⊥
def C3 : Prop := ForallPrimeTopologicalGroups fun p _ G _ _ _ => IsSubnormalRigid p G → ∀ (H : Subgroup G) (U : OpenSubgroup G), IsClosedFinitelyGenerated H → Infinite H → (∀ g ∈ U, (MulAut.conj g • H).relIndex H ≠ 0) → IsOpen (H : Set G)
def C4 : Prop := ForallPrimeTopologicalGroups fun p _ G _ _ _ => ∀ l : ℕ, l.Prime → l ≠ p → IsSubnormalRigid p G → IsSubnormalRigid l G → (∀ A : Subgroup G, IsSubnormalInOpen A → (∀ V : OpenNormalSubgroup G, Group.IsNilpotent (A.map (QuotientGroup.mk' V.toSubgroup))) → A = ⊥) ∧
  ⨅ (U : OpenSubgroup G) (_ : IsCoatom U.toSubgroup), U.toSubgroup = ⊥
end ProPGrothendieck.RestrictedRamification.G
