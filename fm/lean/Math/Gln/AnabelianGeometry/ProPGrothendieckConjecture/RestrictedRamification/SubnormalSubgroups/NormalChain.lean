import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.SubnormalSubgroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.FixingSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.ConjugationByAutomorphism

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.G
open NumberField Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.NumberFieldCase₂ Module
open scoped Pointwise
section
variable {G R : Type} [Group G] [AddCommGroup R] (U B B' : Subgroup G) (φ : G → R)
def NormalChainBelow (O : Subgroup G) : ℕ → Subgroup G → Prop
  | 0, A => A = O
  | k + 1, A => ∃ C, NormalChainBelow O k C ∧ A ≤ C ∧ (A.subgroupOf C).Normal
def IsAdditiveOn₂ : Prop := ∀ x ∈ U, ∀ y ∈ U, φ (x * y) = φ x + φ y
def VanishesOnSubgroup : Prop := ∀ x ∈ U, φ x = 0
def cj (t : G) : G → R := fun x => φ (t⁻¹ * x * t)
def tr : G → R := ∑ᶠ q ∈ ((↑) '' (B : Set G) : Set (G ⧸ U)), cj φ q.out
def TranslateSumZeroFunctions : Submodule ℚ (G ⧸ U → ℚ) := ⨅ g : G, LinearMap.ker (∑ᶠ q ∈ ((↑) '' (B : Set G) : Set (G ⧸ U)), LinearMap.proj (g • q) : (G ⧸ U → ℚ) →ₗ[ℚ] ℚ)
def sh : ℚ := 1 - 1 / U.relIndex B - 1 / U.relIndex B'
variable (p : ℕ) [Fact p.Prime] [TopologicalSpace G]
def VanishesOnOpenSubgroup : Prop := ∃ V : OpenSubgroup G, VanishesOnSubgroup V.toSubgroup φ
def HasTraceZeroCharacters (m : ℕ) : Prop := ∃ (n : ℕ) (z : Fin n → G → ℂ_[p]), (∀ i, IsFiniteRankAdditiveMap U (z i) ∧ VanishesOnSubgroup U (tr U B (z i)) ∧ VanishesOnSubgroup U (tr U B' (z i))) ∧ LinearIndependent ℂ_[p] (fun i (x : U) => z i x) ∧ m * sh U B B' ≤ 2 * n
variable (G) in
def HasTraceZeroCharactersEventually : Prop := Infinite G ∧ ∃ V : OpenNormalSubgroup G, ∀ U ≤ V, ∀ B B', HasTraceZeroCharacters U.toSubgroup B B' p U.toSubgroup.index
def Kw (q : ℕ) (W : Subgroup G) : Prop := ∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ W → ∃ (r : ℕ) (κ : (Fin r → ZMod q) →+ G → ZMod q), U.toSubgroup.index ≤ 2 * r ∧
  (∀ u, IsAdditiveOn₂ U.toSubgroup (κ u) ∧ VanishesOnOpenSubgroup (κ u) ∧ (VanishesOnSubgroup U.toSubgroup (κ u) → u = 0) ∧ ∀ t ∈ W, ∃ u', VanishesOnSubgroup U.toSubgroup (κ u' - cj (κ u) t)) ∧
    ∀ B ≤ W, (Set.range fun u (x : U) => tr U.toSubgroup B (κ u) x).ncard ^ U.toSubgroup.relIndex B ≤ q ^ r
def IsOpenAboveCommutator (W : Subgroup G) : Prop := IsOpen (W : Set G) ∧ commutator G ≤ W ∧ ∀ (O : OpenSubgroup G), ∀ t ∈ Subgroup.centralizer (O : Set G), IsOfFinOrder t → t ∈ W
variable (G) in
def HasKummerSubgroupsAllPowers : Prop := Infinite G ∧ ∀ j ≥ 2, ∃ W : Subgroup G, IsOpenAboveCommutator W ∧ Kw (p ^ j) W
end
def NN : Prop := ∀ (G R : Type) [Group G] [AddCommGroup R] (U B : Subgroup G) [U.Normal] [U.FiniteIndex] (φ : G → R), IsAdditiveOn₂ U φ →
  (∀ O k A, NormalChainBelow O k A → U ≤ O → B ≤ A → VanishesOnSubgroup (A ⊓ U) φ → VanishesOnSubgroup U (U.relIndex B ^ (k + 1) • φ - U.relIndex B ^ k • tr U B φ)) ∧
  ((∀ t ∈ B, VanishesOnSubgroup U (cj φ t - φ)) → VanishesOnSubgroup U (U.relIndex B • φ - tr U B φ)) ∧ (∀ ψ, tr U B (φ - ψ) = tr U B φ - tr U B ψ ∧ (VanishesOnSubgroup U ψ → VanishesOnSubgroup U (tr U B ψ))) ∧ ∀ t, IsAdditiveOn₂ U (cj φ t) ∧ (VanishesOnSubgroup U (cj φ t - φ) → ∀ s ∈ Subgroup.zpowers t, VanishesOnSubgroup U (cj φ s - φ)) ∧
    (t ∈ Subgroup.centralizer (B : Set G) → VanishesOnSubgroup U (tr U B (cj φ t) - cj (tr U B φ) t))
def SubnormalIffNormalChain : Prop := ForallPrimeTopologicalGroups fun _ _ G _ _ _ => ∀ A : Subgroup G, (IsSubnormalInOpen A ↔ ∃ (O : OpenSubgroup G) (k : ℕ), NormalChainBelow O.toSubgroup k A) ∧ (IsSubnormalInOpen A → IsSubnormalInOpen A.topologicalClosure ∧ (∀ B, IsSubnormalInOpen B → IsSubnormalInOpen (A ⊓ B)) ∧ ∀ B ≤ A, (B.subgroupOf A).Normal → IsSubnormalInOpen B)
def SylowToGroup : Prop := ForallPrimeTopologicalGroups fun p _ G _ _ _ => ∀ (H A : Subgroup G) (U : OpenNormalSubgroup G), IsPrimeToPIndex p H A →
  (∀ j (φ : G → ZMod (p ^ j)), IsAdditiveOn₂ U.toSubgroup φ → VanishesOnOpenSubgroup φ → VanishesOnSubgroup (H ⊓ U.toSubgroup) φ → VanishesOnSubgroup (A ⊓ U.toSubgroup) φ) ∧ ∀ φ : G → ℂ_[p], IsFiniteRankAdditiveMap U.toSubgroup φ → VanishesOnSubgroup (H ⊓ U.toSubgroup) φ → VanishesOnSubgroup (A ⊓ U.toSubgroup) φ
def GeneratorsIndexGrowth : Prop := ForallPrimeTopologicalGroups fun _ _ G _ _ _ => ∀ H : Subgroup G, (IsClosedFinitelyGenerated H → ∃ d, ∀ U : OpenSubgroup G, ∃ t : Finset G, t.card ≤ d * U.toSubgroup.relIndex H ∧ H ⊓ U.toSubgroup = (Subgroup.closure (t : Set G)).topologicalClosure) ∧
  (IsClosed (H : Set G) → ∀ (V : OpenNormalSubgroup G) n, (∀ U ≤ V, U.toSubgroup.index ≤ n * U.toSubgroup.relIndex H) → IsOpen (H : Set G)) ∧
  ∀ n : ℕ, n ≤ ENat.card H → ∃ V : OpenNormalSubgroup G, ∀ U ≤ V, n ≤ U.toSubgroup.relIndex H
def SubnormalRigidOfTraceZero : Prop := ForallPrimeTopologicalGroups fun p _ G _ _ _ => HasTraceZeroCharactersEventually G p → IsSubnormalRigid p G
def OddPartCount : Prop := ∀ (G : Type) [Group G] (U L B B' : Subgroup G) [Fintype (G ⧸ U)] (c : G), L ≤ Subgroup.normalizer (U : Set G) → B ≤ L → B' ≤ L → c * c = 1 → (∃ y : G ⧸ U, c • y ≠ y) →
  IsStableUnderSet (qt U) ⊤ (TranslateSumZeroFunctions U B ⊓ TranslateSumZeroFunctions U B') ∧ U.relIndex L * sh U B B' + 2 * fx (qt U) {c} (TranslateSumZeroFunctions U B ⊓ TranslateSumZeroFunctions U B') ≤ 2 * finrank ℚ ↥(TranslateSumZeroFunctions U B ⊓ TranslateSumZeroFunctions U B') ∧ fx (qt U) {c} (⊤ : Submodule ℚ _) < Fintype.card (G ⧸ U)
def FamiliesAreCharacters : Prop := ForallWeightData fun p _ Ω _ _ Φ => ∀ (U : Subgroup (RatGaloisGroup Ω)) [Fintype (RatGaloisGroup Ω ⧸ U)] (T : Submodule ℚ (RatGaloisGroup Ω ⧸ U → ℚ)), IsOpen (U : Set (RatGaloisGroup Ω)) → IsStableUnderSet (qt U) ⊤ T → ∃ (z : Fin (finrank ℂ_[p] (Φ.H (qt U) T)) → RatGaloisGroup Ω → ℂ_[p]) (V : OpenSubgroup (RatGaloisGroup Ω)),
  (∀ i, IsFiniteRankAdditiveMap U (z i) ∧ ∀ x ∈ V, (fun y => cj (z i) y.out x) ∈ bc (p := p) T) ∧ LinearIndependent ℂ_[p] fun i (x : U) => z i x
def NormalizerOpenSubgroupClaim : Prop := ForallWeightData fun p _ Ω _ _ Φ => ∀ U L : Subgroup (RatGaloisGroup Ω), IsOpen (U : Set (RatGaloisGroup Ω)) → L ≤ Subgroup.normalizer (U : Set (RatGaloisGroup Ω)) → (∃ g, g⁻¹ * Φ.c * g ∉ U) →
  (∃ z : RatGaloisGroup Ω → ℂ_[p], IsFiniteRankAdditiveMap U z ∧ ¬ VanishesOnSubgroup U z) ∧ ∀ B ≤ L, ∀ B' ≤ L, HasTraceZeroCharacters U B B' p (U.relIndex L)
def FieldGroupTranslation : Prop := ForallFixingSubgroups fun p _ Ω _ _ _ _ _ _ _ _ M _ H _ => (PadicCharacterCondition p M → ∀ (U : Subgroup (RatGaloisGroup Ω)) (z : RatGaloisGroup Ω → ℂ_[p]), IsFiniteRankAdditiveMap U z → H ≤ U → VanishesOnSubgroup H z) ∧ (IsNotTotallyReal M → ∀ c : RatGaloisGroup Ω, IsComplexConjugationMap c → ∃ g, g⁻¹ * c * g ∉ H)
def TraceZeroCharactersExist : Prop := ForallPrimeNumberFieldPairs fun p _ K N _ _ _ _ => ∀ M : IntermediateField K N, IsGalois K M → p ≠ 2 → IsNotTotallyReal M → PadicCharacterCondition p M → HasTraceZeroCharactersEventually (M ≃ₐ[K] M) p
def FewMultiplesAmongTraces : Prop := ∀ (p j r h e k : ℕ) (Y : Type) [AddCommGroup Y] (κ τ : (Fin r → ZMod (p ^ j)) →+ Y), p.Prime → ¬ p ^ (e + 1) ∣ h → Function.Injective κ →
  {u | h ^ (k + 1) • κ u = h ^ k • τ u}.ncard ≤ p ^ (e * (k + 1) * r) * (Set.range τ).ncard
def PrimeRelIndexElementExists : Prop := ∀ (G : Type) [Group G] (U A : Subgroup G) [U.Normal], (2 ≤ U.relIndex A → ∃ t ∈ A, (U.relIndex (Subgroup.zpowers t)).Prime) ∧ (3 ≤ U.relIndex A → ∃ B ≤ A, 3 ≤ U.relIndex B ∧ ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ U.relIndex B)
def ForallSubgroupPairs (T : ∀ (_ : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], Subgroup G → Subgroup G → Prop) : Prop :=
  ForallPrimeTopologicalGroups fun p _ G _ _ _ => ∀ (W A : Subgroup G) (O : OpenSubgroup G) (k : ℕ), IsOpen (W : Set G) → Kw (p ^ (12 * k + 19)) W → NormalChainBelow O.toSubgroup k A → T p G W A
def J1 : Prop := ForallSubgroupPairs fun p G _ _ _ W A => A ⊓ W ≠ ⊥ → ∀ H, IsClosedFinitelyGenerated H → IsPrimeToPIndex p H A → IsOpen (H : Set G)
def J2 : Prop := ForallSubgroupPairs fun _ G _ _ _ W A => Infinite A → Subgroup.centralizer (A : Set G) ⊓ W = ⊥
def SubnormalRigidOfKummer : Prop := ForallPrimeTopologicalGroups fun p _ G _ _ _ => HasKummerSubgroupsAllPowers G p → IsSubnormalRigid p G
section
variable (q : ℕ) {K M : Type} [Field K] [Field M] [Algebra K M]
def ac (g : M ≃ₐ[K] M) : (𝓞 M)ˣ →* (𝓞 M)ˣ := Units.map (MulDistribMulAction.toMonoidHom (𝓞 M) g)
def FixedUnits (U : Subgroup (M ≃ₐ[K] M)) : Subgroup (𝓞 M)ˣ := ⨅ g ∈ U, (ac g).eqLocus (.id _)
variable (K M) in
def RootsOfUnityFixer₂ : Subgroup (M ≃ₐ[K] M) := ⨅ z ∈ {z : M | z ^ q = 1}, MulAction.stabilizer _ z
end
def ForallUnitClosedExtensions (T : ∀ (_ _ : ℕ) (K M : Type) [Field K] [NumberField K] [Field M] [Algebra K M], Prop) : Prop :=
  ∀ (p j : ℕ) (K M : Type) [Field K] [NumberField K] [Field M] [Algebra K M] [IsGalois K M], p.Prime → 2 ≤ j → UnitsArePthPowers p M → T p (p ^ j) K M
def UnitClosedExtensionProperties : Prop := ForallUnitClosedExtensions fun _ q K M _ _ _ _ => Infinite (M ≃ₐ[K] M) ∧ (∃ ζ : M, IsPrimitiveRoot ζ q) ∧ (∀ u : (𝓞 M)ˣ, ∃ v, v ^ q = u) ∧ IsOpen (RootsOfUnityFixer₂ q K M : Set (M ≃ₐ[K] M)) ∧ commutator _ ≤ RootsOfUnityFixer₂ q K M
def UnitsModuloPowers : Prop := ∀ (q : ℕ) (F : Type) [Field F] [NumberField F], (3 ≤ finrank ℚ F → ∃ π : (𝓞 F)ˣ →* Multiplicative ℤ, Function.Surjective π) ∧ (3 ≤ q → (∃ ζ : F, IsPrimitiveRoot ζ q) →
  ∃ (r : ℕ) (π : (𝓞 F)ˣ →* Multiplicative (Fin r → ZMod q)), 2 * r = finrank ℚ F ∧ Function.Surjective π ∧ π.ker = (powMonoidHom q).range)
def FixedUnitsModuloPowers : Prop := ForallUnitClosedExtensions fun _ q K M _ _ _ _ => ∀ U : Subgroup (M ≃ₐ[K] M), IsOpen (U : Set (M ≃ₐ[K] M)) → (3 ≤ U.index → ∃ π : FixedUnits U →* Multiplicative ℤ, Function.Surjective π) ∧ (U ≤ RootsOfUnityFixer₂ q K M →
  ∃ (r : ℕ) (π : FixedUnits U →* Multiplicative (Fin r → ZMod q)), 2 * r = U.index * finrank ℚ K ∧ Function.Surjective π ∧ π.ker = (powMonoidHom q).range)
def KummerCharactersOfUnits : Prop := ForallUnitClosedExtensions fun _ q K M _ _ _ _ => ∀ U ≤ RootsOfUnityFixer₂ q K M, U.Normal → ∃ k : Additive (FixedUnits U) →+ (M ≃ₐ[K] M) → ZMod q, ∀ u : FixedUnits U, IsAdditiveOn₂ U (k (.ofMul u)) ∧ VanishesOnOpenSubgroup (k (.ofMul u)) ∧ (VanishesOnSubgroup U (k (.ofMul u)) → ∃ v, v ^ q = u) ∧
  ∀ t, ∃ u' : FixedUnits U, u'.1 = ac t u.1 ∧ ∀ c : ℕ, (∀ z : M, z ^ q = 1 → t z = z ^ c) → VanishesOnSubgroup U (k (.ofMul u') - c • cj (k (.ofMul u)) t)
def RootsFixerAboveCommutator : Prop := ForallUnitClosedExtensions fun _ q K M _ _ _ _ => IsOpenAboveCommutator (RootsOfUnityFixer₂ q K M)
def RootsFixerKummerProperty : Prop := ForallUnitClosedExtensions fun _ q K M _ _ _ _ => Kw q (RootsOfUnityFixer₂ q K M)
def UnramifiedUnitsArePthPowers : Prop := ForallPrimeNumberFieldPairs fun p _ K N _ _ _ _ => ∀ S : Set (Ideal (𝓞 K)), ContainsPrimesAboveP p S → UnitsArePthPowers p (MaxUnramifiedOutside S (⊥ : IntermediateField K N)) ∧ UnitsArePthPowers p (SolublePart (MaxUnramifiedOutside S (⊥ : IntermediateField K N)))
def FiniteLayerExtensionClaim : Prop := ForallPrimeNumberFieldPairs fun p _ K N _ _ _ _ => ∀ S : Set (Ideal (𝓞 K)), ContainsPrimesAboveP p S → ∀ E M : IntermediateField K N, FiniteDimensional K E → IsGalois K E → M = PPartOver p E (MaxUnramifiedOutside S E) →
  IsGalois K M ∧ PadicCharacterCondition p M ∧ (IsNotTotallyReal E → IsNotTotallyReal M) ∧ (p = 2 → UnitsArePthPowers p M)
def SubnormalImplications : Prop := (NN → SubnormalIffNormalChain → SylowToGroup → GeneratorsIndexGrowth → SubnormalRigidOfTraceZero ∧ (FewMultiplesAmongTraces → PrimeRelIndexElementExists → J1 ∧ J2) ∧ (J1 → J2 → SubnormalRigidOfKummer) ∧ C2 ∧ (C2 → C1 ∧ C3 ∧ C4)) ∧ (AnnihilatorLinearAlgebra → HS → OpenKernelAndEquivariantMaps → NumberFieldCase₂.GaloisSubgroupFunctionStatement → FamiliesAreCharacters) ∧ (CharacterFamilyRankBound → OddPartCount → FamiliesAreCharacters → NormalizerOpenSubgroupClaim) ∧ (T0 → FieldGroupTranslation) ∧ (WeightDataExists → T0 → FieldGroupTranslation → NormalizerOpenSubgroupClaim → TraceZeroCharactersExist) ∧
  (UnitClosedExtensionProperties → KummerCharactersOfUnits ∧ (UnitsModuloPowers → FixedUnitsModuloPowers) ∧ (FixedUnitsModuloPowers → KummerCharactersOfUnits → (GeneratorsIndexGrowth → RootsFixerAboveCommutator) ∧ (NN → RootsFixerKummerProperty)))
theorem subnormalRigidityCriterion_of_lemmas (jz : SubnormalRigidOfTraceZero) (rz : TraceZeroCharactersExist) (ju : SubnormalRigidOfKummer) (ka : UnitClosedExtensionProperties) (kb : RootsFixerAboveCommutator) (kw : RootsFixerKummerProperty) : SubnormalRigidityCriterion := by
  intro p _ K N _ _ _ _ _ M g h
  have : Pf (M ≃ₐ[K] M) := {}
  exact h.elim (fun h => jz p _ (rz p K N M g h.1 h.2.1 h.2.2)) fun h => ju p _ ⟨(ka p 2 K M Fact.out le_rfl h).1, fun j a => ⟨_, kb p j K M Fact.out a h, kw p j K M Fact.out a h⟩⟩
theorem restrictedRamificationRigidity_of_lemmas (el : SubnormalRigidityCriterion) (mu : UnramifiedUnitsArePthPowers) (mp : FiniteLayerExtensionClaim) : RestrictedRamificationRigidity := by
  intro p _ K N _ _ _ _ _ S s M h
  have := isGalois_Ur S (⊥ : IntermediateField K N)
  rcases h with rfl | rfl | ⟨E, a, b, c, h⟩
  · exact ⟨this, el p K N _ this (.inr (mu p K N S s).1)⟩
  · exact ⟨isGalois_So _, el p K N _ (isGalois_So _) (.inr (mu p K N S s).2)⟩
  · obtain ⟨g, z, n, u⟩ := mp p K N S s E M a b h
    exact ⟨g, el p K N M g ((em (p = 2)).elim (fun e => .inr (u e)) fun e => .inl ⟨e, n (c.resolve_left e), z⟩)⟩
end ProPGrothendieck.RestrictedRamification.G
