import Gln.AnabelianGeometry.HilbertianFields.Statement
set_option autoImplicit false
namespace HilbertianFields
open MulAction

def IsTiedToConjugates (G : Type) {E : Type} [Group G] [MulAction G E] (M : Set E) : Prop := ∃ S L : Finset E, (∀ y ∈ S, y ∈ M) ∧
  ∀ x ∈ M, ∀ a : G, (∀ y ∈ L, a • y = y) → (∀ c : G, (∃ y ∈ S, c • y ≠ y) → a • c • x = c • x) → a • x = x
def MovesSomePoint {G E : Type} [Group G] [MulAction G E] (B : Subgroup G) (M : Set E) : Prop := ∃ b ∈ B, ∃ x ∈ M, b • x ≠ x
def NormalizesSubgroup₃ {G : Type} [Group G] (B U : Subgroup G) : Prop := ∀ b ∈ B, ∀ u ∈ U, b * u * b⁻¹ ∈ U
def IsAbelianSimpleQuotient {G : Type} [Group G] (B U : Subgroup G) : Prop :=
  U ≤ B ∧ NormalizesSubgroup₃ B U ∧ (⁅B, B⁆ ≤ U ∨ ∀ W, U ≤ W → W ≤ B → NormalizesSubgroup₃ B W → W = U ∨ W = B)
def generalizedDerivedSubgroup {G : Type} [Group G] (B : Subgroup G) : Subgroup G := sInf {U | IsAbelianSimpleQuotient B U}
def closedGeneralizedDerivedSubgroup {G : Type} [Group G] [TopologicalSpace G] (B : Subgroup G) : Subgroup G := sInf {U | IsClosed (U : Set G) ∧ IsAbelianSimpleQuotient B U}
def AbelianSimpleLengthLE (n : ℕ) (G : Type) [Group G] : Prop := generalizedDerivedSubgroup^[n] (⊤ : Subgroup G) = ⊥
def torsionFixingSubgroup₃ (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] (m : ℕ) : Subgroup G :=
  fixingSubgroup G {P : A | m • P = 0}
def ActsByScalar₅ {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V) (g : G) : Prop :=
  ∃ c : k, ∀ v, ρ g v = c • v
def HasProperStableSubspace {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V) (B : Subgroup G) : Prop :=
  ∃ W : Submodule k V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g ∈ B, ∀ v ∈ W, ρ g v ∈ W
def FiniteLinearGroupsLengthLE (k : Type) [Field k] (n c : ℕ) : Prop := ∀ (G V : Type) [Group G] [Finite G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (ρ : Representation k G V), Function.Injective ρ → Module.finrank k V ≤ n → AbelianSimpleLengthLE c G

def TiedOfFiniteDeterminingSet : Prop := ∀ (G E : Type) [Group G] [MulAction G E] (M : Set E) (B : Subgroup G) [B.Normal] (S : Finset E),
  (∀ x : E, (orbit G x).Finite) → MovesSomePoint B M → (∀ y ∈ S, y ∈ M) → (∀ b ∈ B, (∀ y ∈ S, b • y = y) → ∀ x ∈ M, b • x = x) → IsTiedToConjugates G M
def TiedOfDiamondCommutation : Prop := ∀ (G E : Type) [Group G] [MulAction G E] (M : Set E) (B : Subgroup G) [B.Normal] (c : G),
  (∀ x : E, (orbit G x).Finite) → MovesSomePoint B M → (∃ x ∈ M, c • x ≠ x) →
  (∀ L : Set E, L.Finite → (∀ g : G, ∀ y ∈ L, g • y ∈ L) → ∀ x ∈ M, ∀ f ∈ B, (∀ y ∈ L, f • y = y) →
    ∃ w : G, (∀ y ∈ L, w • y = y) ∧ (f * (c * w)) • x = (c * w * f) • x) → IsTiedToConjugates G M
def AbelianSimpleQuotientComap : Prop := ∀ (G H : Type) [Group G] [Group H] (φ : G →* H) (B : Subgroup G) (B' U' : Subgroup H),
  B.map φ ≤ B' → NormalizesSubgroup₃ B' (B.map φ) → IsAbelianSimpleQuotient B' U' → IsAbelianSimpleQuotient B (B ⊓ U'.comap φ)
def SimultaneousLiftSimpleQuotients : Prop := ∀ (G : Type) [Group G] (B W : Subgroup G) (T : Set (Subgroup G)) (c : G), T.Finite → (∀ U ∈ T, IsAbelianSimpleQuotient B U) →
  W ≤ B → NormalizesSubgroup₃ B W → c ∈ B → ∃ w ∈ W, ∀ U ∈ T, ⁅B, B⁆ ≤ U ∨ W ≤ U ∨ c * w ∈ U
def GeneralizedDerivedSubgroupNormal : Prop := (∀ (G : Type) [Group G] (B : Subgroup G), generalizedDerivedSubgroup B ≤ B ∧ (B.Normal → (generalizedDerivedSubgroup B).Normal)) ∧
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (B : Subgroup G), IsClosed (B : Set G) →
    closedGeneralizedDerivedSubgroup B ≤ B ∧ IsClosed (closedGeneralizedDerivedSubgroup B : Set G) ∧ (B.Normal → (closedGeneralizedDerivedSubgroup B).Normal)
def TiedOfGeneralizedDerivedSeries : Prop := ∀ (G E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MulAction G E]
  (M : Set E) (B : Subgroup G) [B.Normal] (n : ℕ), (∀ x : E, IsOpen (stabilizer G x : Set G)) → IsClosed (B : Set G) →
  MovesSomePoint B M → ¬ MovesSomePoint (closedGeneralizedDerivedSubgroup^[n] B) M → IsTiedToConjugates G M
def GeneralizedDerivedSubgroupMap : Prop := ∀ (G H : Type) [Group G] [Finite G] [Group H] (φ : G →* H) (B : Subgroup G), generalizedDerivedSubgroup (B.map φ) ≤ (generalizedDerivedSubgroup B).map φ
def AbelianSimpleLengthQuotient : Prop := ∀ (G H : Type) [Group G] [Finite G] [Group H] (φ : G →* H) (n : ℕ), Function.Surjective φ → AbelianSimpleLengthLE n G → AbelianSimpleLengthLE n H
def AbelianSimpleLengthExtension : Prop := ∀ (G H : Type) [Group G] [Finite G] [Group H] (φ : G →* H) (m n : ℕ), φ.range.Normal → AbelianSimpleLengthLE m H → AbelianSimpleLengthLE n φ.ker →
  AbelianSimpleLengthLE (m + n) G
def AbelianSimpleLengthElementaryBounds : Prop := ∀ (G : Type) [Group G] [Finite G], (∀ m n, m ≤ n → AbelianSimpleLengthLE m G → AbelianSimpleLengthLE n G) ∧ AbelianSimpleLengthLE (Nat.card G) G ∧
  ((∀ a b : G, a * b = b * a) → AbelianSimpleLengthLE 1 G) ∧
  ∀ W : Subgroup G, W.Normal → (∀ U : Subgroup G, U.Normal → U ≤ W → U = ⊥ ∨ U = W) → AbelianSimpleLengthLE 1 W
def GeneralizedDerivedSeriesLeKernel : Prop := ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] (φ : G →* H) (n : ℕ),
  IsOpen (φ.ker : Set G) → AbelianSimpleLengthLE n φ.range → closedGeneralizedDerivedSubgroup^[n] (⊤ : Subgroup G) ≤ φ.ker
def FrattiniArgumentModuloCenter : Prop := ∀ (G : Type) [Group G] [Finite G], (∃ a b : G, a * b ≠ b * a) → ∃ G' A : Subgroup G, A ≤ G' ∧ NormalizesSubgroup₃ G' A ∧
  ¬ A ≤ Subgroup.center G ∧ ⁅A, A⁆ ≤ Subgroup.center G ∧ ∀ m, AbelianSimpleLengthLE m G' → AbelianSimpleLengthLE (m + 2) G
def BoundedIndexReducibleOfAbelianNormal : Prop := ∀ (k G V : Type) [Field k] [IsAlgClosed k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (ρ : Representation k G V) (C : Subgroup G) [C.Normal], (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) →
  (∃ a ∈ C, ¬ ActsByScalar₅ ρ a) → ∃ B : Subgroup G, B.Normal ∧ B.index ≤ (Module.finrank k V).factorial ∧ HasProperStableSubspace ρ B
def ScalarCommutatorsBoundedIndex : Prop := ∀ (k G V : Type) [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V) (A : Subgroup G) [A.Normal], Function.Injective ρ → (∀ a ∈ A, ∀ b ∈ A, ActsByScalar₅ ρ (a * b * a⁻¹ * b⁻¹)) →
  ∃ B : Subgroup G, B.Normal ∧ B.index ≤ (Module.finrank k V ^ 2).factorial ∧ A ≤ B ∧
    ∀ g ∈ B, ∀ y ∈ A, g * y * g⁻¹ * y = y * (g * y * g⁻¹)
def ReducibleLinearGroupLength : Prop := ∀ (k G V : Type) [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V) (n c : ℕ), FiniteLinearGroupsLengthLE k n c → Function.Injective ρ → Module.finrank k V ≤ n + 1 → HasProperStableSubspace ρ ⊤ →
  AbelianSimpleLengthLE (c + (c + 1)) G
def LinearGroupLengthAlgClosed : Prop := ∀ n, ∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k], FiniteLinearGroupsLengthLE k n c
def LinearGroupLengthBounded : Prop := ∀ n, ∃ c, ∀ (k : Type) [Field k], FiniteLinearGroupsLengthLE k n c
def DisjointPermutationsExponentAndCard : Prop := ∀ (Ω : Type) (p r : ℕ) (u₀ : Equiv.Perm Ω) (u : Fin r → Equiv.Perm Ω) (H : Subgroup (Equiv.Perm Ω)), p.Prime →
  orderOf u₀ = p → (∀ i, orderOf (u i) = p ∧ u₀.Disjoint (u i)) → (∀ i j, i ≠ j → (u i).Disjoint (u j)) →
  H = Subgroup.closure (Set.range fun i => u₀ * (u i)⁻¹) → Finite H → (∀ h ∈ H, h ^ p = 1) ∧ p ^ r ≤ Nat.card H
def TiedOfBoundedRank : Prop := ∀ (G E : Type) [Group G] [MulAction G E] (M : Set E) (B : Subgroup G) [B.Normal] (r : ℕ),
  (∀ x : E, (orbit G x).Finite) → MovesSomePoint B M → (∀ x ∈ M, ∀ p : ℕ, p.Prime → ∀ H ≤ B,
    (∀ h ∈ H, h ^ p ∈ (stabilizer G x).normalCore) → (stabilizer G x).normalCore.relIndex H ≤ p ^ r) → IsTiedToConjugates G M
def TorsionActionPowerFormula : Prop := ∀ (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] (m e : ℕ) (g : G) (P : A),
  g ∈ torsionFixingSubgroup₃ G A m → (m * m) • P = 0 → g ^ e • P = P + e • (g • P - P)
def TorsionFiltrationIndexBound : Prop := ∀ (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] (p n i : ℕ) (H : Subgroup G), p.Prime →
  {P : A | p • P = 0}.encard ≤ p ^ n → 0 < i → H ≤ torsionFixingSubgroup₃ G A (p ^ i) →
  0 < (torsionFixingSubgroup₃ G A (p ^ (i + 1))).relIndex H ∧ (torsionFixingSubgroup₃ G A (p ^ (i + 1))).relIndex H ≤ p ^ (n * n) ∧
    ∃ j, (torsionFixingSubgroup₃ G A (p ^ (i + 1))).relIndex H = p ^ j
def TorsionFiltrationPowerMap : Prop := ∀ (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] (p i : ℕ) (H : Subgroup G), 2 ≤ i →
  H ≤ torsionFixingSubgroup₃ G A (p ^ i) → (∀ P : A, p ^ (i + 1) • P = 0 → ∃ Q : A, p ^ (i + 1) • Q = p ^ i • P) →
  0 < (torsionFixingSubgroup₃ G A (p ^ (i + 2))).relIndex (H ⊓ torsionFixingSubgroup₃ G A (p ^ (i + 1))) →
  (torsionFixingSubgroup₃ G A (p ^ (i + 1))).relIndex H ≤ (torsionFixingSubgroup₃ G A (p ^ (i + 2))).relIndex (H ⊓ torsionFixingSubgroup₃ G A (p ^ (i + 1))) ∧
  ((torsionFixingSubgroup₃ G A (p ^ (i + 1))).relIndex H = (torsionFixingSubgroup₃ G A (p ^ (i + 2))).relIndex (H ⊓ torsionFixingSubgroup₃ G A (p ^ (i + 1))) →
    ∀ g ∈ H ⊓ torsionFixingSubgroup₃ G A (p ^ (i + 1)), ∃ h ∈ H, (h ^ p)⁻¹ * g ∈ torsionFixingSubgroup₃ G A (p ^ (i + 2)))
def TorsionFiltrationRankBound : Prop := ∀ n : ℕ, ∃ r : ℕ, ∀ (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] (p m : ℕ)
  (H V : Subgroup G) [V.Normal], p.Prime → {P : A | p • P = 0}.encard ≤ p ^ n → H ≤ torsionFixingSubgroup₃ G A (p ^ 2) → (∀ h ∈ H, h ^ p ∈ V) →
  H ⊓ torsionFixingSubgroup₃ G A (p ^ m) ≤ V → V.relIndex H ≤ p ^ r
def TorsionFixingMemOfPowMem : Prop := ∀ (G A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup A]
  [DistribMulAction G A] (p : ℕ) (V : Subgroup G), p.Prime → (∀ P : A, IsOpen (stabilizer G P : Set G)) → IsOpen (V : Set G) →
  (∀ a : G, (∀ P : A, IsOfFinAddOrder P → a • P = P) → a ∈ V) →
  ∃ m, ∀ h ∈ torsionFixingSubgroup₃ G A (p ^ m), (∀ ℓ : ℕ, ℓ.Prime → h ∈ torsionFixingSubgroup₃ G A (ℓ ^ 2)) → h ^ p ∈ V → h ∈ V
def GeneralizedDerivedSeriesFixesTorsion : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (G A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup A]
  [DistribMulAction G A] (ℓ : ℕ), ℓ.Prime → {P : A | ℓ • P = 0}.encard ≤ ℓ ^ n → (∀ P : A, IsOpen (stabilizer G P : Set G)) →
  closedGeneralizedDerivedSubgroup^[c] (⊤ : Subgroup G) ≤ torsionFixingSubgroup₃ G A (ℓ ^ 2)
def GaloisGroupCompactOpenStabilizers : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Normal K E], CompactSpace Gal(E/K) ∧
  ∀ x : E, IsOpen (stabilizer Gal(E/K) x : Set Gal(E/K)) ∧ (orbit Gal(E/K) x).Finite
def HilbertianOfTied : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Normal K E] (M : IntermediateField K E),
  Hilbertian K → IsTiedToConjugates Gal(E/K) (M : Set E) → Hilbertian M
def HilbertianOfRingEquiv : Prop := ∀ (K K' : Type) [Field K] [Field K'], Nonempty (K ≃+* K') → Hilbertian K → Hilbertian K'
def HilbertianOfTiedRange : Prop := ∀ (K M E : Type) [Field K] [Field M] [Field E] [Algebra K M] [Algebra M E] [Algebra K E] [IsScalarTower K M E]
  [Normal K E], Hilbertian K → IsTiedToConjugates Gal(E/K) (Set.range (algebraMap M E)) → Hilbertian M
def GeneralizedDerivedFixesCompositum : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsGalois K E] (F : IntermediateField K E)
  (B : Subgroup Gal(E/K)) [B.Normal], IsClosed (B : Set Gal(E/K)) → B ≤ F.fixingSubgroup → closedGeneralizedDerivedSubgroup B ≤ (abelianSimpleCompositum F).fixingSubgroup
def StableLatticeTorsionModule : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (n ℓ : ℕ) [Fact ℓ.Prime]
  (ρ : G →* GL (Fin n) ℚ_[ℓ]), Continuous ρ → ∃ (A : Type) (_ : AddCommGroup A) (_ : DistribMulAction G A),
    (∀ P : A, ∃ e, ℓ ^ e • P = 0) ∧ {P : A | ℓ • P = 0}.encard ≤ ℓ ^ n ∧ (∀ P : A, IsOpen (stabilizer G P : Set G)) ∧
    ∀ a : G, (∀ P : A, a • P = P) → ρ a = 1

theorem hilbertianOfTied_of_tiedConjugatesCriterion (h : TiedConjugatesCriterion) : HilbertianOfTied := fun K E _ _ _ _ M hK ⟨S, L, hS, hT⟩ =>
  h K E M S hK hS fun _ => ⟨L, fun x hx _ a => hT x hx a⟩
theorem isTiedToConjugates_of_not_movesSomePoint {G E : Type} [Group G] [MulAction G E] (M : Set E) (h : ¬ MovesSomePoint (⊤ : Subgroup G) M) : IsTiedToConjugates G M :=
  ⟨∅, ∅, by simp, fun x hx a _ _ => by_contra fun n => h ⟨a, trivial, x, hx, n⟩⟩

end HilbertianFields
