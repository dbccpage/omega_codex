import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DescentStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.SupportSpanStatements

noncomputable section
namespace ProPGrothendieck.RestrictedRamification₂
open NumberField MulAction ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification ProPGrothendieck.RestrictedRamification.B Filter Module
open scoped Pointwise
def AbelianFieldsFromRamification : Prop := ForallUnramifiedSubfields fun p _ _ K _ _ _ _ M => ForallUnramifiedSubfields fun q _ _ L _ _ _ _ M' => ∀ [NumberField K] [NumberField L], KummerCharacters₂.LogarithmMatrixZeroBlockBound p → q = p → Nonempty ((M' ≃ₐ[L] M') ≃ₜ* (M ≃ₐ[K] M)) →
  IsAbelianGalois ℚ K → IsAbelianGalois ℚ L → Nonempty (K ≃+* L)
def OddDirichletCharacterExists : Prop := ¬ ForallCyclotomicFieldsAndEmbeddings fun M _ _ _ _ _ _ _ _ => ∀ φ : DirichletCharacter ℂ M, ¬ φ.Odd
def InvertingInvolutionTraceZero : Prop := ∀ (G X : Type) [Group G] [Fintype X] (ρ : G →* Equiv.Perm X) (c : G) (N : Subgroup G) (W : Submodule ℚ (X → ℚ)), c * c = 1 → (∀ u ∈ N, Odd (orderOf (ρ u)) ∧ ρ (c * u * c * u) = 1) →
  NumberFieldCase₂.IsStableUnderSet ρ ⊤ W → NumberFieldCase₂.fx ρ N W = 0 → 2 * NumberFieldCase₂.fx ρ {c} W = finrank ℚ W
def ForAllSupportedCharacterRanks (T : ∀ (p : ℕ) [Fact p.Prime] (Ω X : Type) [Field Ω] [Algebra ℚ Ω] [Fintype X], NumberFieldCase₂.RatGaloisGroup Ω → (NumberFieldCase₂.RatGaloisGroup Ω →* Equiv.Perm X) → Set X → (ℕ → ℕ) → Prop) : Prop := NumberFieldCase₂.ForallPermutationRep fun p _ Ω X _ _ _ Φ ρ =>
  ∀ (O : Set X) (A : Submodule ℚ (X → ℚ)), (∀ d ∈ Φ.D, ρ d '' O = O) → (∀ f, f ∈ A ↔ ∀ x ∉ O, f x = 0) → T p Ω X Φ.c ρ O fun r => finrank ℂ_[p] (Φ.H (NumberFieldCase₂.tw p ρ (r + 1)) (NumberFieldCase₂.nw (r + 1) A))
def ManyCharactersOfCentral : Prop := ForAllSupportedCharacterRanks fun p _ _ _ _ _ _ c ρ O h => (∀ g, Commute (ρ c) (ρ g)) → ρ c '' O = O → ∀ᶠ r in atTop, O.ncard * (p ^ r * (p - 1) ^ 2) ≤ 2 * h r
def FewCharactersOfNoncentral : Prop := ForAllSupportedCharacterRanks fun p _ Ω X _ _ _ c ρ O h => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ (a : Equiv.Perm X) (N : Subgroup (NumberFieldCase₂.RatGaloisGroup Ω)), (∀ x y, ∃ g, ρ g x = y) → (∀ g, Commute a (ρ g)) → Disjoint O (a '' O) → 5 * O.ncard ≤ Fintype.card X →
  (∀ u ∈ N, cy p ℚ Ω u = 1 ∧ Odd (orderOf (ρ u)) ∧ ρ (c * u * c * u) = 1) → (∀ x, ∃ u ∈ N, ρ u x = a x) → ∀ᶠ r in atTop, 9 * h r ≤ 4 * (O.ncard * (p ^ r * (p - 1) ^ 2))
def NewCharacterRank {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (χ : G →* ℤ_[p]ˣ) (V : Subgroup G) (B : Set G) (r : ℕ) : ℕ := finrank ℂ_[p] (Submodule.span ℂ_[p] {z : G → NumberFieldCase₂.UnitsModPrimePow p r → ℂ_[p] |
  ∀ U, U = V ⊓ ((NumberFieldCase₂.ru p r).comp χ).ker → ∀ b, IsFiniteRankAdditiveMap U (z · b) ∧ ∀ x, (x ∉ U ∨ x ∈ B → z x b = 0) ∧ ∑ᶠ b' ∈ NumberFieldCase₂.UnitsReductionKernel p r, z x (b * b') = 0 ∧ ∀ v ∈ V, z (v * x * v⁻¹) (NumberFieldCase₂.ru p r (χ v) * b) = z x b})
def RankDictionary : Prop := NumberFieldCase₂.ForallWeightData fun p _ Ω _ _ Φ => ∀ (V : Subgroup (NumberFieldCase₂.RatGaloisGroup Ω)) [Fintype (NumberFieldCase₂.RatGaloisGroup Ω ⧸ V)] (O : Set (Ideal (𝓞 Ω))) (A : Submodule ℚ (NumberFieldCase₂.RatGaloisGroup Ω ⧸ V → ℚ)) r, IsOpen (V : Set (NumberFieldCase₂.RatGaloisGroup Ω)) → (∀ v ∈ V, v • O = O) →
  (∀ f, f ∈ A ↔ ∀ g : NumberFieldCase₂.RatGaloisGroup Ω, g⁻¹ • Φ.w ∉ O → f g = 0) → NewCharacterRank (cy p ℚ Ω) V {x | ∃ w ∉ O, IsPlaceOver₃ p w ∧ x • w = w} r = finrank ℂ_[p] (Φ.H (NumberFieldCase₂.tw p (NumberFieldCase₂.qt V) r) (NumberFieldCase₂.nw r A))
def ProfiniteSubgroupCharacterProperty : Prop := ForallProfiniteGroupsPrime fun p _ G _ _ _ => ∀ (G' : Type) [Group G'] [TopologicalSpace G'] [Pf G'] (L V : Subgroup G) (π : L →* G') (χ : G →* ℤ_[p]ˣ) (χ' : G' →* ℤ_[p]ˣ) (V' : Subgroup G') (B : Set G) r,
  IsOpen (L : Set G) → Continuous π → Function.Surjective π → (∀ u, χ' (π u) = χ u) → V = (V'.comap π).map L.subtype → (∀ U (z : G → ℂ_[p]), IsFiniteRankAdditiveMap U z → π.ker.map L.subtype ≤ U → ∀ u, π u = 1 → z u = 0) →
  NewCharacterRank χ V B r = NewCharacterRank χ' V' (π '' ((↑) ⁻¹' B)) r
section
variable (p : ℕ) {G A M : Type} [Group G] [Group A] [Field M] [MulSemiringAction G M]
def IsComplexConjugationAut (c : M ≃+* M) : Prop := ∀ (φ : M →+* ℂ) x, φ (c x) = star (φ x)
def MeetsOrbitsInKernelOrbit (a : G →* A) (O : Set (Ideal (𝓞 M))) : Prop := (∀ w, IsPlaceOver₃ p w → ∃ u : G, u • w ∈ O) ∧ ∀ w ∈ O, IsPlaceOver₃ p w ∧ ∀ u : G, u • w ∈ O ↔ a u = 1
end
def ForAllAbelianRankData (T : ∀ (p : ℕ) [Fact p.Prime] (I : Type), Prop → (I → Prop) → (I → ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop := AA fun p _ _ F M _ _ _ _ _ _ _ => ∀ [NumberField F] [IsAbelianGalois ℚ F] (c : F ≃+* F) (A : Type) [CommGroup A] [Finite A]
  (a : (M ≃ₐ[F] M) →* A) d, IsComplexConjugationAut c → (∃ ζ : F, IsPrimitiveRoot ζ p) → (Nat.card A).Coprime (6 * p) → IsOpen (a.ker : Set (M ≃ₐ[F] M)) → Fd 1 a d → (∀ w : Ideal (𝓞 M), IsPlaceOver₃ p w → stabilizer _ w ≤ a.ker) →
  T p _ (∀ P : Ideal (𝓞 F), P.IsMaximal → d (P.map (RingOfIntegers.mapRingEquiv c)) = d P) (MeetsOrbitsInKernelOrbit p a) (fun O : Set (Ideal (𝓞 M)) => fun r => NewCharacterRank (cy p F M) a.ker {x | ∃ w ∉ O, IsPlaceOver₃ p w ∧ x • w = w} (r + 1)) fun r => finrank ℚ F * (p ^ r * (p - 1) ^ 2)
def Y1 : Prop := ForAllAbelianRankData fun _ _ _ e f h n => e → ∃ O, f O ∧ ∀ᶠ r in atTop, n r ≤ 2 * h O r
def Y2 : Prop := ForAllAbelianRankData fun p _ _ e f h n => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ¬ e → ∀ O, f O → ∀ᶠ r in atTop, 9 * h O r ≤ 4 * n r
def OddMapsCorrespond (p m m' : ℕ) (K L : Type) [Field K] [Field L] : Prop := ∀ (n : ℕ) (F F' R : Type) [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra K F] [Algebra L F'] [IsCyclotomicExtension {p ^ (n + 1)} K F]
  [IsCyclotomicExtension {p ^ (n + 1)} L F'] [IsAbelianGalois ℚ F] [IsAbelianGalois ℚ F'] [CommRing R] [Finite R] (φ : ℕ → R) (c : F ≃+* F) (c' : F' ≃+* F'), IsComplexConjugationAut c → IsComplexConjugationAut c' → (Nat.card R).Coprime (6 * p) →
  Nat.card {a ∈ ClassGroupEigenfunctionals (p ^ (n + 1)) K F φ | (∀ P, IsPlaceOver₃ m P → a P = 0) ∧ ∀ I, a (I.map (RingOfIntegers.mapRingEquiv c)) = -a I} =
    Nat.card {a ∈ ClassGroupEigenfunctionals (p ^ (n + 1)) L F' φ | (∀ P, IsPlaceOver₃ m' P → a P = 0) ∧ ∀ I, a (I.map (RingOfIntegers.mapRingEquiv c')) = -a I}
def OddMapsOfGaloisIso : Prop := ForallUnramifiedSubfields fun p m _ K _ _ _ _ M => ForallUnramifiedSubfields fun q m' _ L _ _ _ _ M' => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → q = p → Nonempty ((M' ≃ₐ[L] M') ≃ₜ* (M ≃ₐ[K] M)) → OddMapsCorrespond p m m' K L
open Classical in
def EqualValuationsEachSign : Prop := ForAllAbelianFieldPairs fun f K L _ _ _ _ X Y => ∀ (p m m' : ℕ) (s : ℂ) X' Y', p.Prime → p ≠ 2 → p ∣ f → m ≠ 0 → m' ≠ 0 → s ^ 2 = 1 → X' = {χ ∈ X | χ (-1) = -s} → Y' = {χ ∈ Y | χ (-1) = -s} →
  ¬ IsTotallyReal K → ¬ IsTotallyReal L → finrank ℚ K = finrank ℚ L → OddMapsCorrespond p m m' K L → IsAdmissibleCharacterSetPair X' Y' s ∧ RatioDenominatorsIn p X' Y' s (Set.range ((6 * f * f.totient) ^ ·))
def OfZ : Prop := (InvertingInvolutionTraceZero → FreeQuotientUniqueCurveFinGen.SmallSupportLargeSpan → FewCharactersOfNoncentral) ∧ (ManyCharactersOfCentral → RankDictionary → ProfiniteSubgroupCharacterProperty → Y1) ∧ (FewCharactersOfNoncentral → RankDictionary → ProfiniteSubgroupCharacterProperty → Y2) ∧ (MaximalUnramifiedComparison → RestrictedRamificationDegrees → ClassFieldExistence → ProfiniteSubgroupCharacterProperty → Y1 → Y2 → OddMapsOfGaloisIso) ∧ (MazurWilesOddClassGroupOrder → DescentAndLevelChange → CharacterDecompositionCard → PrimesStopSplitting → EqualValuationsEachSign) ∧ (RestrictedRamificationDegrees → TA → KroneckerWeber → OddMapsOfGaloisIso → AbelianFieldCharacterSets → EqualValuationsEachSign → CharacterSetsAgree → AbelianFieldsFromRamification)
end ProPGrothendieck.RestrictedRamification₂
