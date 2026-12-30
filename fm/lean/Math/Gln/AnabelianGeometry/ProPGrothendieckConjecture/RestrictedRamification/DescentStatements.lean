import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CongruenceStatements

noncomputable section
namespace ProPGrothendieck.RestrictedRamification₂
open NumberField MulAction ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification ProPGrothendieck.RestrictedRamification.B Filter
open scoped Pointwise nonZeroDivisors
open Classical
def DescentAndLevelChange : Prop := ∀ (M : ℕ) (K F F' R : Type) [Field K] [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra K F] [Algebra F F'] [Algebra K F'] [IsScalarTower K F F'] [IsGalois K F] [IsGalois K F'] [CommRing R] (φ : ℕ → R),
  M ≠ 0 → (∃ ζ : F, IsPrimitiveRoot ζ M) → (IsUnit (Module.finrank F F' : R) → Nat.card (ClassGroupEigenfunctionals M K F' φ) = Nat.card (ClassGroupEigenfunctionals M K F φ)) ∧ (Finite R → (ClassGroupEigenfunctionals M K F φ).Finite) ∧
    ∀ (c : ℕ) (ψ : ZMod c → R), c ∣ M → (∀ t, t.Coprime M → φ t = ψ t) → ClassGroupEigenfunctionals M K F φ = ClassGroupEigenfunctionals c K F (ψ ·)
def AbelianFieldCharacters (M : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F] : Finset (DirichletCharacter ℂ M) := {χ | ∀ (g : F ≃ₐ[K] F) (t : ℕ), RaisesRootsOfUnityTo M g t → χ t = 1}
def CharacterDecompositionCard : Prop := ForallCyclotomicFieldsAndEmbeddings fun M F _ _ _ _ _ P ι => ∀ (K : Type) [Field K] [Algebra K F] (ψ : DirichletCharacter ℂ M) j, Nat.card (ClassGroupEigenfunctionals M K F (rd ι P j ψ)) = ∏ χ ∈ AbelianFieldCharacters M K F, Nat.card (ClassGroupEigenfunctionals M ℚ F (rd ι P j (χ * ψ)))
def TrivialCharacterCard : Prop := ForallPrimesOfNumberFields fun l E _ _ P => ∀ (F : Type) [Field F] [NumberField F], ∀ᶠ j in atTop, Nat.card (ClassGroupEigenfunctionals 1 F F fun _ => (1 : 𝓞 E ⧸ P ^ j)) = Ideal.absNorm P ^ padicValNat l (classNumber F)
def DedekindZetaQuotient : Prop := ForallCyclotomicFields fun _ M F _ _ => ∀ s : ℝ, 1 < s → dedekindZeta F s = dedekindZeta (maximalRealSubfield F) s * ∏ φ : DirichletCharacter ℂ M with φ.Odd, LSeries (φ.primitiveCharacter ·) s
def L1 : Prop := ∀ (c : ℕ) [NeZero c] (φ : DirichletCharacter ℂ c), φ.IsPrimitive → φ.Odd → ‖φ.LFunction 1‖ ^ 2 * c ^ 3 = Real.pi ^ 2 * ‖DirichletBernoulliSum φ‖ ^ 2
def ClassNumberSquareRelation : Prop := ForallCyclotomicFields fun l M F _ _ => ∃ a b : ℕ, ¬ l ∣ a * b ∧ (a * classNumber F ^ 2 : ℂ) = b * classNumber (maximalRealSubfield F) ^ 2 * (∏ φ : DirichletCharacter ℂ M with φ.Odd, PrimitiveBernoulliSum φ) ^ 2
def FactorsThroughCyclotomic {G A : Type} [Group G] [Group A] (Ω : Type) [Field Ω] [MulAction G Ω] (f : ℕ) (ψ : G →* A) : Prop := ∀ g, RaisesRootsOfUnityTo f (fun z : Ω => g • z) 1 → ψ g = 1
def ForAllPrimePowerCharacters (T : ∀ (l j : ℕ) (Ω : Type) [Field Ω] [Algebra ℚ Ω], ((Ω ≃ₐ[ℚ] Ω) →* Multiplicative (ZMod (l ^ j))) → Prop) : Prop :=
  ∀ (l j : ℕ) (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω], l.Prime → ∀ ψ ∈ ContinuousCharactersModN (l ^ j) (Ω ≃ₐ[ℚ] Ω), T l j Ω ψ
def W1 : Prop := ForAllPrimePowerCharacters fun l _ Ω _ _ ψ => ∀ q : ℕ, q.Prime → q ≠ l → ∃ χ, FactorsThroughCyclotomic Ω q χ ∧ ∀ w : Ideal (𝓞 Ω), IsPlaceOver₃ q w → w.inertia _ ≤ (ψ * χ).ker
def W2 : Prop := ForAllPrimePowerCharacters fun l _ Ω _ _ ψ => (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (l : 𝓞 Ω) ∉ w → w.inertia _ ≤ ψ.ker) → ∃ f ≠ 0, FactorsThroughCyclotomic Ω f ψ
def PrimesStopSplitting : Prop := ∀ p f m : ℕ, p.Prime → p ≠ 2 → f ≠ 0 → m ≠ 0 → ∃ a, ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {f * p ^ n} ℚ F] (g : F ≃ₐ[ℚ] F) (P : Ideal (𝓞 F)), RaisesRootsOfUnityTo (f * p ^ a) g 1 → IsPlaceOver₃ m P → g • P = P
def LayersHaveSameMaps (p m m' : ℕ) (K L : Type) [Field K] [Field L] : Prop := ∀ (n : ℕ) (F F' R : Type) [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra K F] [Algebra L F'] [IsCyclotomicExtension {p ^ (n + 1)} K F]
  [IsCyclotomicExtension {p ^ (n + 1)} L F'] [CommRing R] (φ : ℕ → R), Nat.card {a ∈ ClassGroupEigenfunctionals (p ^ (n + 1)) K F φ | ∀ P, IsPlaceOver₃ m P → a P = 0} = Nat.card {a ∈ ClassGroupEigenfunctionals (p ^ (n + 1)) L F' φ | ∀ P, IsPlaceOver₃ m' P → a P = 0}
def SameMapsOfGaloisIso : Prop := ForallUnramifiedSubfields fun p m _ K _ _ _ _ M => ForallUnramifiedSubfields fun q m' _ L _ _ _ _ M' => q = p → Nonempty ((M' ≃ₐ[L] M') ≃ₜ* (M ≃ₐ[K] M)) → LayersHaveSameMaps p m m' K L
section
variable {f Q : ℕ} (p : ℕ) (X Y : Finset (DirichletCharacter ℂ f)) (s : ℂ)
def ml (χ : DirichletCharacter ℂ f) (ψ : DirichletCharacter ℂ Q) : DirichletCharacter ℂ (f * Q) := χ.changeLevel (dvd_mul_right f Q) * ψ.changeLevel (dvd_mul_left Q f)
def rt (ψ : DirichletCharacter ℂ Q) : ℂ := (∏ χ ∈ X, PrimitiveBernoulliSum (ml χ ψ)) / ∏ χ ∈ Y, PrimitiveBernoulliSum (ml χ ψ)
def PrimitiveCharactersOfSign (Q : ℕ) : Finset (DirichletCharacter ℂ Q) := {ψ | ψ.IsPrimitive ∧ ψ (-1) = s}
def mn (Z : DirichletCharacter ℂ Q → ℂ) (q : ℕ) : ℂ := (∑ ψ ∈ PrimitiveCharactersOfSign s Q, ‖Z ψ‖ ^ 2 * ψ⁻¹ q) / (PrimitiveCharactersOfSign s Q).card
def RatioDenominatorsIn (D : Set ℕ) : Prop := ∀ᶠ n in atTop, ∀ ψ ∈ PrimitiveCharactersOfSign s (p ^ n), ∃ d ∈ D, IsIntegral ℤ (d * rt X Y ψ)
def IsAdmissibleCharacterSetPair : Prop := X.card = Y.card ∧ s ^ 2 = 1 ∧ (∀ χ ∈ X ∪ Y, χ (-1) = -s) ∧ ∀ t, t.Coprime f.totient → (∀ χ ∈ X, χ ^ t ∈ X) ∧ ∀ χ ∈ Y, χ ^ t ∈ Y
end
def ForAllAbelianFieldPairs (T : ∀ (f : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (_ _ : Finset (DirichletCharacter ℂ f)), Prop) : Prop := ∀ (f : ℕ) (K L C : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Field C] [NumberField C] [Algebra K C] [Algebra L C] [IsCyclotomicExtension {f} ℚ C], f ≠ 0 → T f K L (AbelianFieldCharacters f K C \ AbelianFieldCharacters f L C) (AbelianFieldCharacters f L C \ AbelianFieldCharacters f K C)
def AbelianFieldCharacterSets : Prop := ForAllAbelianFieldPairs fun _ K L _ _ _ _ X Y => (X = Y → Nonempty (K ≃+* L)) ∧ (Module.finrank ℚ K = Module.finrank ℚ L →
  (IsTotallyReal K → IsTotallyReal L → IsAdmissibleCharacterSetPair X Y (-1)) ∧ (Nonempty (maximalRealSubfield K ≃+* maximalRealSubfield L) → IsAdmissibleCharacterSetPair X Y 1))
def EqualValuationsAtGoodPrimes : Prop := ForAllAbelianFieldPairs fun f K L _ _ _ _ X Y => ∀ (p m m' : ℕ) (s : ℂ), p.Prime → p ≠ 2 → p ∣ f → m ≠ 0 → m' ≠ 0 → LayersHaveSameMaps p m m' K L → IsAdmissibleCharacterSetPair X Y s → RatioDenominatorsIn p X Y s (Set.range ((2 * f * f.totient) ^ ·))
def ForAllCharacterSetPairs (T : ∀ (_ f : ℕ) (_ _ : Finset (DirichletCharacter ℂ f)), ℂ → Prop) : Prop := ∀ (p f : ℕ) X Y s, p.Prime → p ≠ 2 → p ∣ f → f ≠ 0 → IsAdmissibleCharacterSetPair X Y s → T p f X Y s
def DeepTwistConductors : Prop := ∀ (p f : ℕ) (χ : DirichletCharacter ℂ f), p.Prime → p ≠ 2 → p ∣ f → f ≠ 0 → ∃ (g : ℕ) (h : g ∣ f) (χ' : DirichletCharacter ℂ g), χ'.changeLevel h = χ ∧ ∀ n > padicValNat p f, ∀ ψ : DirichletCharacter ℂ (p ^ n),
  ψ.IsPrimitive → (ml χ ψ).conductor * p ^ padicValNat p f = g * p ^ n ∧ (ml χ ψ).primitiveCharacter ^ 2 ≠ 1 ∧ ∀ j : ℕ, (ml χ ψ).primitiveCharacter j = χ' j * ψ j
def BoundedRootOfUnitySums : Prop := ∀ p e N c : ℕ, p.Prime → p ≠ 2 → e ≠ 0 → N ≠ 0 → ∃ D : ℕ, D ≠ 0 ∧ ∀ (n i : ℕ) (S : Finset ℂ) (g : ℂ → ℕ), (∀ z ∈ S, z ^ (e * p ^ n) = 1 ∧ g z ≤ c) → ∑ z ∈ S, g z * z ≠ 0 →
  ∃ u v, IsIntegral ℤ u ∧ IsIntegral ℤ v ∧ (D : ℂ) = u * ∑ z ∈ S, g z * z + v * N ^ i
def RatioDenominatorsBounded : Prop := ForAllCharacterSetPairs fun p _ X Y s => ∀ N ≠ 0, RatioDenominatorsIn p X Y s (Set.range (N ^ ·)) → ∃ D ≠ 0, RatioDenominatorsIn p X Y s {D}
def PrimitiveCharacterOrthogonality : Prop := ∀ (p n : ℕ) (s : ℂ), p.Prime → p ≠ 2 → s ^ 2 = 1 → 2 * (PrimitiveCharactersOfSign s (p ^ (n + 2))).card = p ^ n * (p - 1) ^ 2 ∧
  ∀ a b : ℕ, ∑ ψ ∈ PrimitiveCharactersOfSign s (p ^ (n + 2)), ψ a * ψ⁻¹ b ≠ 0 → a ≡ b [MOD p ^ (n + 1)] ∨ p ^ (n + 1) ∣ a + b
def LA : Prop := ForAllCharacterSetPairs fun p _ X Y s => ∀ D ≠ 0, RatioDenominatorsIn p X Y s {D} → ∃ D' : ℕ, D' ≠ 0 ∧ ∀ᶠ n in atTop, ∀ q, ∃ z : ℤ, D' * mn (Q := p ^ n) s (rt X Y) q = z
def M1 : Prop := ∀ f : ℕ, ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ Q : ℕ in atTop, ∀ (c : ℕ) [NeZero c] (φ : DirichletCharacter ℂ c), c ≤ f * Q → φ ^ 2 ≠ 1 →
  ‖φ.LFunction 1‖ ≤ (Q : ℝ) ^ ε ∧ ‖φ.LFunction 1‖⁻¹ ≤ (Q : ℝ) ^ ε ∧ ‖φ.LFunction (1 + ((Q : ℝ) ^ (-δ) : ℝ)) / φ.LFunction 1 - 1‖ ≤ (Q : ℝ) ^ (-δ / 2)
def dg (p q : ℕ) (b : ArithmeticFunction ℂ) : ℂ := ∑' j : ℕ, if p ∣ j then 0 else b (q * j) * star (b j) / (q * j ^ 2)
def ForallArithmeticFunctionFamilies (T : ∀ (_ : ℕ) (I : Type) [Fintype I], (I → ArithmeticFunction ℂ) → Prop) : Prop := ∀ (p : ℕ) (I : Type) [Fintype I] (a : I → ArithmeticFunction ℂ), p.Prime → p ≠ 2 → (∀ i j, ‖a i j‖ ≤ 1) → T p I a
def DivisorBoundForProduct : Prop := ForallArithmeticFunctionFamilies fun _ _ _ a => ∃ C : ℝ, ∀ j : ℕ, ‖(∏ i, a i) j‖ ≤ C * j ^ (1 / 4 : ℝ)
def M0 : Prop := ∀ (Q Z : ℕ) (a : ℕ → ℂ) (δ : ℝ), Q ≠ 0 → Z ≠ 0 → 0 < δ → δ ≤ 1 → (∀ j, ‖a j‖ ≤ 1) → (∀ j ≤ Z, a j = 0) →
  ∑ ψ : DirichletCharacter ℂ Q, ‖LSeries (fun j => a j * ψ j) (1 + δ)‖ ^ 2 ≤ Q.totient * (2 / δ * (1 / Z + 2 / δ / Q))
def M2 : Prop := ForallArithmeticFunctionFamilies fun p _ _ a => ∃ δ > (0 : ℝ), ∀ (q : ℕ) (s : ℂ), ¬ p ∣ q → s ^ 2 = 1 →
  Tendsto (fun n => mn (Q := p ^ n) s (fun ψ => ∏ i, LSeries (fun j => a i j * ψ j) (1 + (((p ^ n : ℕ) : ℝ) ^ (-δ) : ℝ))) q) atTop (nhds (dg p q (∏ i, a i)))
def M3 : Prop := ForallArithmeticFunctionFamilies fun p _ _ a => (∀ i, (a i).IsMultiplicative) → ∃ C : ℝ, ∀ q : ℕ, q.Prime → q ≠ p → ∃ A ∈ Set.Icc 1 C, ‖q * dg p q (∏ i, a i) - (∑ i, a i q) * A‖ ≤ C / q
def TwistedMeanLimit : Prop := ForAllCharacterSetPairs fun p f X Y s => ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ q : ℕ, q.Prime → ¬ q ∣ f → ∃ A ∈ Set.Icc 1 C, ∃ z : ℂ, Tendsto (fun n => mn (Q := p ^ n) s (rt X Y) q) atTop (nhds (c * z)) ∧
  ‖q * z - (∑ χ ∈ X, χ q - ∑ χ ∈ Y, χ q) * A‖ ≤ C / q
def CharacterSetsAgree : Prop := ForAllCharacterSetPairs fun p _ X Y s => ∀ N ≠ 0, RatioDenominatorsIn p X Y s (Set.range (N ^ ·)) → X = Y
def OfG : Prop := (DedekindZetaQuotient → L1 → ClassNumberSquareRelation) ∧ (OddClassGroupUpperBound → DescentAndLevelChange → CharacterDecompositionCard → TrivialCharacterCard → ClassNumberSquareRelation → MazurWilesOddClassGroupOrder) ∧ (ReciprocityWithLocalComponents → FrobeniusElementProperties → NormFrobeniusCompatibility → FrobeniusGeneration → W2) ∧ (W1 → W2 → KroneckerWeber) ∧ (MaximalUnramifiedComparison → ClassFieldExistence → SameMapsOfGaloisIso) ∧ (MazurWilesOddClassGroupOrder → DescentAndLevelChange → CharacterDecompositionCard → PrimesStopSplitting → EqualValuationsAtGoodPrimes) ∧ (PrimesStopSplitting → BoundedRootOfUnitySums) ∧ (DeepTwistConductors → BoundedRootOfUnitySums → RatioDenominatorsBounded) ∧ (DeepTwistConductors → PrimitiveCharacterOrthogonality → LA) ∧
  (NumberFieldCase₂.H.LFunctionAtOneLowerBound → M1) ∧ (PrimitiveCharacterOrthogonality → DivisorBoundForProduct → M0 → M2) ∧ (DivisorBoundForProduct → M3) ∧ (L1 → DeepTwistConductors → PrimitiveCharacterOrthogonality → M1 → M2 → M3 → TwistedMeanLimit) ∧ (RatioDenominatorsBounded → LA → TwistedMeanLimit → CharacterSetsAgree) ∧ (RestrictedRamificationDegrees → KroneckerWeber → SameMapsOfGaloisIso → AbelianFieldCharacterSets → EqualValuationsAtGoodPrimes → CharacterSetsAgree → TA)
end ProPGrothendieck.RestrictedRamification₂
