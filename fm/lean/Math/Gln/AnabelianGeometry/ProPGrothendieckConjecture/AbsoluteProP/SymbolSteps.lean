import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.NormStatement

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Multiplicative
open ProPGrothendieck.SurfaceActionWeightCriterion (PreservesValuationSubring₃)
section
variable {p : ℕ} [Fact p.Prime] {G : Subgroup (G0 p)}
def cup {n : ℕ} (θ : G →* Multiplicative (ZMod n)) (α : (Qb p)ˣ) (x y : G) : (Qb p)ˣ := (x • (y • α / α)) ^ (θ x).toAdd.val
def IsLocallyConstantCoboundary (c : G → G → (Qb p)ˣ) : Prop := ∃ b : G → (Qb p)ˣ, IsLocallyConstant b ∧ ∀ x y, b (x * y) = b x * x • b y * c x y
def KummerClassesMatch (β : G → G) (n l : ℕ) (y y' : Qb p) : Prop := ∃ α α' : (Qb p)ˣ, α.1 ^ n = y ∧ α'.1 ^ n = y' ∧ ∀ g, β g • α' / α' = (g • α / α) ^ l
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] (j : (Ω ≃ₐ[L] Ω) →* E)
def DecompositionImage (V : ValuationSubring Ω) : Set E := j '' {s | PreservesValuationSubring₃ s V}
variable (p L) in
def IsFourCuspCoordinate (t : Ω) (x : K) : Prop := L = K⟮t⟯ ∧ x ≠ 0 ∧ x ≠ 1 ∧ ∀ V, IsPlaceTrivialOnConstants K V → (DecompositionImage j V ∩ (Ge L).map j ⊆ {1} ↔ V.valuation (t * (t - 1) * (t - algebraMap K Ω x)) = 1)
end
def T0 : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ n, ¬ p ∣ n → ∃ g ∈ ⁅G, G⁆, ∃ (z : Qb p) (m : ℕ), ¬ p ∣ m ∧ z ^ m = p ∧ IsPrimitiveRoot (g z / z) n ∧ ∀ h ∈ ⁅G, G⁆, (h z / z) ^ n = 1
def NormalProPSubgroupLeWildInertia : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ T ≤ G, G ≤ normalizer T → IsClosed (T : Set (G0 p)) → ProPResidual₃ p T = ⊥ → T ≤ WildInertia₂ p
def TA : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ (β : G ≃ₜ* G) g, (β g * g⁻¹).1 ∈ PadicInertiaSubgroup₂ p
def E0 : Prop := ForAllOpenLocalGaloisSubgroups fun p _ U => p ≠ 2 → U ≤ RootsOfUnityFixer p p → WildInertia₂ p ⊓ centralizer (ProPResidual₃ p U) = ⊥
def ClosedNormalSubgroupTrivialCriterion : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => p ≠ 2 → ∀ T ≤ G, G ≤ normalizer T → IsClosed (T : Set (G0 p)) → IsFinitelyGeneratedProP p T → T = ⊥
def ForAllUnramifiedCharacters (T : ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (G0 p)) (n : ℕ), (G →* Multiplicative (ZMod n)) → (Qb p)ˣ → Prop) : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ n (φ : G) (υ : G →* Multiplicative (ZMod (p ^ n))) (ϖ : (Qb p)ˣ),
  IsFrobeniusGenerator G φ → IsLocallyConstant υ → υ φ = ofAdd 1 → (PadicInertiaSubgroup₂ p).subgroupOf G ≤ υ.ker → IsFixedBySubgroup₅ G (ϖ ^ p ^ n) → IsUniformizerOfFixedField (G ⊓ PadicInertiaSubgroup₂ p) (ϖ ^ p ^ n) → T p G (p ^ n) υ ϖ
def H1 : Prop := ForAllUnramifiedCharacters fun p _ G q υ ϖ => ∀ α : (Qb p)ˣ, IsFixedBySubgroup₅ G (α ^ q) → (IsLocallyConstantCoboundary (cup υ α) ↔ ∃ i : ℤ, ‖α.1‖ = ‖ϖ.1 ^ q‖ ^ i)
def H2 : Prop := ForAllUnramifiedCharacters fun p _ G q υ ϖ => ∀ (θ : G →* Multiplicative (ZMod q)) (α : (Qb p)ˣ), IsLocallyConstant θ → IsFixedBySubgroup₅ G (α ^ q) → ∃ i : ℕ, IsLocallyConstantCoboundary (cup θ α / cup υ ϖ ^ i)
def PairingNondegenerate : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ n (θ : G →* Multiplicative (ZMod (p ^ n))), IsLocallyConstant θ → (∀ α : (Qb p)ˣ, IsFixedBySubgroup₅ G (α ^ p ^ n) → IsLocallyConstantCoboundary (cup θ α)) → θ = 1
def CoboundaryTransport : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ (β : G ≃ₜ* G) n (c : G → G → (Qb p)ˣ), (∀ g, (β g * g⁻¹).1 ∈ CyclotomicCharacterKernel p) → c ^ p ^ n = 1 → IsLocallyConstantCoboundary c → IsLocallyConstantCoboundary fun x y => c (β x) (β y)
def UnitsKilledByCyclotomic : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => p ≠ 2 → ∀ z, IsFixedBySubgroup₅ G z → ‖z‖ = 1 → (∀ n (θ : G0 p →* Multiplicative (ZMod (p ^ n))) (α : (Qb p)ˣ), IsLocallyConstant θ → CyclotomicCharacterKernel p ≤ θ.ker → α.1 ^ p ^ n = z → IsLocallyConstantCoboundary (cup (θ.comp G.subtype) α)) → nm G ⊤ z ^ (p - 1) = 1
def NormsOfMatchedClasses : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => p ≠ 2 → ∀ (β : G ≃ₜ* G) y y', (∀ g, (β g * g⁻¹).1 ∈ CyclotomicCharacterKernel p) → IsFixedBySubgroup₅ G y → IsFixedBySubgroup₅ G y' → (∀ n, ∃ l, ¬ p ∣ l ∧ KummerClassesMatch β (p ^ n) l y y' ∧ KummerClassesMatch β (p ^ n) l p p) → nm G ⊤ (y / y') ^ (p - 1) = 1
def InertiaUniquePlaceCyclic : Prop := ForAllHyperbolicCurves fun _ _ K Ω E _ _ _ _ L _ _ j => ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → (∃ u : E, DecompositionImage j V ∩ (Ge L).map j = _root_.closure (zpowers u : Set E)) ∧
  ∀ W, IsPlaceTrivialOnConstants K W → ∀ u ∈ (Ge L).map j, u ≠ 1 → u ∈ DecompositionImage j V → u ∈ DecompositionImage j W → ∃ n ∈ j.ker, ∀ z, n z ∈ W ↔ z ∈ V
def A2 (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω E E' : Type) [Field K] [Algebra ℚ_[p] K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'],
    ((Ω ≃ₐ[L] Ω) →* E) → ((Ω ≃ₐ[L] Ω) →* E') → (E ≃ₜ* E') → Prop) : Prop := ForAllHyperbolicCurves fun p _ K Ω E _ _ _ _ L _ _ j => ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E'] j' α, IsHyperbolicCurveProPGroup p j' → T p K Ω E E' L j j' α
def GeometricSubgroupPreserved : Prop := A2 fun _ _ _ _ _ _ _ _ _ _ L _ _ _ _ j j' α => ∀ y, α y ∈ (Ge L).map j' ↔ y ∈ (Ge L).map j
def CuspsPreserved : Prop := A2 fun _ _ K _ _ _ _ _ _ _ L _ _ _ _ j j' α => ∀ V, IsPlaceTrivialOnConstants K V → ¬ DecompositionImage j V ∩ (Ge L).map j ⊆ {1} → ∃ V', IsPlaceTrivialOnConstants K V' ∧ α '' DecompositionImage j V = DecompositionImage j' V'
def C0 : Prop := ForAllPadicFields fun p _ K _ _ => ∀ x : K, x ≠ 0 → x ≠ 1 → IsFourCuspCoordinate K⟮tt K⟯ (mq p (X * (X - 1) * (X - C x))) (tt K) x
def MatchedCoordinates {K Ω E E' : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] [Group E'] (j : (Ω ≃ₐ[L] Ω) →* E) (j' : (Ω ≃ₐ[L] Ω) →* E') (α : E → E') (u u' : Ω) : Prop :=
  ∀ V V', IsPlaceTrivialOnConstants K V → IsPlaceTrivialOnConstants K V' → ¬ DecompositionImage j V ∩ (Ge L).map j ⊆ {1} → α '' DecompositionImage j V = DecompositionImage j' V' → (V.valuation u < 1 ↔ V'.valuation u' < 1)
def MatchedCoordinateExists : Prop := A2 fun _ _ K _ _ _ _ _ _ _ L _ _ _ _ j j' α => ∀ t x t₀ x', IsFourCuspCoordinate L j t x → IsFourCuspCoordinate L j' t₀ x' → ∃ t', ∃ y ∈ ({x', 1 - x', x'⁻¹, 1 - x'⁻¹, (1 - x')⁻¹, (1 - x'⁻¹)⁻¹} : Set K), IsFourCuspCoordinate L j' t' y ∧
  MatchedCoordinates j j' α t t' ∧ MatchedCoordinates j j' α (1 - t) (1 - t') ∧ MatchedCoordinates j j' α t⁻¹ t'⁻¹
def CharactersDifferByExponent {K Ω E E' : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] [Group E'] (j : (Ω ≃ₐ[L] Ω) →* E) (j' : (Ω ≃ₐ[L] Ω) →* E') (α : E → E') (s : Ω) (l : ℕ) (ρ ρ' : Ω) : Prop :=
  ∀ a ∈ Ge L, ∀ a', a s = s → α (j a) = j' a' → a' ρ' / ρ' = (a ρ / ρ) ^ l
def ForAllMatchedCoverings (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω E E' : Type) [Field K] [Algebra ℚ_[p] K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'],
    ((Ω ≃ₐ[L] Ω) →* E) → ((Ω ≃ₐ[L] Ω) →* E') → (E ≃ₜ* E') → Ω → Ω → Prop) : Prop := A2 fun p _ K Ω E E' _ _ _ _ L _ _ _ _ j j' α => ∀ s s', L ≤ K⟮s⟯ → L ≤ K⟮s'⟯ →
  (∀ a a', α (j a) = j' a' → (a s = s ↔ a' s' = s')) → T p K Ω E E' L j j' α s s'
def M2 : Prop := ForAllMatchedCoverings fun p _ K Ω _ _ _ _ _ _ L _ _ _ _ j j' α s s' => ∀ n ρ ρ' V, ρ ^ p ^ n = s → ρ' ^ p ^ n = s' → MatchedCoordinates j j' α s s' → MatchedCoordinates j j' α s⁻¹ s'⁻¹ → IsPlaceTrivialOnConstants K V → V.valuation s < 1 →
  (∀ W : ValuationSubring Ω, IsPlaceTrivialOnConstants K W → W.valuation s ≠ 1 → ¬ DecompositionImage j W ∩ (Ge L).map j ⊆ {1}) → ∃ l, ¬ p ∣ l ∧ CharactersDifferByExponent j j' α s l ρ ρ' ∧ ∃ a ∈ Ge L, PreservesValuationSubring₃ a V ∧ a s = s ∧ IsPrimitiveRoot (a ρ / ρ) (p ^ n)
def M3 : Prop := ForAllMatchedCoverings fun p _ K _ _ _ _ _ _ _ _ _ _ _ _ j j' α s s' => ∀ (e : K →+* Qb p) ι q q' (β : EmbeddedFieldGaloisGroup e → EmbeddedFieldGaloisGroup e) n l ρ ρ' V V' W W' y y', IsActionOnConstants e ι j q → IsActionOnConstants e ι j' q' → (∀ a (g : EmbeddedFieldGaloisGroup e), q a = g → q' (α a) = β g ∧ (β g * g⁻¹).1 ∈ CyclotomicCharacterKernel p) →
  ¬ p ∣ l → ρ ^ p ^ n ∈ K⟮s⟯ → ρ' ^ p ^ n ∈ K⟮s'⟯ → CharactersDifferByExponent j j' α s l ρ ρ' → α '' DecompositionImage j V = DecompositionImage j' V' → α '' DecompositionImage j W = DecompositionImage j' W' → (∃ c, PlaceLiesOver₇ ι K s (e c) V) → (∃ c, PlaceLiesOver₇ ι K s (e c) W) →
  PlaceLiesOver₇ ι K (ρ ^ p ^ n) 1 V → PlaceLiesOver₇ ι K (ρ' ^ p ^ n) 1 V' → y ≠ 0 → y' ≠ 0 → PlaceLiesOver₇ ι K (ρ ^ p ^ n) y W → PlaceLiesOver₇ ι K (ρ' ^ p ^ n) y' W' → KummerClassesMatch β (p ^ n) l y y'
def M4 : Prop := A2 fun p _ K _ _ _ _ _ _ _ L _ _ _ _ j j' α => ∀ (e : K →+* Qb p) ι q q' t x t' y, IsActionOnConstants e ι j q → IsActionOnConstants e ι j' q' → IsFourCuspCoordinate L j t x → IsFourCuspCoordinate L j' t' y → MatchedCoordinates j j' α t t' → MatchedCoordinates j j' α (1 - t) (1 - t') → MatchedCoordinates j j' α t⁻¹ t'⁻¹ →
  ∃ β : EmbeddedFieldGaloisGroup e ≃ₜ* EmbeddedFieldGaloisGroup e, (∀ g, (β g * g⁻¹).1 ∈ CyclotomicCharacterKernel p) ∧ ∀ n, ∃ l, ¬ p ∣ l ∧ KummerClassesMatch β (p ^ n) l (e x) (e y) ∧ KummerClassesMatch β (p ^ n) l (1 - e x) (1 - e y) ∧ KummerClassesMatch β (p ^ n) l p p
def OfV : Prop := (L1 → L3 → (L2 → T0) ∧ (T0 → NormalProPSubgroupLeWildInertia) ∧ (L4 → BU → T0 → NormalProPSubgroupLeWildInertia → TA) ∧ (L2 → L4 → BU → S0 → S1 → S2 → E0)) ∧ (L1 → TrivialOnFrattiniQuotient → NormalProPSubgroupLeWildInertia → E0 → ClosedNormalSubgroupTrivialCriterion) ∧ (L1 → CrossedMapsAreCoboundaries → ComplementOverOpenSubgroup → CocycleGroupExtension → LocalDualityComplement → H1 ∧ H2) ∧ (L2 → L3 → CrossedMapsAreCoboundaries → CocycleGroupExtension → ComplementOfCharacterExtension → H1 → PairingNondegenerate) ∧ (CrossedMapsAreCoboundaries → CoboundaryTransport) ∧
  (L1 → L2 → L3 → NormOneSymbolStatement → H1 → H2 → (L5 → PairingNondegenerate → UnitsKilledByCyclotomic) ∧ (TA → CoboundaryTransport → UnitsKilledByCyclotomic → NormsOfMatchedClasses)) ∧ (BU → HyperbolicCurveGaloisComparison → GaloisGroupStatement → ClosedNormalSubgroupTrivialCriterion → GeometricSubgroupPreserved) ∧ (InertiaUniquePlaceCyclic → GeometricSubgroupPreserved → CuspsPreserved) ∧ (NormalClosedSubgroupCover → LinearFactorRootsInTower → C0) ∧ (InertiaUniquePlaceCyclic → GeometricSubgroupPreserved → CuspsPreserved → MatchedCoordinateExists ∧ (PuncturedLineFreeProP → M2) ∧ M3 ∧ (HyperbolicCurveGaloisComparison → M2 → M3 → M4)) ∧
  (M1 → HyperbolicCurveGaloisComparison → DisjointFieldsAndGroups → NormsOfMatchedClasses → C0 → MatchedCoordinateExists → M4 → GroupDeterminesNorms) ∧ (GroupDeterminesNorms → D2)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
