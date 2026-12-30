import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.HyperbolicCurveExtensions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.W
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles IntermediateField Polynomial
open scoped Pointwise
def ForallIntermediateField (T : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharZero Ω], IntermediateField ℚ Ω → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (F : IntermediateField ℚ Ω) [Algebra.IsAlgebraic F Ω], p ≠ 2 → F.FG → Algebra.trdeg ℚ F = 1 → T p Ω F
def W0 : Prop := ForallIntermediateField fun p _ Ω _ _ F => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ z : (Ω ≃ₐ[F] Ω) →* Multiplicative ℤ_[p], Continuous z → Ge F ≤ z.ker
def H0 : Prop := ForallIntermediateField fun p _ Ω _ _ F => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ (K L N : Type) [Field K] [NumberField K] [Algebra K (algebraicClosure ℚ Ω)] [Field L] [NumberField L] [Field N] [Algebra L N] [IsAlgClosure L N]
  (M : IntermediateField L N) (A : Finset Ω) (ρ : (Ω ≃ₐ[F] Ω) →* (M ≃ₐ[L] M)), IsGalois L M → IsCharacterClosedField p M → (∀ z : algebraicClosure ℚ Ω, z.1 ∈ F ↔ z ∈ Set.range (algebraMap K _)) → Continuous ρ →
  IsOpen (ρ.range : Set (M ≃ₐ[L] M)) → (∀ V : ValuationSubring Ω, (∀ c, algebraMap ℚ Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[F] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → ρ s = 1) →
  ∃ h : (algebraicClosure ℚ Ω ≃ₐ[K] algebraicClosure ℚ Ω) →* (M ≃ₐ[L] M), Continuous h ∧ ∀ (s : Ω ≃ₐ[F] Ω) x, (∀ z, (x z).1 = s z.1) → h x = ρ s
def FirstLayerUnramified : Prop := ∀ (p n : ℕ) [Fact p.Prime] (R L Ω : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L] [CharZero L] [Algebra R L] [IsFractionRing R L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  (z : (Ω ≃ₐ[L] Ω) →* Multiplicative ℤ_[p]) (f : R) (y : Ω), IsUnit (p : R) → (∀ x : IsLocalRing.ResidueField R, ¬ IsPrimitiveRoot x (p ^ n)) → Continuous z → Function.Surjective z →
  y ^ p = algebraMap L Ω (algebraMap R L f) → (∀ g, g y = y ↔ (p : ℤ_[p]) ∣ (z g).toAdd) → ∃ (u : Rˣ) (a : R), f = u * a ^ p
def CharacterOverDisc : Prop := ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (L Ω : Type) [Field L] [Algebra (PowerSeries ℤ_[q]) L] [IsFractionRing (PowerSeries ℤ_[q]) L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  (z : (Ω ≃ₐ[L] Ω) →* Multiplicative ℤ_[p]) (V : ValuationSubring Ω), p ≠ q → (∃ ζ : ℚ_[q], IsPrimitiveRoot ζ p) → Continuous z →
  (∀ f : PowerSeries ℤ_[q], algebraMap L Ω (algebraMap _ L f) ∈ V ∧ (V.valuation (algebraMap L Ω (algebraMap _ L f)) < 1 ↔ PowerSeries.constantCoeff f = 0)) → MulAction.stabilizer _ V ≤ z.ker → z = 1
def SplitsCompletelyIn₂ (K : Type) [Field K] [CharZero K] (q : ℕ) : Prop := ∃ _ : Fact q.Prime, Nat.card (K →+* ℚ_[q]) = Module.finrank ℚ K
def InfinitelyManySplitPrimes : Prop := ∀ (K : Type) [Field K] [NumberField K], {q | SplitsCompletelyIn₂ K q}.Infinite
def SR : Prop := KummerCharacters₂.E.ForallPrimesAndRationalAlgebras fun p _ Ω _ _ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∀ (U : Subgroup (RatGaloisGroup Ω)) (f : RatGaloisGroup Ω → ℂ_[p]) (T : Finset ℕ), IsFiniteRankAdditiveMap U f → U.index.factorial ≤ T.card →
  (∀ q ∈ T, q.Prime ∧ q ≠ p ∧ ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (q : 𝓞 Ω) ∈ w → ∀ g : RatGaloisGroup Ω, g • w = w → g ∈ U ∧ f g = 0) → ∀ g ∈ U, f g = 0
def FunctionWithOnePole : Prop := ∀ (E : Type) [Field E] [CharZero E], (⊤ : IntermediateField ℚ E).FG → Algebra.trdeg ℚ E = 1 → ∀ V : ValuationSubring E, V ≠ ⊤ → (∀ c, algebraMap ℚ E c ∈ V) →
  ∃ φ ∉ V, ∀ V' : ValuationSubring E, (∀ c, algebraMap ℚ E c ∈ V') → V' ≠ V → φ ∈ V'
def PointsOverPowersHaveLargeDegree : Prop := ∀ (E : Type) [Field E] [CharZero E] (u : E) (T : Finset ℕ) (e k : ℕ) (φ : Fin k → E), Transcendental ℚ u → FiniteDimensional ℚ⟮u⟯ E → T.Nonempty → (∀ q ∈ T, q.Prime) → T.card * e < k →
  (∀ i, Transcendental ℚ (φ i) ∧ ∀ V : ValuationSubring E, (∀ c, algebraMap ℚ E c ∈ V) → (u⁻¹ ∈ V → φ i ∈ V) ∧ ∀ j ≠ i, φ i ∈ V ∨ φ j ∈ V) →
  {m : ℕ | ∃ V : ValuationSubring E, (∀ c, algebraMap ℚ E c ∈ V) ∧ V.valuation (u - (∏ q ∈ T, q : ℕ) ^ m) < 1 ∧
    ∃ b : Fin e → V, ∀ x ∈ V, ∃ c : Fin e → ℚ, V.valuation (x - ∑ i, c i • (b i : E)) < 1}.Finite
def ForallSplitModel (T : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharZero Ω] (F _ : IntermediateField ℚ Ω), Ω → ((Ω ≃ₐ[F] Ω) →* Multiplicative ℤ_[p]) → Prop) : Prop := ForallIntermediateField fun p _ Ω _ _ F =>
  ∀ (K : IntermediateField ℚ Ω) (u y : Ω) (P : K[X][X]) (z : (Ω ≃ₐ[F] Ω) →* Multiplicative ℤ_[p]), FiniteDimensional ℚ K → (∃ ζ ∈ K, IsPrimitiveRoot ζ p) → F = K ⊔ ℚ⟮u, y⟯ → P.Monic →
    P.eval₂ (eval₂RingHom (algebraMap K Ω) u) y = 0 → (P.map (evalRingHom 0)).Separable → (P.map (evalRingHom 0)).Splits → Continuous z →
    (∀ V : ValuationSubring Ω, (∀ c, algebraMap ℚ Ω c ∈ V) → V.valuation u < 1 → MulAction.stabilizer _ V ≤ z.ker) → T p Ω F K u z
def SplitModelLargePrimes : Prop := ForallSplitModel fun _ _ Ω _ _ F K u z => ∀ᶠ q in Filter.atTop, SplitsCompletelyIn₂ K q → ∀ (τ : ℕ) (V : ValuationSubring Ω) (w : Ideal (𝓞 Ω)) (s : Ω ≃ₐ[ℚ] Ω), q ∣ τ → (∀ c, algebraMap ℚ Ω c ∈ V) → V.valuation (u - τ) < 1 →
  w.IsMaximal → (q : 𝓞 Ω) ∈ w → s u = u → s • V = V → s • w = w → ∃ s' : Ω ≃ₐ[F] Ω, s'.restrictScalars ℚ = s ∧ z s' = 1
def W1 : Prop := ForallSplitModel fun p _ _ _ _ _ _ _ z => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → z = 1
def InertiaCentralizesMarkedFreeGroup : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω P E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (n : ℕ) (M : MarkedFreeProPExtension (n := n) (cy p K Ω) 1 P E), p ≠ 2 → Subgroup.center P = ⊥ ∧ ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∉ w → ∀ g ∈ w.inertia (Ω ≃ₐ[K] Ω), ∃ e, M.π e = g ∧ ∀ r, Commute e (M.j r)
def ThricePuncturedLineExtension : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (F : IntermediateField ℚ Ω) (C : _) (P E : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P)
  (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (M : MarkedFreeProPExtension (n := 0) (cy p ℚ (algebraicClosure ℚ Ω)) 1 P E) (j : (Ω ≃ₐ[F] Ω) →* E), Cv F C ∧ Continuous j ∧ Function.Surjective j ∧
    j.ker = (NuS F C {p}).map (Ge F).subtype ∧ ∀ t z, (M.π (j t) z).1 = t z.1
def AbsoluteFormTargetExists : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (F : IntermediateField ℚ Ω) (C : _) (M : IntermediateField ℚ (algebraicClosure ℚ Ω))
  (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : T2Space E) (j : (Ω ≃ₐ[F] Ω) →* E) (π : E →* (M ≃ₐ[ℚ] M)), M = MaxUnramifiedOutside {v | (p : 𝓞 ℚ) ∈ v} ⊥ ∧ Cv F C ∧ Continuous j ∧
    Function.Surjective j ∧ j.ker ⊓ Ge F = (NuS F C {p}).map (Ge F).subtype ∧ π.ker = (Ge F).map j ∧ (∀ t (m : M), (π (j t) m).1.1 = t m.1.1) ∧ ∃ x y : Ge F, x * y * x⁻¹ * y⁻¹ ∉ NuS F C {p}
def AbsoluteFormImplications : Prop := (FirstLayerUnramified → CharacterOverDisc) ∧ (CharacterOverDisc → SplitModelLargePrimes) ∧ (InfinitelyManySplitPrimes → SR → FunctionWithOnePole → PointsOverPowersHaveLargeDegree → SplitModelLargePrimes → W1) ∧ (FirstLayerUnramified → FunctionWithOnePole → W1 → W0) ∧ (W0 → H0) ∧ (InertiaCentralizesMarkedFreeGroup → ThricePuncturedLineExtension → AbsoluteFormTargetExists)
end ProPGrothendieck.NumberFieldCase₂.W
