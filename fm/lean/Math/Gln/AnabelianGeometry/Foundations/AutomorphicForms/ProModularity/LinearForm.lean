import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.FiniteSystems
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WeightTwo.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.NumberFields.UnramifiedCharacters.PrimesAndOrbits

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PadicProModularity

open Classical Finset NumberField
open RealQuadraticModularity (Fx Qb pu IsFrobeniusAtValuationSubring RealQuadraticChain EigensystemSetClause cyc AreOddMaximalIdeals Lc)

def CompactGroupPadicRepLemma : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] (ρ : H →* GL (Fin 2) (PadicAlgCl l)), Continuous ρ →
  ∃ E : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] E ∧ ∀ g i j, (ρ g).1 i j ∈ E

def SqrtPowerSeriesExpansion : Prop := ∃ c : ℕ → ℤ, c 0 = 1 ∧ ∀ (l : ℕ) [Fact l.Prime] (t : PadicAlgCl l), ‖t‖ ≤ ‖(l : PadicAlgCl l)‖ →
  (∃! s, IsSqrtNearOne l s (1 + 4 * t)) ∧ ∀ (s : PadicAlgCl l) (k : ℕ), IsSqrtNearOne l s (1 + 4 * t) →
    ‖s⁻¹ - ∑ m ∈ range k, (c m : PadicAlgCl l) * t ^ m‖ ≤ ‖(l : PadicAlgCl l)‖ ^ k

def TwoPowerIndexChain : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (U U' : Subgroup W) (m : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → U.Normal → IsOpen (U : Set W) →
  U.index = 2 ^ m → U ≤ U' → (∀ c : W, TwoAdicTraceWeights.IsComplexConjugation₇ c.1 → c ∈ U') → RealQuadraticChain W (U'.map W.subtype)

def OpenSubgroupStepAtTwo : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (U : Subgroup W) (m : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → S.Finite →
  U.Normal → IsOpen (U : Set W) → U.index = 2 ^ m → ∃ W' : Subgroup (HE.GK ℚ), W' ≤ W ∧ RealQuadraticChain W W' ∧
    ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), g.1 ∈ W' → TwoAdicTowerPoints.IsOddPlace u → ¬ UnramifiedTowerFamily.Off S u → HE.act g.1 u = u → g ∈ U

def kE (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) : ℤ_[2] →+* E := (algebraMap ℚ_[2] E).comp PadicInt.Coe.ringHom

def Tr {W W' : Subgroup (HE.GK ℚ)} (h : W' ≤ W) (r : W →* GL (Fin 2) (PadicAlgCl 2))
    {E : IntermediateField ℚ_[2] (PadicAlgCl 2)} (r' : W' →* GL (Fin 2) E) : Prop :=
  Continuous r' ∧ ∀ g : W', (∀ i j, ‖((((r' g).1 - 1) i j : E) : PadicAlgCl 2)‖ < 1) ∧ (r' g).1.det = kE E (cyc g.1) ∧
    ∃ s, IsSqrtNearOne 2 s ((r (Subgroup.inclusion h g)).1.det / cy 2 g.1) ∧
      (((r' g).1.trace : E) : PadicAlgCl 2) * s = (r (Subgroup.inclusion h g)).1.trace

def TwoAdicRepRestriction : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl 2)), IsEisensteinTraceRep 2 W S r →
  ∃ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (r' : W' →* GL (Fin 2) E),
    FiniteDimensional ℚ_[2] E ∧ RealQuadraticChain W W' ∧ Tr h r r' ∧
    ∀ (g : W') (u : ValuationSubring (HE.Cl ℚ)), TwoAdicTowerPoints.IsOddPlace u → UnramifiedTowerFamily.Off S u → HE.InertAt g.1 u → r' g = 1

def IsUnramifiedOrSpecialAt (W : Subgroup (HE.GK ℚ)) {R : Type} [CommRing R] (κ : ℤ_[2] →+* R) (r : W →* GL (Fin 2) R) (u : ValuationSubring (HE.Cl ℚ)) : Prop :=
  (∀ i : W, HE.InertAt i.1 u → r i = 1) ∨ ∃ h : GL (Fin 2) R, ∀ g : W, HE.act g.1 u = u → ∃ b : R,
    (r g : Matrix (Fin 2) (Fin 2) R) = (h : Matrix (Fin 2) (Fin 2) R) * !![1, 0; b, κ (cyc g.1)] *
      ((h⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)

def Lo : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (r : W →* GL (Fin 2) E) (u : ValuationSubring (HE.Cl ℚ)),
  FiniteDimensional ℚ_[2] E → TwoAdicTraceWeights.IsOpenContainingConjugations W → TwoAdicTowerPoints.IsOddPlace u → Continuous r → (∀ g : W, (r g).1.det = kE E (cyc g.1)) →
  (∀ g : W, HE.act g.1 u = u → ∀ i j, ‖((((r g).1 - 1) i j : E) : PadicAlgCl 2)‖ ≤ ‖(4 : PadicAlgCl 2)‖) →
  IsUnramifiedOrSpecialAt W (kE E) r u

def LocalConditionsFromShapeAtTwo : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (R : Type) [CommRing R] (κ : ℤ_[2] →+* R)
  (r : W →* GL (Fin 2) R), TwoAdicTraceWeights.IsOpenContainingConjugations W → S.Finite → (∀ g : W, (r g).1.det = κ (cyc g.1)) →
  (∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), TwoAdicTowerPoints.IsOddPlace u → HE.InertAt g.1 u → UnramifiedTowerFamily.Off S u → r g = 1) → (∀ u, TwoAdicTowerPoints.IsOddPlace u → IsUnramifiedOrSpecialAt W κ r u) →
  ∃ (W₂ : Subgroup (HE.GK ℚ)) (h : W₂ ≤ W) (_ : NumberField (Fx W₂)) (St : Finset (Ideal (𝓞 (Fx W₂)))),
    RealQuadraticChain W W₂ ∧ AreOddMaximalIdeals W₂ St ∧ Even (Module.finrank ℚ (Fx W₂)) ∧ Even #St ∧ Lc W₂ κ St (r.comp (Subgroup.inclusion h))

def S0 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) (PadicAlgCl 2)), IsEisensteinTraceRep 2 W S r →
  ∃ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (_ : NumberField (Fx W')) (St : Finset (Ideal (𝓞 (Fx W'))))
    (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (r' : W' →* GL (Fin 2) E), FiniteDimensional ℚ_[2] E ∧ RealQuadraticChain W W' ∧
    Tr h r r' ∧ AreOddMaximalIdeals W' St ∧ Even (Module.finrank ℚ (Fx W')) ∧ Even #St ∧ Lc W' (kE E) St r'

def PowerSeriesQuotientPropertyAtTwo : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], MarkedProTwoPresentation.IsCompleteUnramifiedTwoAdicDVR O →
  ∀ (σ : Type) [Fintype σ] (Q : Ideal (MarkedProTwoPresentation.PS σ O)) (D b : ℕ) (c C : ℝ) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (x : MarkedProTwoPresentation.PS σ O ⧸ Q →ₐ[O] O'),
  Q.IsPrime → ringKrullDim (MarkedProTwoPresentation.PS σ O ⧸ Q) ≤ ((1 + D : ℕ) : WithBot ℕ∞) → 1 ≤ D → 1 ≤ b → 0 < c →
  ∃ c' > (0 : ℝ), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ (O'' : Type) [CommRing O''] [IsDomain O''] [IsDiscreteValuationRing O''] [Algebra O O'']
      [Module.Finite O O''] [CharZero O''] (P : ℕ) (ξ : Fin P → (MarkedProTwoPresentation.PS σ O ⧸ Q →ₐ[O] O''))
      (t : Fin P → MarkedProTwoPresentation.PS σ O ⧸ Q) (ω : ℕ), c * (d : ℝ) ^ D ≤ P →
      (∀ π i, MarkedProTwoPresentation.ValuationAtLeast (ξ π) (Ideal.Quotient.mk Q (MvPowerSeries.X i)) 1 b) →
      (ω : ℝ) ≤ C * (d : ℝ) ^ (D + 1) * Real.log d →
      ¬ (2 : O'') ^ ω ∣ (Matrix.of fun π j => ξ π (t j)).det →
      ∀ k : ℕ, (k : ℝ) ≤ c' * d / Real.log d ^ D → ∀ u, (∀ π, ξ π u = 0) → (2 : O') ^ k ∣ x u

def Mx : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), N ≠ 0 → 4 ∣ N → ∀ (R : Type) [CommRing R] (D : Ideal (𝓞 (Fx W)) → R),
  (∀ t : Ideal (𝓞 (Fx W)) → R, ∃! x : Ideal (𝓞 (Fx W)) → R, Mw W N D x ∧
    ∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 → x 𝔭 = t 𝔭) ∧
  ∀ x : Ideal (𝓞 (Fx W)) → R, Mw W N D x → (∀ 𝔪 𝔫, IsCoprime 𝔪 𝔫 → x (𝔪 * 𝔫) = x 𝔪 * x 𝔫) ∧
    (∀ A : Subring R, (∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 → x 𝔭 ∈ A ∧ D 𝔭 ∈ A) → ∀ 𝔫, x 𝔫 ∈ A) ∧
    ∀ (𝔭 : Ideal (𝓞 (Fx W))) (h : ℕ), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 →
      ∃ t : R, ∀ 𝔫, x (𝔭 ^ (2 * h) * 𝔫) + D 𝔭 ^ h * x 𝔫 = t * x (𝔭 ^ h * 𝔫)

def TwoAdicRepresentationStatement₂ : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) (E : IntermediateField ℚ_[2] (PadicAlgCl 2))
  (r : W →* GL (Fin 2) E) (N : ℕ) (x : Ideal (𝓞 (Fx W)) → PadicAlgCl 2), FiniteDimensional ℚ_[2] E → TwoAdicTraceWeights.IsOpenContainingConjugations W → AreOddMaximalIdeals W St →
  Even (Module.finrank ℚ (Fx W)) → Even #St → Continuous r → Lc W (kE E) St r →
  (∀ g i j, ‖((((r g).1 - 1) i j : E) : PadicAlgCl 2)‖ < 1) →
  (∃ (a y ν : ℕ) (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ)
      (x : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → Φ)
      (e : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.Z2)
      (q : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.Z2)
      (r : Fin y → Φ) (I : Finset (Fin (Module.finrank ℚ (Fx W)))) (π : Φ →* W ⧸ RealQuadraticModularity.UnramifiedOffSetKernel W St)
      (g : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → W), RealQuadraticModularity.LocalDataAtPlaces W St ν x e q r I π g) →
  4 ∣ N → N ≠ 0 → (∀ 𝔮 ∈ St, (N : 𝓞 (Fx W)) ∈ 𝔮) → IsNormMultiplicativeIdealSystem W N x →
  (∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsFrobeniusAtValuationSubring W g.1 u → (N : 𝓞 (Fx W)) ∉ pu W u →
    x (pu W u) = (((r g).1.trace : E) : PadicAlgCl 2)) → IsProModularSystem 2 W N x

def IntegerMatrixMinorPrimeToPrime : Prop := ∀ l : ℕ, l.Prime → ∀ (ι : Type) (m : ℕ) (A : Fin m → ι → ℤ),
  ∃ (n : ℕ) (ν : Fin n → ι) (A' : Fin n → ι → ℤ) (D : ℤ), ¬ (l : ℤ) ∣ D ∧
    (∀ p, (fun μ => (A' p μ : ℚ)) ∈ Submodule.span ℚ (Set.range fun i μ => (A i μ : ℚ))) ∧
    ∀ i μ, D * A i μ = ∑ p, A' p μ * A i (ν p)

def LinearFormProModularity : Prop := ∀ (l : ℕ) [Fact l.Prime] (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) (x : Ideal (𝓞 (Fx W)) → PadicAlgCl l) (j : Qb →+* PadicAlgCl l),
  4 * l ∣ N → N ≠ 0 → IsProModularSystem l W N x → ∃ M : Ideal (𝓞 (Fx W)) → ℕ, (∀ 𝔞, M 𝔞 ≠ 0) ∧ ∀ k : ℕ,
    ∃ (d : ℕ) (Y : Finset (Ideal (𝓞 (Fx W)) → Qb)) (c : (Ideal (𝓞 (Fx W)) → Qb) → PadicAlgCl l), EigensystemSetClause W N M d Y ∧
      ∀ 𝔫, ‖x 𝔫 - ∑ y ∈ Y, c y * j (y 𝔫)‖ ≤ ‖(l : PadicAlgCl l)‖ ^ k

def OpenSubgroupStepAtTwoReduction : Prop := CharactersAndValuations.N3 → UnramifiedTowerFamily.Q1 → HermiteFrobeniusOpenSubgroup → CharactersAndValuations.SymmetricFormModTwoProperty → OpenSubgroupStepAtTwo
def LinearFormReduction : Prop := CompactGroupPadicRepLemma → RealQuadraticModularity.CompactGroupTwoAdicStatement → SqrtPowerSeriesExpansion → TwoPowerIndexChain → TwoAdicRepRestriction
def LoOf : Prop := TwoAdicTraceWeights.G1a → CharactersAndValuations.N3 → UnramifiedTowerFamily.Q1 → Lo
def LocalConditionsAtTwoReduction : Prop := CharactersAndValuations.N3 → UnramifiedTowerFamily.Q1 → HermiteFrobeniusOpenSubgroup → TwoAdicTraceWeights.G1a → CharactersAndValuations.SymmetricFormModTwoProperty → CharactersAndValuations.TameInertiaQuotientCyclic → LocalConditionsFromShapeAtTwo
def LocalShapeImplicationAtTwo : Prop := TwoAdicRepRestriction → OpenSubgroupStepAtTwo → Lo → LocalConditionsFromShapeAtTwo → S0
def PowerSeriesQuotientAtTwoReduction : Prop := MarkedProTwoPresentation.NN → MarkedProTwoPresentation.PowerSeriesIdealStatement₂ → MarkedProTwoPresentation.PowerSeriesUniformConstant → MarkedProTwoPresentation.Og → PowerSeriesQuotientPropertyAtTwo
def RelationsPointImplicationAtTwo : Prop := RealQuadraticModularity.N1 → UnramifiedTowerFamily.Q1 → MarkedProTwoPresentation.MarkingAndUniversalMatrices → MarkedProTwoPresentation.PointConditionStatement → PowerSeriesQuotientPropertyAtTwo → RealQuadraticModularity.TwoAdicEmbeddingLevelStatement → RealQuadraticModularity.WittVectorBaseProperties → Mx → RealQuadraticModularity.CharactersTrivialModMaximal → RealQuadraticModularity.ResiduallyTrivialRepIsPoint → RealQuadraticModularity.IntegralModelOfRepresentations → TwoAdicRepresentationStatement₂
def LinearFormFinalImplication : Prop := CharactersAndValuations.FixedFieldPrimesAndOrbits → Mx → S0 → RealQuadraticModularity.LA → TwoAdicRepresentationStatement₂ → PI
def IntegerMatrixImplication : Prop := IntegerMatrixMinorPrimeToPrime → LinearFormProModularity

end PadicProModularity
end G
end PadicSections
