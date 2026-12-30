import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.Part01
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.RealCyclicChains
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Statement
noncomputable section
open Classical Matrix NumberField
namespace PadicSections.G.CyclicCoverCharacterSums
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
open ProLSectionsOverRationals (AbsoluteGaloisGroupRat₃ ProLSectionHom sg pi IsOddPrimeMatrixDatum IsUnramifiedWithFrobeniusPoints ActsOnConstantsAs)
open GenusZeroSpecialisation (ClosureResidueField resOr)
open RealQuadraticModularity (Fx pu IsFrobeniusAtValuationSubring)
abbrev Qb := SectionDatumSenTheory.Qb
section D
variable {l : ℕ} [Fact l.Prime] (u : ValuationSubring Qb) (Q : ℕ)
def tm (y : ClosureResidueField u) : Qb := epsilon fun c => c ^ Q = c ∧ resOr u c = y
def hx (x : PruferNode l 3) (j : Fin 3) : ℕ := ⌊fr (x j) * ((Q : ℝ) - 1)⌋₊
def TeichmullerJacobiSum (a b : ℕ) : Qb := ∑ᶠ z ∈ {z : ClosureResidueField u | z ^ Q = z ∧ z ≠ 0 ∧ z ≠ 1}, (tm u Q (z ^ a * (1 - z) ^ b))⁻¹
def HypergeometricCharacterSum (x : PruferNode l 3) (a : ClosureResidueField u) : Qb :=
  -∑ᶠ z ∈ {z : ClosureResidueField u | z ^ Q = z}, (tm u Q (z ^ hx Q x 0 * (1 - z) ^ hx Q x 1 * (z - a) ^ hx Q x 2))⁻¹
def HypergeometricSumDeterminant (x : PruferNode l 3) (a : ClosureResidueField u) : Qb := (HypergeometricCharacterSum u Q x a ^ 2 - HypergeometricCharacterSum u (Q ^ 2) x a) / 2
def X2 (x : PruferNode l 3) (a : ClosureResidueField u) : Qb := if Q • x = x then HypergeometricCharacterSum u Q x a * HypergeometricCharacterSum u Q (-x) a else HypergeometricCharacterSum u (Q ^ 2) x a + 2 * Q
def IsAdmissibleFrobeniusPoint (p f : ℕ) (x : PruferNode l 3) (a : ClosureResidueField u) : Prop :=
  l ≠ 2 ∧ p.Prime ∧ u.valuation (p : Qb) < 1 ∧ 0 < f ∧ ¬ Wall x ∧ p ^ f • x = x ∧ a ^ p ^ f = a ∧ a ≠ 0 ∧ a ≠ 1
def mv (γ : AbsoluteGaloisGroupRat₃) (x : PruferNode l 3) : PruferNode l 3 := fun j => (PrimeExponentGaloisCohomology.cyc l γ).appr (addOrderOf (x j)) • x j
def ct (F : PruferNode l 3 → ℕ) (p f : ℕ) (x : PruferNode l 3) : ℕ := ∑ i ∈ Finset.range f, F (p ^ i • x)
def ty (x : PruferNode l 3) : ℕ := ⌊sm x⌋₊
def t1 (x : PruferNode l 3) : ℕ := if ty x = 1 then 0 else 1
def FixesNodeUpToSign (x : PruferNode l 3) (g : AbsoluteGaloisGroupRat₃) : Prop := mv g x = x ∨ mv g x = -x
def LiftsProjectiveActionAtNode (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (x : PruferNode l 3) (W : Subgroup AbsoluteGaloisGroupRat₃) (r : W →* GL (Fin 2) (PadicAlgCl l)) : Prop :=
  (∀ g, g ∈ W ↔ FixesNodeUpToSign x g) ∧ ∀ g : W, (r g).1.det = PadicProModularity.cy l g.1 ∧ (mv g.1 x = x → ∃ θ : ℂ_[l], ‖θ - 1‖ < 1 ∧
    (r g).1.map (fun c => (c : ℂ_[l])) = θ • U (sg s g.1) x)
def IsSquareClassWithJacobiSym (l' : ℕ) (ε : ℤˣ) (z : Qb) : Prop := ∃ a b : ℤ, jacobiSym a l' = ε ∧ u.valuation (z - a * b ^ 2) < 1
def IsCyclicCoverCurve {k L : Type} [Field k] [Field L] [Algebra k L] (n : ℕ) (x : PruferNode l 3) (a : k) (z w : L) : Prop :=
  l ≠ 2 ∧ ¬ Wall x ∧ n = addOrderOf x ∧ (l : k) ≠ 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ Transcendental k z ∧ IntermediateField.adjoin k {z, w} = ⊤ ∧
    w ^ n = z ^ hx (n + 1) x 0 * (1 - z) ^ hx (n + 1) x 1 * (z - algebraMap k L a) ^ hx (n + 1) x 2
def IsCyclicCoverAutomorphism {k L : Type} [Field k] [Field L] [Algebra k L] (z w : L) (s : B.ConstantPreservingAut₃ k L) (g : k → k) (c : k) : Prop :=
  s.σ z = z ∧ s.σ w = algebraMap k L c * w ∧ ∀ y, s.σ (algebraMap k L y) = algebraMap k L (g y)
def IsPicTorsionEigenbasis {k L : Type} [Field k] [Field L] [Algebra k L] (l' : ℕ) (A : B.ConstantPreservingAut₃ k L) (ξ : ℤ) {d : ℕ} (b : Fin d → B.Pic k L) : Prop :=
  (∀ c : Fin d → ℤ, ∑ i, c i • b i = 0 ↔ ∀ i, (l' : ℤ) ∣ c i) ∧
    ∀ y, (l' • y = 0 ∧ B.Pic.push A y = ξ • y) ↔ ∃ c : Fin d → ℤ, y = ∑ i, c i • b i
variable (W : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)]
def IsWeightTypeOfPoint (F : PruferNode l 3 → ℕ) (x : PruferNode l 3) (n : (Fx W →+* Qb) → ℕ) : Prop :=
  ∀ (γ : AbsoluteGaloisGroupRat₃) (τ : Fx W →+* Qb), (∀ a : Fx W, τ a = γ a) → n τ = F (mv γ⁻¹ x)
def wt (n : (Fx W →+* Qb) → ℕ) (𝔭 : Ideal (𝓞 (Fx W))) : ℕ := ∑ τ with ∀ a ∈ 𝔭, u.valuation (τ (a : Fx W)) < 1, n τ
def pw (n : (Fx W →+* Qb) → ℕ) (ν : 𝓞 (Fx W)) : Qb := ∏ τ, τ (ν : Fx W) ^ n τ
def fa (ν : 𝓞 (Fx W)) : Multiset (Ideal (𝓞 (Fx W))) := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {ν})
def AgreesAtPrimesAwayFrom (N : ℕ) (xs : ℕ → ℤ) (Φ : ∀ u : ValuationSubring Qb, ℕ → ClosureResidueField u → Qb) (d : Ideal (𝓞 (Fx W)) → Qb) : Prop :=
  ∀ (p : ℕ) (u : ValuationSubring Qb), p.Prime → ¬ p ∣ N → u.valuation (p : Qb) < 1 →
    ¬ (p : ℤ) ∣ xs p * (xs p - 1) ∧ d (pu W u) = Φ u (Ideal.absNorm (pu W u)) (xs p)
def IsSquareRootIdealFunction (N : ℕ) (x : PruferNode l 3) (xs : ℕ → ℤ) (Y : Ideal (𝓞 (Fx W)) → Qb) (n : (Fx W →+* Qb) → ℕ) : Prop :=
  N ≠ 0 ∧ PadicProModularity.IsNormMultiplicativeIdealSystem W N Y ∧ AgreesAtPrimesAwayFrom W N xs (fun u q a => X2 u q x a) (Y ^ 2) ∧ IsWeightTypeOfPoint W t1 x n
def IsNodeStabilizingSubgroup (x : PruferNode l 3) : Prop := l ≠ 2 ∧ ¬ Wall x ∧ TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ ∀ g ∈ W, FixesNodeUpToSign x g
end D
def StickelbergerStatement : Prop := ∀ (p f : ℕ) (u : ValuationSubring Qb), p.Prime → u.valuation (p : Qb) < 1 → 0 < f → ∃ g : ℕ → Qb, ∀ a < p ^ f - 1,
  u.valuation (g a) ^ (p ^ f - 1) = u.valuation (p : Qb) ^ ∑ i ∈ Finset.range f, p ^ i * a % (p ^ f - 1) ∧
  ∀ b < p ^ f - 1, a + b ≠ p ^ f - 1 → a + b ≠ 0 → g a * g b = g ((a + b) % (p ^ f - 1)) * TeichmullerJacobiSum u (p ^ f) a b
def JacobiSumValuationStatement : Prop := ∀ (p f a b : ℕ) (u : ValuationSubring Qb), p.Prime → u.valuation (p : Qb) < 1 → 0 < f → u.valuation (TeichmullerJacobiSum u (p ^ f) a b) ≤
  u.valuation (p : Qb) ^ ((Finset.range f).filter fun i => p ^ f - 1 < p ^ i * a % (p ^ f - 1) + p ^ i * b % (p ^ f - 1)).card
def CharacterSumValuationStatement : Prop := ∀ (l p f : ℕ) [Fact l.Prime] (u : ValuationSubring Qb) (x : PruferNode l 3) (a : ClosureResidueField u), IsAdmissibleFrobeniusPoint u p f x a → u.valuation (HypergeometricCharacterSum u (p ^ f) x a) ≤ u.valuation (p : Qb) ^ ct (fun y => ty y / 2) p f x
def DeterminantIntegralityStatement : Prop := ∀ (l p f : ℕ) [Fact l.Prime] (u : ValuationSubring Qb) (x : PruferNode l 3) (a : ClosureResidueField u), IsAdmissibleFrobeniusPoint u p f x a → IsIntegral ℤ (HypergeometricSumDeterminant u (p ^ f) x a) ∧ u.valuation (HypergeometricSumDeterminant u (p ^ f) x a) ≤ u.valuation (p : Qb) ^ ct ty p f x
def CharacterSumIntegralityStatement : Prop := ∀ (l p f : ℕ) [Fact l.Prime] (u : ValuationSubring Qb) (x : PruferNode l 3) (a : ClosureResidueField u), IsAdmissibleFrobeniusPoint u p f x a → IsIntegral ℤ (HypergeometricCharacterSum u (p ^ f) x a) ∧ (∀ σ : Qb →+* ℂ, ‖σ (HypergeometricCharacterSum u (p ^ f) x a)‖ ≤ (p : ℝ) ^ f) ∧
  HypergeometricCharacterSum u (p ^ f) (p • x) a = HypergeometricCharacterSum u (p ^ f) x (a ^ p) ∧ ∀ γ : AbsoluteGaloisGroupRat₃, IsAdmissibleFrobeniusPoint u p f (mv γ x) a ∧ γ (HypergeometricCharacterSum u (p ^ f) x a) = HypergeometricCharacterSum u (p ^ f) (mv γ x) a ∧
    ∀ c : ℤ, a = c → γ (HypergeometricCharacterSum u (p ^ f) x a) = HypergeometricCharacterSum (HE.act γ u) (p ^ f) x c
def Mx : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : PruferNode l 3), mv 1 x = x ∧ (∀ g h, mv (g * h) x = mv g (mv h x) ∧ mv g (-x) = -mv g x) ∧
  IsOpen {g | mv g x = x} ∧ (∀ c, TwoAdicTraceWeights.IsComplexConjugation₇ c → mv c x = -x) ∧ (∀ (p f : ℕ) g u, p.Prime → p ≠ l → u ≠ ⊤ → HE.Fr p g u f → mv g x = p ^ f • x) ∧
  (¬ Wall x → ty x + ty (-x) = 2 ∧ (∀ g, ¬ Wall (mv g x)) ∧ (l ≠ 2 → ∃ g, ty (mv g x) = 1))
def SemilinearSpecializationIsomorphism : Prop := ∀ (p l : ℕ) (v : ValuationSubring RatFuncAlgebraicClosure₄), l.Prime → GenusZeroSpecialisation.Good p l v a4 → ∃ sp : MarkedLineGaloisGroup l a4 ≃ₜ* MarkedLineGaloisGroup l (GenusZeroSpecialisation.abar v a4),
  (∀ (i : Fin 4) (W : PuncturedLineTowerPlace l a4), GenusZeroSpecialisation.Over l a4 (a4 i) W → ∃ Wb : PuncturedLineTowerPlace l (GenusZeroSpecialisation.abar v a4), GenusZeroSpecialisation.Over l _ (GenusZeroSpecialisation.abar v a4 i) Wb ∧
    (twStab W).map sp.toMulEquiv.toMonoidHom = twStab Wb ∧ ∀ (b : ℕ) (ζ : RatFuncAlgebraicClosure₄) (hz : ζ ∈ v) (σ : MarkedLineGaloisGroup l a4), ζ ^ l ^ b = 1 →
      (FrattiniFrame.IsCanonicalGeneratorAtLevel l b ζ W σ ↔ FrattiniFrame.IsCanonicalGeneratorAtLevel l b (GenusZeroSpecialisation.res v ζ hz) Wb (sp σ))) ∧
  ∀ (φ : MarkedLineTower l a4 ≃+* MarkedLineTower l a4) (g : RatFuncAlgebraicClosure₄ ≃+* RatFuncAlgebraicClosure₄), FixesLineCoordinate l a4 φ → (∀ c, φ (cM l a4 c) = cM l a4 (g c)) → g xO = xO → (∀ c, g c ∈ v ↔ c ∈ v) →
    ∃ ph : MarkedLineTower l (GenusZeroSpecialisation.abar v a4) ≃+* MarkedLineTower l (GenusZeroSpecialisation.abar v a4), FixesLineCoordinate l _ ph ∧ (∀ c, ph (cM l _ (resOr v c)) = cM l _ (resOr v (g c))) ∧
      ∀ f f', twIsConj φ f f' → twIsConj ph (sp f) (sp f')
def PlaceAndAutomorphismLiftExists : Prop := ∀ (u : ValuationSubring Qb) (x₀ : Qb) (g : AbsoluteGaloisGroupRat₃), g x₀ = x₀ → (∀ c, g c ∈ u ↔ c ∈ u) →
  ∃ (v : ValuationSubring RatFuncAlgebraicClosure₄) (g' : RatFuncAlgebraicClosure₄ ≃+* RatFuncAlgebraicClosure₄), (∀ c, cO c ∈ v ↔ c ∈ u) ∧ v.valuation (xO - cO x₀) < 1 ∧
    (∀ z ∈ v, ∃ c, v.valuation (z - cO c) < 1) ∧ g' xO = xO ∧ (∀ c, g' (cO c) = cO (g c)) ∧ ∀ z, g' z ∈ v ↔ z ∈ v
def HypergeometricTraceFormula : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ (p f : ℕ) u x (x₀ : Qb) V (π : Fin0.TripodPairGroup ℚ l), IsAdmissibleFrobeniusPoint u p f x (resOr u x₀) →
  HE.Fr p (Fin0.Tpi ℚ l π) u f → TwoAdicTowerPoints.LiesOverResiduePoint l u V x₀ → Fin0.PreservesValuationSubring π V → ∃ y : PruferGroup l, ∀ r > 0, ∀ c : ℤˣ,
    ((U (pi π) (c • x))⁻¹ ^ r).trace = E.1 (c • y) ^ r * ι (HypergeometricCharacterSum u (p ^ (f * r)) (c • x) (resOr u x₀))
def Un : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → (∀ S s g u, IsUnramifiedWithFrobeniusPoints S s → HE.InertAt g u → UnramifiedTowerFamily.Off S u → U (sg s g) = 1) ∧
  ∀ x, ∀ ε > (0 : ℝ), ∃ J : Finset (MarkedLineTower l a3), ∀ π g, ActsOnConstantsAs π g → (∀ z ∈ J, π z = z) → EntriesNormLe₁₆ (U π x - 1) ε
def SymmetricModelExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∃ B : NodeMatrixFamily l 3, (∀ i j, IsIwasawaFunction₂ E fun x => B x i j) ∧ ∀ x, (¬ Wall x → (B x).det ≠ 0) ∧
  E.1 (x 0 + x 1 + x 2) • B (-x) = (B x)ᵀ ∧ ∀ φ g σ U', X.Adm φ g σ → X.Act φ σ U' →
    chi σ • (U' (-x) * (B x).map σ * (U' x)ᵀ) = (dq E σ (x 0) * dq E σ (x 1) * dq E σ (x 2)) • B x
def CharacterSumTwoRootsExist : Prop := ∀ (l p f : ℕ) [Fact l.Prime] (u : ValuationSubring Qb) (x : PruferNode l 3) (a : ClosureResidueField u), IsAdmissibleFrobeniusPoint u p f x a → ∃ α β : Qb, (∀ r > 0, HypergeometricCharacterSum u (p ^ (f * r)) x a = α ^ r + β ^ r) ∧ HypergeometricSumDeterminant u (p ^ f) x a * HypergeometricSumDeterminant u (p ^ f) (-x) a = (p ^ f) ^ 2 ∧
  HypergeometricCharacterSum u (p ^ f) (-x) a * HypergeometricSumDeterminant u (p ^ f) x a = p ^ f * HypergeometricCharacterSum u (p ^ f) x a ∧ ∀ ι : Qb →+* ℂ_[l], ‖ι (HypergeometricSumDeterminant u (p ^ f) x a) - 1‖ < 1
def ProjectiveLiftOffWalls : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s x, IsUnramifiedWithFrobeniusPoints S s → ¬ Wall x → ∃ W r, LiftsProjectiveActionAtNode U s x W r ∧ PadicProModularity.IsEisensteinTraceRep l W S r
def NodeTraceStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s, IsUnramifiedWithFrobeniusPoints S s → ∃ xs : ℕ → ℤ, ∀ (p f : ℕ) u x (W : Subgroup AbsoluteGaloisGroupRat₃) r (g : W), ¬ Wall x → LiftsProjectiveActionAtNode U s x W r → p.Prime → UnramifiedTowerFamily.Off S u →
  HE.Fr p g.1 u f → ¬ (p : ℤ) ∣ xs p * (xs p - 1) ∧ (((r g).1.trace : PadicAlgCl l) : ℂ_[l]) ^ 2 = ι (X2 u (p ^ f) x (xs p))
def UniformGenusStatement : Prop := ∀ (l n : ℕ) [Fact l.Prime] (x : PruferNode l 3), ∃ g : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (a : k),
  (l ≠ 2 → ¬ Wall x → n = addOrderOf x → (l : k) ≠ 0 → a ≠ 0 → a ≠ 1 → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (z w : L), IsCyclicCoverCurve n x a z w) ∧
  ∀ (L : Type) [Field L] [Algebra k L] (z w : L), V.IsCharZeroOrAlgOverFinite k → IsCyclicCoverCurve n x a z w → B.IsFunField k L ∧ B.IsGenus k L g ∧
    Module.finrank (IntermediateField.adjoin k {z}) L = n ∧ ∀ (γ : k ≃+* k) c, γ a = a → c ^ n = 1 → ∃ s, IsCyclicCoverAutomorphism z w s γ c
def ReductionBijectiveOnTorsion : Prop := ∀ (l n : ℕ) [Fact l.Prime] (x : PruferNode l 3) (u : ValuationSubring Qb) (a : Qb) (L L' : Type) [Field L] [Algebra Qb L] [Field L'] [Algebra (ClosureResidueField u) L']
    (z w : L) (z' w' : L') (l' : ℕ), u ≠ ⊤ → a ∈ u → IsCyclicCoverCurve n x a z w → IsCyclicCoverCurve n x (resOr u a) z' w' → l'.Prime → (l' : ClosureResidueField u) ≠ 0 →
  ∃ ρ : B.Pic Qb L →+ B.Pic (ClosureResidueField u) L', Set.BijOn ρ {y | l' • y = 0} {y | l' • y = 0} ∧ ∀ s s' g g' c, c ∈ u → IsCyclicCoverAutomorphism z w s g c →
    IsCyclicCoverAutomorphism z' w' s' g' (resOr u c) → (∀ y, (g y ∈ u ↔ y ∈ u) ∧ g' (resOr u y) = resOr u (g y)) → ∀ y, ρ (B.Pic.push s y) = B.Pic.push s' (ρ y)
def AdmissiblePointCurveStatement : Prop := ∀ (l p f : ℕ) [Fact l.Prime] (u : ValuationSubring Qb) (x : PruferNode l 3) (a : ClosureResidueField u), IsAdmissibleFrobeniusPoint u p f x a → ∀ (n l' : ℕ) (L : Type) [Field L] [Algebra (ClosureResidueField u) L] (z w : L) (u' : ValuationSubring Qb) (ζ : Qb) (ξ : ℤ) A F
    (d : ℕ) (b : Fin d → B.Pic (ClosureResidueField u) L) (M : Matrix (Fin d) (Fin d) ℤ), IsCyclicCoverCurve n x a z w → l'.Prime → l' ≠ p → l' ≠ l → u'.valuation (l' : Qb) < 1 →
    IsPrimitiveRoot ζ n → u'.valuation (ζ - ξ) < 1 → IsCyclicCoverAutomorphism z w A id (resOr u ζ) → IsCyclicCoverAutomorphism z w F (· ^ p ^ f) 1 → IsPicTorsionEigenbasis l' A ξ b →
    (∀ j, B.Pic.push F (b j) = ∑ i, M i j • b i) → u'.valuation (HypergeometricCharacterSum u (p ^ f) x a - M.trace) < 1
def EigenpartBlocksInDualBases : Prop := ∀ (l n : ℕ) [Fact l.Prime] (x : PruferNode l 3) (a : ℤ) (L : Type) [Field L] [Algebra Qb L] (z w : L) (l' : ℕ) (ζ : Qb) (ξ ξ' : ℤ) A (s : AbsoluteGaloisGroupRat₃ → B.ConstantPreservingAut₃ Qb L),
  IsCyclicCoverCurve n x (a : Qb) z w → l'.Prime → IsPrimitiveRoot ζ n → IsPrimitiveRoot (ξ : ZMod l') n → (ξ * ξ' : ZMod l') = 1 → IsCyclicCoverAutomorphism z w A id ζ →
  (∀ g, IsCyclicCoverAutomorphism z w (s g) g 1) → ∃ (d : ℕ) (b : ℤˣ → Fin d → B.Pic Qb L), IsPicTorsionEigenbasis l' A ξ (b 1) ∧ IsPicTorsionEigenbasis l' A ξ' (b (-1)) ∧
    IsOpen {g | ∀ c i, B.Pic.push (s g) (b c i) = b c i} ∧ ∀ (g : AbsoluteGaloisGroupRat₃) (ε : ℤˣ) (q : ℕ), g ζ = ζ ^ (ε : ℤ) → (∀ y : Qb, y ^ l' = 1 → g y = y ^ q) →
      ∃ M : ℤˣ → Matrix (Fin d) (Fin d) ℤ, (∀ c j, B.Pic.push (s g) (b c j) = ∑ i, M c i j • b (ε * c) i) ∧
        ∀ i j, (l' : ℤ) ∣ ((M 1)ᵀ * M (-1) - ((ε : ℤ) * q) • 1) i j
def DL : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : PruferNode l 3) (W : Subgroup AbsoluteGaloisGroupRat₃), l ≠ 2 → ¬ Wall x → (∀ g ∈ W, FixesNodeUpToSign x g) → ∃ b : ℕ, ∀ l' > b, ∀ (a : ℤ) u',
  l'.Prime → l' • x = x → u'.valuation (l' : Qb) < 1 → a * (a - 1) ≠ 0 → ∃ δ : W →* ℤˣ, IsOpen (δ.ker : Set W) ∧
    ∀ (p : ℕ) (u : ValuationSubring Qb) (g : W), p.Prime → u.valuation (p : Qb) < 1 → ¬ (p : ℤ) ∣ l * l' * (a * (a - 1)) →
      (HE.InertAt g.1 u → δ g = 1) ∧ ∀ f, HE.Fr p g.1 u f → IsSquareClassWithJacobiSym u' l' (δ g) (p ^ f * X2 u (p ^ f) x a) ∧
        (mv g.1 x = x → IsSquareClassWithJacobiSym u' l' (δ g) (HypergeometricSumDeterminant u (p ^ f) x a))
def QuadraticReciprocityStatement : Prop := ∀ (W : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)] (δ : W →* ℤˣ) (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → IsOpen (δ.ker : Set W) → N ≠ 0 → 8 ∣ N →
  (∀ (g : W) (u : ValuationSubring Qb), u ≠ ⊤ → u.valuation (N : Qb) = 1 → HE.InertAt g.1 u → δ g = 1) →
  ∃ d : Ideal (𝓞 (Fx W)) → ℤˣ, (∀ (g : W) u, IsFrobeniusAtValuationSubring W g.1 u → u.valuation (N : Qb) = 1 → d (pu W u) = δ g) ∧
    ∀ ν, PadicProModularity.IsPositiveOneModInIdeal ⊤ N ν → ((fa W ν).map d).prod = 1
def NodeSubgroupPlaceStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : PruferNode l 3) (W : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)], ∀ F n (p f : ℕ) u (γ : AbsoluteGaloisGroupRat₃), IsOpen (W : Set AbsoluteGaloisGroupRat₃) → IsWeightTypeOfPoint W F x n → p.Prime → ¬ (p : ℤ) ∣ l * discr (Fx W) →
  u.valuation (p : Qb) < 1 → Ideal.absNorm (pu W (HE.act γ u)) = p ^ f → wt u W n (pu W (HE.act γ u)) = ct F p f (mv γ x)
def UnramifiedPrimeValuationStatement : Prop := ∀ (W : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)] n (p : ℕ) (u : ValuationSubring Qb) ν, p.Prime → ¬ (p : ℤ) ∣ discr (Fx W) →
  u.valuation (p : Qb) < 1 → ν ≠ 0 → u.valuation (pw W n ν) = u.valuation (p : Qb) ^ ((fa W ν).map (wt u W n)).sum
def JacobiCharacterOnPrincipalIdeal : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : PruferNode l 3) (W : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)], ∀ (N : ℕ) xs D n β, l ≠ 2 → ¬ Wall x → IsOpen (W : Set AbsoluteGaloisGroupRat₃) → (∀ g ∈ W, mv g x = x) →
  (∀ c c', TwoAdicTraceWeights.IsComplexConjugation₇ c → TwoAdicTraceWeights.IsComplexConjugation₇ c' → c * c' ∈ W ∧ ∀ g ∈ W, c * g * c ∈ W) → (l : ℤ) * discr (Fx W) ∣ N → AgreesAtPrimesAwayFrom W N xs (fun u q a => HypergeometricSumDeterminant u q x a) D →
  IsWeightTypeOfPoint W ty x n → β ≠ 0 → IsCoprime β (N : 𝓞 (Fx W)) → IsOfFinOrder (((fa W β).map D).prod / pw W n β)
def IntegerCongruenceStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (t ν : 𝓞 F) (N M : ℕ), M ≠ 0 → 4 * (t ^ 2 - 4) ∣ (N : 𝓞 F) → (2 * N : 𝓞 F) ∣ ν - 1 →
  IsCoprime ν (M : 𝓞 F) → ∃ a b : 𝓞 F, (M : 𝓞 F) ∣ ν * (a ^ 2 + t * a * b + b ^ 2) - 1
def CharacterOnNormStatement : Prop := ∀ (W H : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)] [NumberField (Fx H)] (δ : W →* ℤˣ) (N : ℕ) d d' (c : AbsoluteGaloisGroupRat₃) β (ν : 𝓞 (Fx W)),
  IsOpen (H : Set AbsoluteGaloisGroupRat₃) → H ≤ W → c ∈ W → (∀ g ∈ W, g ∈ H ↔ g * c ∉ H) → discr (Fx H) ∣ N → IsCoprime β (N : 𝓞 (Fx H)) → β ≠ 0 →
  (∀ (g : W) (u : ValuationSubring Qb), u.valuation (N : Qb) = 1 → (IsFrobeniusAtValuationSubring W g.1 u → d (pu W u) = δ g) ∧
    (g.1 ∈ H → IsFrobeniusAtValuationSubring H g.1 u → d' (pu H u) = δ g)) →
  ((ν : Fx W) : Qb) = ((β : Fx H) : Qb) * c ((β : Fx H) : Qb) → ((fa W ν).map d).prod = ((fa H β).map d').prod
def NonsquareAtLargePrimeExists : Prop := ∀ (Ω : IntermediateField ℚ Qb) (ω : Qb) (b : ℕ), FiniteDimensional ℚ Ω → ω ∈ Ω → (¬ ∃ a ∈ Ω, a ^ 2 = ω) →
  ∃ l' > b, ∃ u' : ValuationSubring Qb, l'.Prime ∧ u'.valuation (l' : Qb) < 1 ∧ u'.valuation ω = 1 ∧ IsSquareClassWithJacobiSym u' l' (-1) ω ∧
    ∀ z ∈ Ω, z ∈ u' → ∃ c : ℤ, u'.valuation (z - c) < 1
def C2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : PruferNode l 3) (W : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)], IsNodeStabilizingSubgroup W x → ∀ (N : ℕ) xs Y n, (l : ℤ) * discr (Fx W) ∣ N → IsSquareRootIdealFunction W N x xs Y n → ∃ (C : ℝ) (c : ℕ), ∀ ν, PadicProModularity.IsPositiveOneModInIdeal ⊤ N ν →
  IsIntegral ℤ (Y (Ideal.span {ν}) ^ 2 / pw W n ν) ∧
    ∀ σ : Qb →+* ℂ, ‖σ (Y (Ideal.span {ν}) ^ 2 / pw W n ν)‖ ≤ ((C * ((HilbertQuasimodularForms.Tr ν : ℤ) : ℝ)) ^ c) ^ 2
def C3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (x : PruferNode l 3) (W : Subgroup AbsoluteGaloisGroupRat₃) [NumberField (Fx W)], IsNodeStabilizingSubgroup W x → ∃ (N₀ : ℕ) (Ω : IntermediateField ℚ Qb), N₀ ≠ 0 ∧ FiniteDimensional ℚ Ω ∧
  ∀ (N : ℕ) xs Y n ν, N₀ ∣ N → IsSquareRootIdealFunction W N x xs Y n → PadicProModularity.IsPositiveOneModInIdeal ⊤ N ν → ∃ a ∈ Ω, a ^ 2 = Y (Ideal.span {ν}) ^ 2 / pw W n ν
end PadicSections.G.CyclicCoverCharacterSums
