import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.IndexTwoSplitting
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.UnramifiedSectionData
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
open PadicSections.G.ProLSectionsOverRationals (AbsoluteGaloisGroupRat₃ IsOddPrimeMatrixDatum ActsOnConstantsAs Kw IsProperNonvanishing IsPrimePowerRootOfCoordinate rs sg IsUnramifiedWithFrobeniusPoints OddPrimeMatrixDatumProposition)
open PadicSections.G.ArtinSchreierPicard (M2 PicardTorsionBasis PicardTorsionPairMatrix GenericFamilyMember IsNormalizedRankTwoRep ActsOnRootsOfUnityBySign FixesBaseScalesFibre IsCompatibleWithReduction OnK Fx rc Gd IsPotentiallyModular IsTwistedFamilyMember ModularLocalMapConsequence nd LadicAlgClosure₂ jl hh)
section D
variable {l : ℕ} [Fact l.Prime] {ι : SectionDatumSenTheory.Qb →+* ℂ_[l]}
structure Sk (U : TripodTowerAut l → NodeMatrixFamily l 3) (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l) : Prop where
  bs : TwoAdicTraceWeights.IsOpenContainingConjugations W₀ ∧ S.Finite ∧ Fin0.ContainsPlacesOverPrime l S
  sc : (∀ g ∈ W₀, ActsOnConstantsAs (s g) g ∧ ∀ h ∈ W₀, s (g * h) = s g * s h) ∧ ∀ z, IsOpen {g | g ∈ W₀ ∧ s g z = z}
  un : ∀ g ∈ W₀, ∀ u, HE.InertAt g u → UnramifiedTowerFamily.Off S u → U (s g) = 1
  pt : ∀ (p f : ℕ), ∀ g ∈ W₀, ∀ u, p.Prime → UnramifiedTowerFamily.Off S u → HE.Fr p g u f → ∃ (a : Fin0.TripodPairGroup ℚ l) (V : ValuationSubring (Fin0.TM ℚ l)) (x : SectionDatumSenTheory.Qb), ∃ i ∈ W₀,
    HE.InertAt i u ∧ s g = ProLSectionsOverRationals.pi a * s i ∧ TwoAdicTowerPoints.LiesOverResiduePoint l u V x ∧ Fin0.PreservesValuationSubring a V
structure LocalPositionData (E : PruferCharEmbedding l) (U : TripodTowerAut l → NodeMatrixFamily l 3) (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l) (k : FinitePadicSubfield l) (P : Pc ι) (s₀ : Au l → TripodTowerAut l) (Y : NodeMatrixFamily l 3) : Prop where
  pos : tM l a3 ∈ P.W ∧ SenCyclotomicExtensions.pv P (tM l a3) ≠ 1 ∧ Sec ι k s₀ ∧ ∃ σ, IsIsometryFixingField k σ ∧ chi σ = -1
  kp : ∀ σ, IsIsometryFixingField k σ → rs ι σ ∈ W₀ ∧ Kq P P (s₀ σ) σ ∧ (∀ x, IsPrimePowerRootOfCoordinate x → s₀ σ x = s (rs ι σ) x) ∧ ∀ x, Y x * U (s (rs ι σ)) x = U (s₀ σ) x * (Y x).map σ
  one : (∀ i j, IsIwasawaFunction₂ E fun x => Y x i j) ∧ ∀ x, (Y x).det = 1
def NoStableLineOnOpenSubgroups (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l) (x : PruferNode l 3) : Prop := ∀ W : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W : Set AbsoluteGaloisGroupRat₃) →
  ∀ v : Fin 2 → ℂ_[l], v ≠ 0 → ∃ g ∈ W, ∀ c : ℂ_[l], U (s g) x *ᵥ v ≠ c • v
structure UnramifiedSectionMatrixData (k : FinitePadicSubfield l) (P : Pc ι) (O : ValuationSubring RatFuncAlgebraicClosure₄) (r : O →+* LadicAlgClosure₂ l) (x : O) (i : SectionDatumSenTheory.Qb →+* LadicAlgClosure₂ l) : Prop where
  rd : ArtinSchreierPicard.IsReductionOfClosedFields O r ∧ x.1 = xO ∧ jl l (r x) ∈ k.1 ∧ r x ≠ 1 ∧ (jl l).comp i = ι
  liesOverUnramified : (∀ z : MarkedLineTower l a3, (z : RatFuncAlgebraicClosure₄) ∈ O ↔ z ∈ P.W) ∧ ∀ (z : P.W) (c : O), c.1 = (z.1 : RatFuncAlgebraicClosure₄) → jl l (r c) = P.f z
structure AuxiliaryMatrixData (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l) (Y : M2 l) (O : ValuationSubring RatFuncAlgebraicClosure₄) (r : O →+* LadicAlgClosure₂ l) (x : O) (i : SectionDatumSenTheory.Qb →+* LadicAlgClosure₂ l) (j m : ℕ) (y : PruferGroup l)
    {F' : Type} [Field F'] [Algebra (LadicAlgClosure₂ l) F'] (z w : F') (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F') (A : PicardTorsionPairMatrix T) : Prop where
  cv : ArtinSchreierPicard.Cv l j m (r x) z w ∧ addOrderOf y = l ^ m ∧ A ≠ 0 ∧ Y.det = 1 ∧ U (s 1) = 1 ∧
    ∃ (ζ : ConstantPreservingAut₃ (LadicAlgClosure₂ l) F') (ξ : LadicAlgClosure₂ l) (θ : ℂ_[l]), FixesBaseScalesFibre z w ζ 1 ξ ∧ IsPrimitiveRoot ξ (l ^ m) ∧ θ ≠ 1 ∧ T.m ζ * A = θ • A
  pt : ∀ π (h : AbsoluteGaloisGroupRat₃) g g' t, ActsOnConstantsAs π h → ActsOnRootsOfUnityBySign (l ^ m) h 1 → ArtinSchreierPicard.ExtendsTowerAut g π → IsCompatibleWithReduction O r g g' → FixesBaseScalesFibre z w t g' 1 → T.m t * (A * Yᵀ) * (U π (nd j y))ᵀ = A * Yᵀ
  gl : ∃ (J : Finset F') (W : Subgroup AbsoluteGaloisGroupRat₃), IsOpen (W : Set AbsoluteGaloisGroupRat₃) ∧ ∀ h ∈ W, ActsOnConstantsAs (s h) h ∧
    ∀ g' t, ArtinSchreierPicard.IsAutOverGaloisElement i g' h → OnK t g' → Fx J t → T.m t * A * (U (s h) (nd j y))ᵀ = A
def MatrixRelationOnOpenSubgroup (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l) (P : Pc ι) (Y : M2 l) (x : PruferNode l 3) : Prop := IsProperNonvanishing P ∧ ∃ W : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W : Set AbsoluteGaloisGroupRat₃) ∧
  ∀ g ∈ W, ∀ π, ActsOnConstantsAs π g → Kw P π → Y * U (s g) x = U π x * Y
end D
def UnramifiedSectionMainTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ W₀ S s k (P : Pc ι) s₀ Y, Sk U W₀ S s → LocalPositionData E U W₀ s k P s₀ Y → ∀ᶠ j in atTop, ∀ᶠ y in cofinite, NoStableLineOnOpenSubgroups U s (nd j y) → MatrixRelationOnOpenSubgroup U s P (Y (nd j y)) (nd j y)
def UnramifiedSectionMainReduction : Prop := (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → PrimeExponentGaloisCohomology.M2 l) → ModularLocalMapConsequence → UnramifiedSectionMainTheorem
def UnramifiedSectionDescentToRat : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ S s, IsUnramifiedWithFrobeniusPoints S s → Sk U ⊤ S (sg s) ∧ ∃ k, ∀ P s₀ Y, ProLSectionsOverRationals.Lc ι E U s P s₀ Y → LocalPositionData E U ⊤ (sg s) k P s₀ Y
def MKo : Prop := UnramifiedSectionMainTheorem → OddPrimeMatrixDatumProposition
def UnramifiedSectionFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (y : ℂ_[l]) (ξ : Au l → ℕ → ℂ_[l]), y ∈ k.1 → y ≠ 1 → l ≠ 2 →
  (∀ σ m, IsIsometryFixingField k σ → ξ σ 0 = 1 ∧ ξ σ (m + 1) ^ l = ξ σ m) → ∀ᶠ j in atTop, ∃ u ∈ k.1, ∃ σ : Au l, ArtinSchreierPicard.IsSimpleCriticalPoint l j y u ∧ IsCyclotomicKernelElement k σ ∧ ∀ᶠ m in atTop, ∀ α : ℂ_[l],
    α ^ l ^ m = hh l j m y u → σ α ≠ ξ σ m ^ ((l ^ j + 1) / 2) * α
def UnramifiedSectionAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F) (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l)
    (ϱ : MarkedLineTower l a3) (R : TripodTowerAut l → M2 l) (c : MarkedLineTower l a3 → ℂ_[l]), Sk U W₀ S s → IsNormalizedRankTwoRep G U ϱ R c →
  ∀ (θ : ℂ_[l]) (p f : ℕ), ∀ g ∈ W₀, ∀ u ε, IsPrimitiveRoot θ (l ^ m) → p.Prime → UnramifiedTowerFamily.Off S u → HE.Fr p g u f → ActsOnRootsOfUnityBySign (l ^ m) g ε →
    ArtinSchreierPicard.Tr l m (p ^ f) θ (R (s g)).trace
def R3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F) (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l)
    (ϱ : MarkedLineTower l a3) (R : TripodTowerAut l → M2 l) (c : MarkedLineTower l a3 → ℂ_[l]), Sk U W₀ S s → IsNormalizedRankTwoRep G U ϱ R c →
  ∀ b : ℕ, ∃ (W : Subgroup AbsoluteGaloisGroupRat₃) (r : W →* GL (Fin 2) (LadicAlgClosure₂ l)), (∀ g, g ∈ W ↔ g ∈ W₀ ∧ ∃ ε, ActsOnRootsOfUnityBySign (l ^ m) g ε) ∧
    (∀ g ∈ W₀, ∀ ε, ActsOnRootsOfUnityBySign (l ^ m) g ε → rc r g = ((ε : ℤ) ^ b) • R (s g)) ∧ PadicProModularity.IsEisensteinTraceRep l W S r
def R4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F) (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l)
    (ϱ : MarkedLineTower l a3) (R : TripodTowerAut l → M2 l) (c : MarkedLineTower l a3 → ℂ_[l]), Sk U W₀ S s → IsNormalizedRankTwoRep G U ϱ R c →
  PrimeExponentGaloisCohomology.M2 l → ∀ (b : ℕ) (θ : ℂ_[l]), NoStableLineOnOpenSubgroups U s (nd j y) → IsPrimitiveRoot θ (l ^ m) → ∃ (W : Subgroup AbsoluteGaloisGroupRat₃) (r : W →* GL (Fin 2) (LadicAlgClosure₂ l)),
    (∀ g ∈ W₀, ∀ ε, ActsOnRootsOfUnityBySign (l ^ m) g ε → g ∈ W ∧ rc r g = ((ε : ℤ) ^ b) • R (s g)) ∧ Gd W S r θ ∧ Gd W S r (θ + θ⁻¹) ∧ IsPotentiallyModular W r
def UnramifiedSectionTowerProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (k : FinitePadicSubfield l) (P : Pc ι) (s₀ : Au l → TripodTowerAut l), ArtinSchreierPicard.IsStableAlgClosedEmbedding (jl l) ∧
  (tM l a3 ∈ P.W → SenCyclotomicExtensions.pv P (tM l a3) ≠ 1 → (∀ σ, IsIsometryFixingField k σ → FixesLineCoordinate l a3 (s₀ σ) ∧ Kq P P (s₀ σ) σ) → ∃ O r x i, UnramifiedSectionMatrixData k P O r x i) ∧
  ∀ O r x i, UnramifiedSectionMatrixData k P O r x i → (∀ π σ g', Kq P P π σ → (∀ c, jl l (g' c) = σ (jl l c)) → ∃ g, ArtinSchreierPicard.ExtendsTowerAut g π ∧ IsCompatibleWithReduction O r g g') ∧
    (P.W = ⊤ → O = ⊤) ∧ (P.W ≠ ⊤ → ∀ π h g', ActsOnConstantsAs π h → Kw P π → ArtinSchreierPicard.IsAutOverGaloisElement i g' h → ∃ g, ArtinSchreierPicard.ExtendsTowerAut g π ∧ IsCompatibleWithReduction O r g g')
def UnramifiedSectionLocalProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (k₀ : FinitePadicSubfield l) (y : LadicAlgClosure₂ l) (g : Au l → LadicAlgClosure₂ l ≃+* LadicAlgClosure₂ l) (ξ : Au l → ℕ → LadicAlgClosure₂ l), l ≠ 2 → y ≠ 1 → jl l y ∈ k₀.1 →
  (∃ σ, IsIsometryFixingField k₀ σ ∧ chi σ = -1) →
  (∀ σ, IsIsometryFixingField k₀ σ → (∀ c, jl l (g σ c) = σ (jl l c)) ∧ ∀ m, ξ σ 0 = 1 ∧ ξ σ (m + 1) ^ l = ξ σ m ∧ ∀ σ', IsIsometryFixingField k₀ σ' → ξ (σ * σ') m = ξ σ m * g σ (ξ σ' m)) →
  (∀ m, (HoldsOnOpenSubgroup₂ fun σ => ξ σ m = 1) ∧ (y ≠ 0 → ∃ ϱ : LadicAlgClosure₂ l, ϱ ^ l ^ m = y ∧ ∀ σ, IsIsometryFixingField k₀ σ → g σ ϱ = ξ σ m * ϱ)) →
  ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ (F : Type) [Field F] [Algebra (LadicAlgClosure₂ l) F] (z w : F) (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F) (ζ : ConstantPreservingAut₃ (LadicAlgClosure₂ l) F) (η : LadicAlgClosure₂ l) (θ : ℂ_[l]),
    ArtinSchreierPicard.Cv l j m y z w → FixesBaseScalesFibre z w ζ 1 η → IsPrimitiveRoot η (l ^ m) → IsPrimitiveRoot θ (l ^ m) →
    ∃ k τ a θ', (∀ σ, IsIsometryFixingField k σ ↔ IsIsometryFixingField k₀ σ ∧ ∃ ε, ActsOnRootsOfUnityBySign (l ^ m) σ ε) ∧ ArtinSchreierPicard.Lo (jl l) k τ T a θ' ∧ IsTwistedFamilyMember k τ a θ' ∧ (θ' = θ ∨ θ' = θ + θ⁻¹) ∧
      (∀ A : PicardTorsionPairMatrix T, T.m ζ * A = θ • A → T.mt a * A = θ' • A) ∧
      ∀ σ, IsIsometryFixingField k₀ σ → ActsOnRootsOfUnityBySign (l ^ m) σ 1 → FixesBaseScalesFibre z w (τ σ) (g σ) (ξ σ m ^ ((l ^ j + 1) / 2))
def G6 : Prop := ModularLocalMapConsequence → ∀ (l n : ℕ) [Fact l.Prime] (F : Type) [Field F] [Algebra (LadicAlgClosure₂ l) F] (i : SectionDatumSenTheory.Qb →+* LadicAlgClosure₂ l) (k : FinitePadicSubfield l) τ (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F) a (θ : ℂ_[l]) (A : PicardTorsionPairMatrix T)
    (R : AbsoluteGaloisGroupRat₃ → M2 l) S (W₀ : Subgroup AbsoluteGaloisGroupRat₃), l ≠ 2 → 2 < n → (∀ σ, IsIsometryFixingField k σ → rs ((jl l).comp i) σ ∈ W₀ ∧ ∃ ε, ActsOnRootsOfUnityBySign n σ ε) → ArtinSchreierPicard.Lo (jl l) k τ T a θ → IsTwistedFamilyMember k τ a θ →
  T.mt a * A = θ • A → (∀ b : ℕ, ∃ (W : Subgroup AbsoluteGaloisGroupRat₃) (r : W →* GL (Fin 2) (LadicAlgClosure₂ l)),
    (∀ g ∈ W₀, ∀ ε, ActsOnRootsOfUnityBySign n g ε → g ∈ W ∧ rc r g = ((ε : ℤ) ^ b) • R g) ∧ Gd W S r θ ∧ IsPotentiallyModular W r) →
  (∀ σ, IsIsometryFixingField k σ → ActsOnRootsOfUnityBySign n σ 1 → T.m (τ σ) * A = A * R (rs ((jl l).comp i) σ)) →
  ∃ J : Finset F, ∀ g, ∀ h ∈ W₀, ∀ s, ActsOnRootsOfUnityBySign n h 1 → ArtinSchreierPicard.IsAutOverGaloisElement i g h → OnK s g → Fx J s → T.m s * A = A * R h
def E1 : Prop := ModularLocalMapConsequence → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  PrimeExponentGaloisCohomology.M2 l → ∀ W₀ S s k (P : Pc ι) s₀ Y O r x i, Sk U W₀ S s → LocalPositionData E U W₀ s k P s₀ Y → UnramifiedSectionMatrixData k P O r x i → ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ y, addOrderOf y = l ^ m →
    NoStableLineOnOpenSubgroups U s (nd j y) → ∃ (F' : Type) (_ : Field F') (_ : Algebra (LadicAlgClosure₂ l) F') (z w : F') (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F') (A : PicardTorsionPairMatrix T), AuxiliaryMatrixData U s (Y (nd j y)) O r x i j m y z w T A
def E2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ s k (P : Pc ι) Y O r x i (j m : ℕ) y (F' : Type) [Field F'] [Algebra (LadicAlgClosure₂ l) F'] (z w : F') (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F') (A : PicardTorsionPairMatrix T), UnramifiedSectionMatrixData k P O r x i →
    AuxiliaryMatrixData U s Y O r x i j m y z w T A → NoStableLineOnOpenSubgroups U s (nd j y) → MatrixRelationOnOpenSubgroup U s P Y (nd j y)
end PadicSections.G.UnramifiedSectionData
