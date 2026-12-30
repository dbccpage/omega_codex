import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedSections.Defs
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.Part05
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.MainStatement
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.UnramifiedSectionData
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
open PadicSections.G.ProLSectionsOverRationals (AbsoluteGaloisGroupRat₃ ProLSectionHom IsOddPrimeMatrixDatum ActsOnConstantsAs Kw IsProperNonvanishing IsPrimePowerRootOfCoordinate R2 FixesKummerTower FixesPrimePowerRootsOfUnity HoldsInfinitelyOftenAtLevels PlaneMatrixData IsCongruentToOneMatrix IsDegreeOneFrobeniusOff rs pl)
section D
variable {l : ℕ} [Fact l.Prime] {ι : SectionDatumSenTheory.Qb →+* ℂ_[l]} {W₀ : Subgroup AbsoluteGaloisGroupRat₃}
def sectionExtendedByOne (s : ProLSectionHom l W₀) (g : AbsoluteGaloisGroupRat₃) : TripodTowerAut l := if h : g ∈ W₀ then ProLSectionsOverRationals.pi (s ⟨g, h⟩) else 1
def IsUnramifiedWithFrobeniusPoints₂ (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀) : Prop := TwoAdicTraceWeights.IsOpenContainingConjugations W₀ ∧ S.Finite ∧ Fin0.ContainsPlacesOverPrime l S ∧ Fin0.IsSectionInertiaCommuting l W₀ S s ∧
  ∀ (p f : ℕ) (g : W₀) u, p.Prime → UnramifiedTowerFamily.Off S u → HE.Fr p g.1 u f → ∃ V x, TwoAdicTowerPoints.LiesOverResiduePoint l u V x ∧ Fin0.PreservesValuationSubring (s g) V
def IsRationalPointSection₂ (s : ProLSectionHom l W₀) : Prop := ∃ (x : SectionDatumSenTheory.Qb) (V : ValuationSubring (Fin0.TM ℚ l)), (∀ g ∈ W₀, g x = x) ∧ TwoAdicTowerPoints.LiesOverResiduePoint l ⊤ V x ∧ ∀ g, Fin0.PreservesValuationSubring (s g) V
def InvertsRootsOfUnityAtPlace (l : ℕ) (W₀ : Subgroup AbsoluteGaloisGroupRat₃) : Prop := ∃ g ∈ W₀, ∃ u : ValuationSubring SectionDatumSenTheory.Qb, u.valuation (l : SectionDatumSenTheory.Qb) < 1 ∧ HE.act g u = u ∧ ∀ z : SectionDatumSenTheory.Qb, z ^ l = 1 → g z * z = 1
structure Lc (E : PruferCharEmbedding l) (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l W₀) (k : FinitePadicSubfield l) (P : Pc ι) (s₀ : Au l → TripodTowerAut l) (Y : NodeMatrixFamily l 3) : Prop where
  lk : LocalPositionData E U W₀ (sectionExtendedByOne s) k P s₀ Y
  fp : (∀ σ, IsIsometryFixingField k σ → ∃ c ∈ Fpp l, ∀ z, s₀ σ z = c (sectionExtendedByOne s (rs ι σ) z)) ∧ ∀ x, Wall x → Y x = 1
def HasStableLine (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l W₀) (x : PruferNode l 3) : Prop := ∃ v : Fin 2 → ℂ_[l], v ≠ 0 ∧ ∀ g ∈ W₀, FixesPrimePowerRootsOfUnity l g → ∃ c : ℂ_[l], U (sectionExtendedByOne s g) x *ᵥ v = c • v
end D
def UnramifiedSectionLaw : Prop := ∀ (l : ℕ) [Fact l.Prime] (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), l ≠ 2 → IsUnramifiedWithFrobeniusPoints₂ S s → InvertsRootsOfUnityAtPlace l W₀ → IsRationalPointSection₂ s
def H1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), IsUnramifiedWithFrobeniusPoints₂ S s → H0 fun σ => U (sectionExtendedByOne s (rs ι σ))
def HodgeTateReduction₂ : Prop := HilbertFormsHodgeTate.SolubleBaseChangeStatement → HilbertFormsHodgeTate.HilbertGaloisRepExists → (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → PrimeExponentGaloisCohomology.PI l ∧ PadicProModularity.FiniteSystemStatement l) → H1
def UnramifiedSectionLawReduction : Prop := H1 → UnramifiedSectionMainTheorem → UnramifiedSectionLaw
def PlaceWithCharacterMinusOne : Prop := ∀ (l : ℕ) [Fact l.Prime] (W₀ : Subgroup AbsoluteGaloisGroupRat₃), l ≠ 2 → IsOpen (W₀ : Set AbsoluteGaloisGroupRat₃) → InvertsRootsOfUnityAtPlace l W₀ →
  ∃ (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (k : FinitePadicSubfield l), (∀ σ, IsIsometryFixingField k σ → rs ι σ ∈ W₀) ∧ ∃ σ, IsIsometryFixingField k σ ∧ chi σ = -1
def G7 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), IsUnramifiedWithFrobeniusPoints₂ S s → Sk U W₀ S (sectionExtendedByOne s) ∧ ∀ k, (∀ σ, IsIsometryFixingField k σ → rs ι σ ∈ W₀) → Sec ι k fun σ => sectionExtendedByOne s (rs ι σ)
def B0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), l ≠ 2 → IsUnramifiedWithFrobeniusPoints₂ S s → ∃ g ∈ W₀, ∃ w, FixesKummerTower (sectionExtendedByOne s g) ∧ R2 w ∧ sectionExtendedByOne s g w ≠ w
def Z4 : Prop := ∀ (l N : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (p q : PruferNode l 1 → ℂ_[l]), IsIwasawaFunction₂ E p → IsIwasawaFunction₂ E q → q ≠ 0 →
  (∀ σ, Iso σ → ‖chi σ - 1‖ ≤ ((l : ℝ) ^ N)⁻¹ → ∀ x, σ (p x) * q x = p x * σ (q x)) → ∃ c : ℚ_[l], ∀ x, p x = algebraMap _ _ c * q x
def T0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), IsUnramifiedWithFrobeniusPoints₂ S s → ∀ x, ¬ NoStableLineOnOpenSubgroups U (sectionExtendedByOne s) x → HasStableLine U s x
def T1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), IsUnramifiedWithFrobeniusPoints₂ S s → ∀ ρ V, PlaneMatrixData X U ρ V → HoldsInfinitelyOftenAtLevels (fun x => HasStableLine U s (pl x)) →
  (∃ a : ℕ → MarkedLineTower l a3, a 0 = tM l a3 ∧ ∀ i, a (i + 1) ^ l = a i ∧ ∀ g ∈ W₀, sectionExtendedByOne s g (a i) = a i) ∧ ∃ (c c' : ℚ_[l]) (η : PruferGroup l →+ PruferGroup l),
    ∀ g ∈ W₀, ∀ N y, FixesPrimePowerRootsOfUnity l g → IsCongruentToOneMatrix E (V (sectionExtendedByOne s g)) N → N ![y, 0] 0 0 - N ![y, 0] 1 1 =
      algebraMap _ _ c * E.1 (η y) * N ![y, 0] 1 0 + algebraMap _ _ c' / E.1 (η y) * N ![y, 0] 0 1
def A5 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), IsUnramifiedWithFrobeniusPoints₂ S s → ∀ k (P : Pc ι) s₀ Y, Lc E U s k P s₀ Y → ¬ HoldsInfinitelyOftenAtLevels fun x => HasStableLine U s (pl x)
def PointMinusOneAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), IsUnramifiedWithFrobeniusPoints₂ S s → ∀ (P : Pc ι) (Y : ArtinSchreierPicard.M2 l) x, Y.det = 1 → NoStableLineOnOpenSubgroups U (sectionExtendedByOne s) x → MatrixRelationOnOpenSubgroup U (sectionExtendedByOne s) P Y x →
  ∀ g ∈ W₀, ∀ π, FixesPrimePowerRootsOfUnity l g → ActsOnConstantsAs π g → Kw P π → ∃ c : ℂ_[l], Y * U (sectionExtendedByOne s g) x = c • (U π x * Y)
def A7 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), IsUnramifiedWithFrobeniusPoints₂ S s → ∀ k (P : Pc ι) s₀ Y, Lc E U s k P s₀ Y → IsProperNonvanishing P →
  (∀ g ∈ W₀, ∀ π, FixesPrimePowerRootsOfUnity l g → ActsOnConstantsAs π g → Kw P π → ∀ w, IsPrimePowerRootOfCoordinate w ∨ R2 w → sectionExtendedByOne s g (π⁻¹ w) = w) → IsRationalPointSection₂ s
def A6 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (Y : NodeMatrixFamily l 3) g π π', (∀ i j, IsIwasawaFunction₂ E fun x => Y x i j) → (∀ x, (Y x).det = 1 ∧ (Wall x → Y x = 1)) → FixesPrimePowerRootsOfUnity l g → ActsOnConstantsAs π g → ActsOnConstantsAs π' g →
  (HoldsInfinitelyOftenAtLevels fun x => ∃ c : ℂ_[l], Y (pl x) * U π' (pl x) = c • (U π (pl x) * Y (pl x))) → ∀ w, IsPrimePowerRootOfCoordinate w ∨ R2 w → π' (π⁻¹ w) = w
def SectionSubgroupProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), l ≠ 2 → IsUnramifiedWithFrobeniusPoints₂ S s → ∀ (W : Subgroup AbsoluteGaloisGroupRat₃) (y : SectionDatumSenTheory.Qb) (S' : Set (ValuationSubring ℚ)), IsOpen (W : Set AbsoluteGaloisGroupRat₃) → S'.Finite →
  (∀ p (g : W₀) u, g.1 ∈ W → IsDegreeOneFrobeniusOff S' p g.1 u → ∃ V, TwoAdicTowerPoints.LiesOverResiduePoint l u V y ∧ Fin0.PreservesValuationSubring (s g) V) → IsRationalPointSection₂ s
def UnramifiedSectionAuxProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), l ≠ 2 → IsUnramifiedWithFrobeniusPoints₂ S s → ∀ m : TripodTowerAut l, (∀ c, m (cM l a3 c) = cM l a3 c) → m (tM l a3) ∈ ({tM l a3, 1 - tM l a3, (tM l a3)⁻¹} : Set _) →
  ∃ s' : ProLSectionHom l W₀, IsUnramifiedWithFrobeniusPoints₂ S s' ∧ (∀ g, sectionExtendedByOne s' g = m * sectionExtendedByOne s g * m⁻¹) ∧ (IsRationalPointSection₂ s' → IsRationalPointSection₂ s)
def L1 : Prop := H1 → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l W₀), IsUnramifiedWithFrobeniusPoints₂ S s → ∀ k, (∀ σ, IsIsometryFixingField k σ → rs ι σ ∈ W₀) → (∃ σ, IsIsometryFixingField k σ ∧ chi σ = -1) →
  ∃ (s' : ProLSectionHom l W₀) (P : Pc ι) (s₀ : _) (Y : _), IsUnramifiedWithFrobeniusPoints₂ S s' ∧ (IsRationalPointSection₂ s' → IsRationalPointSection₂ s) ∧ Lc E U s' k P s₀ Y
def PointMinusOneExample : Prop := ∀ (l : ℕ) [Fact l.Prime] (W₀ : Subgroup AbsoluteGaloisGroupRat₃), TwoAdicTraceWeights.IsOpenContainingConjugations W₀ → InvertsRootsOfUnityAtPlace l ⊤ ∧ ∃ S, ∃ s : ProLSectionHom l W₀, IsUnramifiedWithFrobeniusPoints₂ S s
end PadicSections.G.UnramifiedSectionData
