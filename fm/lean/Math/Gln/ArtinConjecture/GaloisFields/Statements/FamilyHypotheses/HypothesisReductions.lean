import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.RestrictionCorestriction
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperators
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.HeckeCohomology
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.BorelSerreBoundary
import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (lf)
open NumberField IsDedekindDomain
def OldformPropertyOfStrongMultOne : Prop := StrongMultiplicityOneHypothesis → (∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r) → ComplexOldformProperty
def GaloisMulOfPermUnique : Prop := LiftIn → PermUniqEx → ComplexGaloisMulProperty
def MuZero : Prop := ∀ (B : Base) (D : Datum B) (χ : Arith D), IsOfFinOrder χ.μ → ∀ τ, χ.m τ = 0

def IsTwistedHeckeOperator {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)
    (hh : RamifiedHeckeFunction D c W0) (ψ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) : Prop :=
  ∀ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) → (∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D) →
    ∀ F g, (Rep.fn D ψ F).1 g =
      ∑ x ∈ Rs, scAct D (DescendedBasicLattice c W0) (Ql B.p) ((hh.h x : c.O) : Ql B.p) (pPart D x) (F.1 (g * x))

def CmpHIn : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∃ (o : LevelOperatorChoice W0 f cc πU)
      (ψ : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))),
      (∀ h, IsTwistedHeckeOperator W0 f cc h (ψ h)) ∧
      ∃ ι : (Fin (rankAtPoint (f.comp (evN n)) fun m => C.rk m D.β) → Ql B.p) →ₗ[Ql B.p] TwistedPadicCohomology W0 f cc D.β,
        (∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (evN n)) D.β, ι x ∈ UnitPartEigenspace o D.β) ∧
        (∀ z ∈ UnitPartEigenspace o D.β, ∃ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (evN n)) D.β, ι x = z) ∧
        (∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (evN n)) D.β, ∀ z ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (evN n)) D.β,
          (ι x = ι z ↔ x - z ∈ C.Bc (f.comp (evN n)) D.β)) ∧
        ∀ h, ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (evN n)) D.β,
          ι (C.hY (f.comp (evN n)) h D.β *ᵥ x) = cohomologyEndomorphism D.β (cochainMapOfHom D (ψ h)) (ι x)

def FormPartHeckeIrreducible : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU)
      (ψ : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))),
      (∀ h, IsTwistedHeckeOperator W0 f cc h (ψ h)) → ∀ W : Submodule (Ql B.p) (TwistedPadicCohomology W0 f cc D.β), W ≤ UnitPartEigenspace o D.β →
        (∀ h, ∀ z ∈ W, cohomologyEndomorphism D.β (cochainMapOfHom D (ψ h)) z ∈ W) → W = ⊥ ∨ W = UnitPartEigenspace o D.β
def H0_form_N2 : Prop := MuZero → FormDim → SpecializedCohomologyLowDegrees → CmpHIn → FormPartHeckeIrreducible → H0_form
def EigenspacePreservingHeckePairs {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (U : Subgroup (FiniteAdelicGL₁₁ D)) (S : Set (RamanujanSelberg.Pl D.K))
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) :
    Set (Module.End ℂ (HcV D U σ (D.β + 1)) × Module.End ℂ (HcV D U σ D.β)) :=
  {q | (∃ t φ, (∀ w ∉ S, ArtinGalois.CohomologicalHeckeSystems.comp D t w = 1) ∧ ArtinGalois.CohomologicalHeckeSystems.IsDoubleCosetHeckeOperator₃ D U σ t φ ∧
      q = (ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U σ φ (D.β + 1), ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U σ φ D.β)) ∧
    ∀ x ∈ ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A (D.β + 1), q.1 x ∈ ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A (D.β + 1)}

def SgnCmp : Prop :=
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 → D.IsGal →
  ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p),
    IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → IsInv φ → EvF n χ φ f → y = f.comp (prT D c n) →
  ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (fm : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : fm.n = D.N),
    ArtinGalois.RCt.IsWt wt σ ∧ ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S ∧ ArtinGalois.Aut.Sph fm.φ ∧ UnitaryTraceFormula.RegAlg fm ∧ IsInv (D := D) (hn ▸ fm.φ) ∧
    (∀ w ∉ S, RamanujanSelberg.Sat w fm.φ (A w)) ∧ (∃ i, ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) ∧
    ∃ (e1 : (Fin (rankAtPoint y fun k => C.rk k (D.β + 1)) → Ql B.p) →ₛₗ[(B.iC : Ql B.p →+* ℂ)] HcV D U σ (D.β + 1))
      (e0 : (Fin (rankAtPoint y fun k => C.rk k D.β) → Ql B.p) →ₛₗ[(B.iC : Ql B.p →+* ℂ)] HcV D U σ D.β),
      (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), e1 x ∈ ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A (D.β + 1)) ∧
      (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), e1 x = 0 → x ∈ C.Bc y (D.β + 1)) ∧
      (∀ x ∈ C.Bc y (D.β + 1), e1 x = 0) ∧
      (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β, e0 x = 0 → x ∈ C.Bc y D.β) ∧
      (∀ x ∈ C.Bc y D.β, e0 x = 0) ∧
      (∃ P ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U S A), (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), P.1 (e1 x) = e1 x) ∧
        ∀ z ∈ ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A D.β, ∃ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β, e0 x = P.2 z) ∧
      (∀ h : RamifiedHeckeFunction D c W0, ∃ P ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U S A),
        (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), C.hY y h (D.β + 1) *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1) ∧
          e1 (C.hY y h (D.β + 1) *ᵥ x) = P.1 (e1 x)) ∧
        ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β, C.hY y h D.β *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β ∧ e0 (C.hY y h D.β *ᵥ x) = P.2 (e0 x)) ∧
      ∀ g, GalK D g → ∃ α Ah J ψ, ArtinGalois.CuspidalCohomologyInputs.IsGamDat D U σ g⁻¹ α Ah J ψ ∧
        (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1), C.galoisMatrixAtPoint y g (D.β + 1) *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint y (D.β + 1) ∧
          e1 (C.galoisMatrixAtPoint y g (D.β + 1) *ᵥ x) = (groupCohomology.map α ψ (D.β + 1)).hom (e1 x)) ∧
        ∀ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β, C.galoisMatrixAtPoint y g D.β *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β ∧
          e0 (C.galoisMatrixAtPoint y g D.β *ᵥ x) = (groupCohomology.map α ψ D.β).hom (e0 x)
def H0_sign_N2 : Prop := SgnCmp → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.GaloisSignOnCohomology D) → H0_sign
def PtGE : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ → χ.Lev n →
    EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) → ∀ i : ℕ, C.OccursInDegree i (f.comp (prT D c n)) →
    ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (m : ℕ) (σ : Representation ℂ (GL (Fin D.N) D.K) (Fin m → ℂ))
      (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
      (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (j : ℕ),
      ArtinGalois.RCt.IsWt wt σ ∧ ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w} ∧
      (∀ w ∉ {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}, (A w).card = D.N) ∧ ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w} A j ≠ ⊥ ∧
      ∀ (w : PlaceOutsideLevel D n) (k : ℕ), 0 < k → k ≤ D.N → f (T D c n w k) = B.iC.symm (ArtinGalois.CohomologicalHeckeSystems.ev D w.1 k (A w.1))

def AlgCenIn0 : Prop := ∀ (B : Base) (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (m : ℕ)
  (σ : Representation ℂ (GL (Fin D.N) D.K) (Fin m → ℂ)), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (i : ℕ), ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S → (∀ w ∉ S, (A w).card = D.N) →
    ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥ → ∀ Sb : RamanujanSelberg.RealIsobaricSum D.K, ArtinGalois.CuspidalCohomologyInputs.IsoSys D Sb S A → AlgCen Sb

def PtCusp : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ → χ.Lev n →
    EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) → ∀ i : ℕ, C.OccursInDegree i (f.comp (prT D c n)) →
    ∀ Sb : RamanujanSelberg.RealIsobaricSum D.K, Sb.r = 1 → Sb.rank = D.N → (∀ j, ArtinGalois.Aut.Sph (Sb.f j).φ) →
      (∀ w : PlaceOutsideLevel D n, ∃ a, Sb.HasIsobaricSatakeParameters w.1 a ∧ ∀ k, 0 < k → k ≤ D.N → f (T D c n w k) = B.iC.symm (ArtinGalois.CohomologicalHeckeSystems.ev D w.1 k a)) →
      ∃ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF n χ φ f ∧ C.dimH2 (f.comp (evN n)) D.β ≠ 0
def LevelZeroIsobaricReduction : Prop := PtGE → AlgCenIn0 → PtCusp → LevelZeroIsobaricOfLift
def OccursInAlgebraicCohomology : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), χ.Lev n → IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) →
  EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) → C.OccursInDegree D.β (f.comp (evN n)) →
  ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (RamanujanSelberg.Pl D.K)) (A : RamanujanSelberg.Pl D.K → Multiset ℂ),
    ArtinGalois.RCt.IsWt wt σ ∧ ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S ∧ (∀ w, w ∈ S ↔ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) ∧
    (∀ w ∉ S, (A w).card = D.N ∧ ‖(A w).prod‖ = 1) ∧ ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A D.β ≠ ⊥ ∧
    ∀ (w : PlaceOutsideLevel D n) (j : ℕ), 0 < j → j ≤ D.N → f (T D c n w j) = B.iC.symm (ArtinGalois.CohomologicalHeckeSystems.ev D w.1 j (A w.1))

def AlgCenInV : Prop := ∀ (B : Base) (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (i : ℕ) (Sb : RamanujanSelberg.RealIsobaricSum D.K), ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S →
    ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥ → ArtinGalois.CuspidalCohomologyInputs.IsoSys D Sb S A → AlgCen Sb
def IsobaricReduction : Prop := OccursInAlgebraicCohomology → AlgCenInV → SpecializedCohomologyLowDegrees → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.EigensystemIsIsobaric D) → ComplexIsobaricProperty
section h9defs
variable {B : Base} (D : Datum B) (c : Coef B)
def IsLocalHeckeFunction (w : RamanujanSelberg.Pl D.K) (h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O) : Prop :=
  (∀ g u u', u ∈ Ucg (D := D) w → u' ∈ Ucg (D := D) w → h0 (u * g * u') = h0 g) ∧
    ∃ Rs : Finset (GL (Fin D.N) (w.adicCompletion D.K)), ∀ g, h0 g ≠ 0 →
      ∃ x ∈ Rs, ∃ u ∈ Ucg (D := D) w, ∃ u' ∈ Ucg (D := D) w, g = u * x * u'
variable {D c}
def IsLift {W0 : BasicWeightData D} (w : RamanujanSelberg.Pl D.K) (h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O) (hh : RamifiedHeckeFunction D c W0) : Prop :=
  ∀ g, hh.h g = if ∀ w', w' ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w') ∧
    (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g = 1) then h0 (atW D w g) else 0
def IsLocT (w : RamanujanSelberg.Pl D.K) (h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O) (σ : LocalCorrespondence.Irr (lf w) D.N)
    (T : Module.End ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w))) : Prop :=
  ∀ Rs : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ Rs, h0 x ≠ 0) →
    (∀ y, h0 y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ Ucg (D := D) w) →
    ∀ v, (T v : σ.V) = ∑ x ∈ Rs, B.iC ((h0 x : c.O) : Ql B.p) • σ.π x (v : σ.V)
end h9defs

def FormPartLocalFixedVectors : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU)
      (ψ : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))),
      (∀ h, IsTwistedHeckeOperator W0 f cc h (ψ h)) → ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → (B.p : 𝓞 D.K) ∉ w.asIdeal →
      ∀ h0, IsLocalHeckeFunction D c w h0 → ∀ hh : RamifiedHeckeFunction D c W0, IsLift w h0 hh → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
      ∃ (d : ℕ) (T : Module.End ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w))), IsLocT w h0 σ T ∧
        Module.finrank (Ql B.p) (UnitPartEigenspace o D.β) = d * Module.finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w)) ∧
        ∃ hst : ∀ z ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (ψ hh)) z ∈ UnitPartEigenspace o D.β,
          LinearMap.trace (Ql B.p) (UnitPartEigenspace o D.β) ((cohomologyEndomorphism D.β (cochainMapOfHom D (ψ hh))).restrict hst) =
            (d : Ql B.p) * B.iC.symm (LinearMap.trace ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w)) T)

def LocTrIn : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B), D.SatisfiesStandingConditions →
  ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → (B.p : 𝓞 D.K) ∉ w.asIdeal → (∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ D.nn ≤ v.asIdeal) →
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (θ : Fin D.N → (lf w).W → ℂ) (Φ : (lf w).W) (m : Fin D.N → ℤ),
    (∀ j u, LocalCorrespondence.LF.deg u = 0 → B.iC.symm (θ j u) ∈ Oof B c.Ep) → LocalCorrespondence.LF.deg Φ = -1 → StrictAnti m →
    ∃ (h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O) (κ : Ql B.p), IsLocalHeckeFunction D c w h0 ∧ κ ≠ 0 ∧
      ∀ σ : LocalCorrespondence.Irr (lf w) D.N, σ.Generic → ∀ V (U : Fin D.N → LocalCorrespondence.WD (lf w) 1), LocalCorrespondence.WD.Iso (r _ D.N σ) V →
        LocalCorrespondence.WD.IsSum U 0 V → (∀ j u, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = θ j u) →
        ∀ T : Module.End ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w)), IsLocT w h0 σ T →
          B.iC.symm (LinearMap.trace ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w)) T) =
            κ * (Module.finrank ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w)) : Ql B.p) *
              ∑ s : Equiv.Perm (Fin D.N) with (∀ j u, LocalCorrespondence.LF.deg u = 0 → θ (s j) u = θ j u),
                ∏ j, B.iC.symm ((U (s j)).ρ Φ 0 0) ^ m j
def H9_tr_N2 : Prop := MuZero → CmpHIn → ArtinGalois.CuspidalCohomologyInputs.GenIn → FormPartLocalFixedVectors → LocTrIn → H9_tr
def ArithmeticLevelZeroEmbedding : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (y : bT D c →+* Ql B.p), χ.δ = 1 →
    (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) → LiesOverCharacter χ y →
    ∃ (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p)
      (ι : (Fin (rankAtPoint y fun n => C.rk n D.β) → Ql B.p) →ₗ[Ql B.p] (Fin (C.rk 0 D.β) → Ql B.p)),
      EvS χ 0 f0 ∧ IsLevelZeroEmbedding y f0 C.rk C.d C.opT D.β ι

def LevelZeroFibreComplexComparison : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.SatisfiesStandingConditions → C.Spec2 W0 →
  ∀ (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (s : RamanujanSelberg.Pl D.K → ℕ → Ql B.p), χ.δ = 1 →
    (IsOfFinOrder χ.μ ∨ (D.r = 0 ∧ ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep)) → EvS χ 0 f0 →
    (∃ x ∈ Z0 f0 C.rk C.d D.β, x ∉ B0 f0 C.rk C.d D.β ∧ ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), 0 < j → j ≤ D.N → ∃ k : ℕ,
      ((C.opT 0 (T D c 0 w j) D.β).map f0 - s w.1 j • (1 : Matrix (Fin (C.rk 0 D.β)) (Fin (C.rk 0 D.β)) (Ql B.p))) ^ k
        *ᵥ x ∈ B0 f0 C.rk C.d D.β) →
    ∀ A : RamanujanSelberg.Pl D.K → Multiset ℂ, (∀ w, ¬ D.LiesAbovePlaceSet₂ D.S0 w → (A w).card = D.N ∧
      ∀ j, 0 < j → j ≤ D.N → ArtinGalois.CohomologicalHeckeSystems.ev D w j (A w) = B.iC (s w j)) →
    ∃ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : Representation ℂ (GL (Fin D.N) D.K) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
      (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      ArtinGalois.RCt.IsWt wt σ ∧ ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw {w | D.LiesAbovePlaceSet₂ D.S0 w} ∧ ArtinGalois.CohomologicalHeckeSystems.GeneralisedHeckeEigenspace₂ D U σ {w | D.LiesAbovePlaceSet₂ D.S0 w} A D.β ≠ ⊥

variable {B : Base} {D : Datum B} {c : Coef B}
def H9_iso_N2 : Prop := ArithmeticLevelZeroEmbedding → LevelZeroFibreComplexComparison → (∀ (B : Base) (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.EigensystemIsIsobaric D) → H9_iso
def H9LvlN : Prop := LiftIn → LevelZeroDirectSummand → ArithmeticLevelZeroEmbedding
def H9CmpN : Prop := LiftIn → IntegralSymmetricPowerStability → LevelZeroFibreComplexComparison
section tor
open LocalCorrespondence (WD)
def PrincipalCongruenceSet₂ {x : LocalCorrespondence.LF} (N : ℕ) (I : Set x.K) : Set (GL (Fin N) x.K) :=
  {k | (∀ i j, Valued.v (k.val i j) ≤ 1) ∧ (∀ i j, Valued.v (k⁻¹.val i j) ≤ 1) ∧
    ∀ i j, ∃ b ∈ I, Valued.v (k.val i j - if i = j then 1 else 0) ≤ Valued.v b}

def UnrPar : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ) (w : RamanujanSelberg.Pl K),
  RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Unr w φ → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
    ∃ U : Fin n → WD (lf w) 1, WD.IsSum U 0 (r _ n σ) ∧ ∀ i, (U i).Unr

def TorDim : Prop := ∀ (x : LocalCorrespondence.LF) (N : ℕ) ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (σ σ0 : LocalCorrespondence.Irr x N), σ.Generic → σ0.Generic →
  ∀ U0 : Fin N → WD x 1, WD.IsSum U0 0 (r x N σ0) →
  (∃ X : GL (Fin N) ℂ, ∀ u, LocalCorrespondence.LF.deg u = 0 → (r x N σ0).ρ u * X.val = X.val * (r x N σ).ρ u) →
  ∀ I : Set x.K, (∀ b ∈ I, Valued.v b ≤ 1) →
  (∀ (i : Fin N) (u : x.Kˣ) (z : ℂ), Valued.v (u : x.K) = 1 → (∃ b ∈ I, Valued.v ((u : x.K) - 1) ≤ Valued.v b) →
    (∀ g : x.W, ar x g = u → (U0 i).ρ g 0 0 = z) → z = 1) →
  Module.finrank ℂ (FixedVectorsOfSet σ (PrincipalCongruenceSet₂ N I)) ≤ Module.finrank ℂ (FixedVectorsOfSet σ0 (PrincipalCongruenceSet₂ N I)) ∧
    (0 < Module.finrank ℂ (FixedVectorsOfSet σ (PrincipalCongruenceSet₂ N I)) →
      Module.finrank ℂ (FixedVectorsOfSet σ (PrincipalCongruenceSet₂ N I)) = Module.finrank ℂ (FixedVectorsOfSet σ0 (PrincipalCongruenceSet₂ N I)) →
      ∃ U : Fin N → WD x 1, WD.IsSum U 0 (r x N σ))

def H0_toral_N2 : Prop := SpecializedCohomologyLowDegrees → ArtinGalois.CuspidalCohomologyInputs.GenIn → FormDim → UnrPar → TorDim → H0_toral
end tor
section BernsteinDefinitions
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

def Reps (hh : RamifiedHeckeFunction D c W0) (Rs : Finset (FiniteAdelicGL₁₁ D)) : Prop :=
  (∀ x ∈ Rs, hh.h x ≠ 0) ∧ ∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D

def ConvSq (hh : RamifiedHeckeFunction D c W0) (k : ℕ) : Prop :=
  (∃ Rs, Reps hh Rs) ∧
    ∀ Rs, Reps hh Rs → ∀ y, ∑ x ∈ Rs, hh.h x * hh.h (x⁻¹ * y) = (B.p : c.O) ^ k * hh.h y

def IsSupportedAtPlace₂ (hh : RamifiedHeckeFunction D c W0) (w : RamanujanSelberg.Pl D.K) : Prop :=
  ∀ g, hh.h g ≠ 0 → ∀ w', w' ≠ w → D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w'

def ActsByH (hh : RamifiedHeckeFunction D c W0) (w : RamanujanSelberg.Pl D.K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (a : Ql B.p) : Prop :=
  ∀ Rs, Reps hh Rs → ∀ v ∈ FixedVectorsOfSet σ (Ucg (D := D) w),
    ∑ x ∈ Rs, B.iC ((hh.h x : c.O) : Ql B.p) • σ.π (atW D w x) v = B.iC a • v

end BernsteinDefinitions

def BernLocIn : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.SatisfiesStandingConditions →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ φ0 : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ0 → Toral w φ0 → IcO c w φ0 →
    ∃ (hh : RamifiedHeckeFunction D c W0) (k : ℕ), ConvSq hh k ∧ IsSupportedAtPlace₂ hh w ∧
      ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
        (SameInertialClass w φ φ0 → ActsByH hh w σ ((B.p : Ql B.p) ^ k)) ∧ (¬ SameInertialClass w φ φ0 → ActsByH hh w σ 0)

def FormPartLocalHeckeAction : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU)
      (ψ : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))),
      (∀ h, IsTwistedHeckeOperator W0 f cc h (ψ h)) → ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ (hh : RamifiedHeckeFunction D c W0), IsSupportedAtPlace₂ hh w →
        ∀ a : Ql B.p, (∀ σ, ArtinGalois.Aut.Loc w φ σ → ActsByH hh w σ a) →
          ∀ z ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (ψ hh)) z = a • z
def H0_bern_N2 : Prop := LiftIn → MuZero → FormDim → SpecializedCohomologyLowDegrees → CmpHIn → BernLocIn → FormPartLocalHeckeAction → H0_bern
def UnramifiedHeckeAction : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ (h : RamifiedHeckeFunction D c W0) (u : c.O), u ≠ 0 →
    (∀ g, ((atW D w g ∈ IntegralGeneralLinear₃ D w ∧ ∀ v, v ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g ∈ Ucg (D := D) v) ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g = 1)) → h.h g = u) ∧
      (¬ (atW D w g ∈ IntegralGeneralLinear₃ D w ∧ ∀ v, v ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g ∈ Ucg (D := D) v) ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g = 1)) → h.h g = 0)) →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU)
      (ψ : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))),
      (∀ h, IsTwistedHeckeOperator W0 f cc h (ψ h)) → ((∃ z ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (ψ h)) z ≠ 0) ↔ UnrAt w φ)
def BernsteinOfUnramifiedHeckeAction : Prop := LiftIn → MuZero → CmpHIn → UnramifiedHeckeAction → ComplexBernsteinProperty
section opl
open ArtinGalois.ParahoricJacquetModule
open Polynomial
def CmpOpL : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → IsForm n χ φ → EvF n χ φ f →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∃ o : LevelOperatorChoice W0 f cc πU, ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (j : ℕ) (s : Ql B.p),
        (j ≤ B.b + 1 → (∀ u ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (o.P w j)) u = s • u) →
          ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β,
            matrixFamilyAtPoint (f.comp (prT D c n)) (fun k => C.opL k w.1 true j D.β) *ᵥ x - s • x ∈ C.Bc (f.comp (prT D c n)) D.β) ∧
        (j ≤ B.b → (∀ u ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (o.M w j)) u = s • u) →
          ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β,
            matrixFamilyAtPoint (f.comp (prT D c n)) (fun k => C.opL k w.1 false j D.β) *ᵥ x - s • x ∈ C.Bc (f.comp (prT D c n)) D.β)

def HeckeEigenlineAtAuxPlace : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    n ≠ 0 → IsOfFinOrder χ.μ → IsForm n χ φ → EvF n χ φ f →
    ∀ i (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w (D.q i n) → ∀ (hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w),
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (e : LocalCorrespondence.Ext (lf (D.q i n)) (lf w)) (Φ : (lf w).W) U,
      e.Over → ((ar (lf w) Φ : (lf w).Kˣ) : (lf w).K) = e.f (D.unif i n) → Blocks r Φ φ U →
    ∃ (σ : LocalCorrespondence.Irr (lf w) (2 * B.b + 1)) (χq : (lf w).K →*₀ ℂ),
      σ.Generic ∧ ArtinGalois.CyclicBaseChangeInputs.IsChi 1 (ar (lf w) Φ) χq ∧ ‖B.iC.symm ((lf w).q : ℂ) - 1‖ < 1 ∧
      (∃ U' : Fin (2 * B.b + 1) → LocalCorrespondence.WD (lf w) 1, LocalCorrespondence.WD.IsSum U' 0 (r (lf w) _ σ) ∧
        ∀ k : Fin (2 * B.b + 1), (k.val < B.b + 1 → (U' k).Unr ∧ ‖B.iC.symm ((U' k).ρ Φ 0 0) - 1‖ < 1) ∧
          (B.b + 1 ≤ k.val → (∀ g, LocalCorrespondence.LF.deg g = 0 → (U' k).ρ g 0 0 = χq (ar (lf w) g : (lf w).K)) ∧ (U' k).N = 0 ∧
            ‖B.iC.symm ((U' k).ρ Φ 0 0) + 1‖ < 1)) ∧
      ((r (lf w) _ σ).ρ Φ).charpoly.roots = (Finset.univ : Finset (Fin D.N)).val.map
        (fun j => if PlaceLiesAbove w (D.qt i n) then (U j).ρ Φ 0 0 else ((U j).ρ Φ 0 0)⁻¹) ∧
      ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
        ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ o : LevelOperatorChoice W0 f cc πU,
          let Sel : Set σ.V := {v | v ∈ InvertiblePartEigenspace σ (B.b + 1) 1 (ar (lf w) Φ) χq ∧ ∃ cp cm : ℕ → ℂ,
            RootsCong B.iC ((lf w).q : ℝ) (B.b + 1) (fun j => ((j : ℝ) * (j - 1) / 2 - j * B.b)) cp 1 ∧
            RootsCong B.iC ((lf w).q : ℝ) B.b (fun j => ((j : ℝ) * (j + 1) / 2)) cm (-1) ∧
            (∀ j, 1 ≤ j → j ≤ B.b + 1 → GEv (hkJ σ (B.b + 1) χq (ArtinGalois.CyclicBaseChangeInputs.lp j (ar (lf w) Φ))) (cp j) v) ∧
            (∃ cz : ℂ, cz ≠ 0 ∧ GEv (centralBlockOperator σ (B.b + 1) (ar (lf w) Φ)) cz v ∧ ∀ j, 1 ≤ j → j ≤ B.b →
              GEv (hkJ σ (B.b + 1) χq (ArtinGalois.CyclicBaseChangeInputs.lp (B.b + 1) (ar (lf w) Φ) * ArtinGalois.CyclicBaseChangeInputs.lm (B.b + 1) j (ar (lf w) Φ)))
                (cz * cm j) v) ∧ cp 0 = 1 ∧ cm 0 = 1}
          Module.finrank ℂ (Submodule.span ℂ Sel) = 1 →
          ∀ v ∈ Sel, v ≠ 0 → ∀ cp cm : ℕ → ℂ, cp 0 = 1 → cm 0 = 1 →
            (∀ j, 1 ≤ j → j ≤ B.b + 1 → GEv (hkJ σ (B.b + 1) χq (ArtinGalois.CyclicBaseChangeInputs.lp j (ar (lf w) Φ))) (cp j) v) →
            GEv (centralBlockOperator σ (B.b + 1) (ar (lf w) Φ)) (cp (B.b + 1)) v →
            (∀ j, 1 ≤ j → j ≤ B.b →
              GEv (hkJ σ (B.b + 1) χq (ArtinGalois.CyclicBaseChangeInputs.lp (B.b + 1) (ar (lf w) Φ) * ArtinGalois.CyclicBaseChangeInputs.lm (B.b + 1) j (ar (lf w) Φ)))
                (cp (B.b + 1) * cm j) v) →
            (∀ j, j ≤ B.b + 1 → ∀ u ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (o.P ⟨w, hR⟩ j)) u = B.iC.symm (cp j) • u) ∧
            ∀ j, j ≤ B.b → ∀ u ∈ UnitPartEigenspace o D.β,
              cohomologyEndomorphism D.β (cochainMapOfHom D (o.M ⟨w, hR⟩ j)) u = B.iC.symm (cp (B.b + 1) * cm j) • u
end opl
def AuxPlaceOperatorOfHeckeEigenline : Prop := CmpOpL → HeckeEigenlineAtAuxPlace → ArtinGalois.ParahoricJacquetModule.L4 → ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet → ArtinGalois.ParahoricJacquetModule.TwoBlockEigenspaceLine → ComplexAuxPlaceOperatorProperty
end ArtinGalois.Fam
