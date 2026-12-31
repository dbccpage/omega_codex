import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.OneLevel
set_option autoImplicit false
open NumberField IsDedekindDomain Filter ArtinSoluble ArtinSoluble.Z Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ZCoh
def TwistedCohomologyAtShift (L : NumberFieldOddRank) (x : ℝ) : Prop :=
  ∀ (wt : (L.K →+* ℂ) → Fin L.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin L.N) L.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form L.K) (A : RamanujanSelberg.Pl L.K → Multiset ℂ) (hn : f.n = L.N), Lev L U Uw S → ArtinGalois.Aut.Sph f.φ →
  RegAlgX L f x → (∀ w ∉ S, ∃ a, RamanujanSelberg.Sat w f.φ a ∧ A w = shift L w x a) → (∃ i, GeneralisedEigenspace L U σ S A i ≠ ⊥) →
  (∀ i < β L, GeneralisedEigenspace L U σ S A i = ⊥) ∧ (∀ d, DimFix L Uw (hn ▸ f.φ) d → Module.finrank ℂ (GeneralisedEigenspace L U σ S A (β L)) = d) ∧
  ∀ W : Submodule ℂ (HcV L U σ (β L)), W ≤ GeneralisedEigenspace L U σ S A (β L) →
    (∀ T, HkS L U σ S (β L) T → ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = GeneralisedEigenspace L U σ S A (β L)
def TwistedCohomologyIffAllShifts : Prop := ∀ L : NumberFieldOddRank, (∀ x, TwistedCohomologyAtShift L x) ↔ TwistedCohomologyAllShifts L
def IntegralShiftOfNormTwist : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], UntwistedCohomologyOver L → ∀ m : ℤ, TwistedCohomologyAtShift L m
def HalfShiftOfHeckeTwist : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], HalfChar L → (∀ m : ℤ, TwistedCohomologyAtShift L m) → ∀ m : ℤ, TwistedCohomologyAtShift L (m + 1 / 2)
def ClozelPurityShift : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K] (f : RamanujanSelberg.Form L.K) (x : ℝ), f.n = L.N → ArtinGalois.Aut.Sph f.φ →
  RegAlgX L f x → ∃ m : ℤ, 2 * x = m
def NoHalfInt : Prop := ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K] (f : RamanujanSelberg.Form L.K) (x : ℝ), f.n = L.N → ArtinGalois.Aut.Sph f.φ →
  RegAlgX L f x → ¬ HalfChar L → ∃ m : ℤ, x = m
def TwistedCohomologyOfPurity : Prop := ClozelPurityShift → NoHalfInt → (∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K] (m : ℤ), TwistedCohomologyAtShift L m) →
  (∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K] (m : ℤ), HalfChar L → TwistedCohomologyAtShift L (m + 1 / 2)) → ∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], TwistedCohomologyAllShifts L
end ArtinGalois.ZCoh

namespace ArtinGalois.GLnCohomologyOccurrence
open ArtinGalois.ZCoh ArtinGalois.Z
def FormVecS : Prop := ∀ π : Form, ArtinGalois.ZZ.IsOverTotallyComplexField π → ∃ g : RamanujanSelberg.Form π.K, g.n = π.f.n ∧ SameRep π g ∧
  ArtinGalois.Aut.Sph g.φ ∧ RegAlgX (kn π) g π.x ∧
  (∀ s : π.K →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter s g.φ ((π.weights s).val.map fun k : ℤ => (k : ℂ) - π.x)) ∧
  (∀ v : QPlace, π.Unr v → ∃ a, RamanujanSelberg.Sat (π.pl v) g.φ a) ∧
  (∀ w : RamanujanSelberg.Pl π.K, ∃ J : Subgroup (GL (Fin g.n) (w.adicCompletion π.K)), IsOpen (J : Set (GL (Fin g.n) (w.adicCompletion π.K))) ∧
    J ≤ RamanujanSelberg.KO w g.n ∧ ∀ k ∈ J, ∀ h, g.φ (h * RamanujanSelberg.finitePlaceEmbedding w k) = g.φ h) ∧
  ∀ w : RamanujanSelberg.Pl π.K, ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) g.n, ArtinGalois.Aut.Loc w g.φ σ
def FormVecW : Prop := FormVecS → FormVec
def OccurrenceIntegralLevel : Prop := ∀ π : Form, ArtinGalois.ZZ.IsOverTotallyComplexField π → ∀ (S : Set (RamanujanSelberg.Pl π.K)) (w₀ : RamanujanSelberg.Pl π.K) (A : RamanujanSelberg.Pl π.K → Multiset ℂ),
  S.Finite → w₀ ∈ S → (∀ w ∉ S, (A w).card = π.f.n ∧ π.euler w = ofRoots (A w) ∧ ∃ v, π.pl v = w ∧ π.Unr v) →
  ∃ (U : Subgroup (FiniteAdelicGL₁₂ (kn π))) (Uw : ∀ w : RamanujanSelberg.Pl π.K, Subgroup (GL (Fin π.f.n) (w.adicCompletion π.K))),
    Lev (kn π) U Uw S ∧ (∀ w, Uw w ≤ RamanujanSelberg.KO w π.f.n) ∧ (∀ k ∈ Uw w₀, IsOfFinOrder k → k = 1) ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (σ : Representation ℂ (GL (Fin π.f.n) π.K) V),
      ArtinGalois.RCt.IsWt (wtOf π) σ ∧ GeneralisedEigenspace (kn π) U σ S A (β (kn π)) ≠ ⊥
def OccurrenceIntegralLevelOfSomeDegree : Prop := (∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], OccurrenceSomeDegree L) → (∀ (L : NumberFieldOddRank) [IsTotallyComplex L.K], TwistedCohomologyAllShifts L) →
  FormVecS → UnrSat → TotallyComplexOfForm → OccurrenceIntegralLevel
def ClassExJ2 : Prop := OccurrenceIntegralLevel → ArtinGalois.ZZ.ModelEx → ArtinGalois.ZZ.LatEx → ArtinGalois.ZZ.LocWell → ArtinGalois.ZZ.ClassEx
def ModelJ : Prop := ArtinGalois.ZZ.ModelEx ↔ ModelExC
end ArtinGalois.GLnCohomologyOccurrence
