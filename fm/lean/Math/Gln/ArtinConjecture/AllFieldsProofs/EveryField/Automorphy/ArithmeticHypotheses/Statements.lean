import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L

def FieldEq : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (K : DworkFamily.St.Fld) [NumberField K],
  D.K.K = LimitField.ofField p K → 𝔫.fld = K

def FixedCover : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (S : D.K.Lev), S.IsDeep →
  (∀ i : FixedTameHeckeIndex S, (p : NumberField.RingOfIntegers (UnderlyingNumberField 𝔫)) ∉ (Sh.FieldType₂.under 𝔫.fld i.1.1).asIdeal) ∧
  ∀ w : ArtinAllFields.Cx.Pl (UnderlyingNumberField 𝔫), (p : NumberField.RingOfIntegers (UnderlyingNumberField 𝔫)) ∉ w.asIdeal →
    ∃ P : QPlace, Sh.FieldType₂.under 𝔫.fld P = w ∧ D.K.prime (Place.ofQ p P) ∉ S.primes

def FrobMatch : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (S : D.K.Lev)
  (x : D.K.G → ArtinAllFields.Gal.Mat (2 * D.b) (PadicAlgCl p)) (ι : PadicAlgCl p ≃+* ℂ) (r : DworkFamily.St.Rep p (2 * D.b + 1)),
  IsLiftQ x → (∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1) → (∀ a, D.B.ι (ι a) = a) →
  DworkFamily.St.IsRep 𝔫.fld r → (∀ g : D.K.G, x g = r (toAbsoluteGalois p g)) → ∀ i : FixedTameHeckeIndex S,
  ι (θx S x i) = (-1 : ℂ) ^ i.2 * (Ideal.absNorm (Sh.FieldType₂.under 𝔫.fld i.1.1).asIdeal : ℂ) ^ i.2.choose 2 *
    cGal ι 𝔫.fld r (Sh.FieldType₂.under 𝔫.fld i.1.1) i.2

def SphExist : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (N : ℕ) (m : AdelicSymplecticBasics.Pl E → ℕ)
  (Sj : Finset (AdelicSymplecticBasics.Pl E)), (∀ v ∉ Sj, m v = 0) → ∃ a : (AutomorphicCohomology.principalLevel₂ N m).Act (AutomorphicCohomology.TS Sj N), AutomorphicCohomology.IsSph a

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
