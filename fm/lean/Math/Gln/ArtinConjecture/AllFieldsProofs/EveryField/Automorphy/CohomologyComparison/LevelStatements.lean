import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Ch ArtinAllFields.Cx CategoryTheory

def dualTwistLevel {p N : ℕ} {E : CharactersWithLocalConditions.Fld} [NumberField E] (X : Side p E) (T : Set (Pl E)) (J : Subgroup (GA E N)) :
    ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N) :=
  ArithmeticGroupCohomology.Level.triv ℂ ((J ⊔ (cong p E N).map (part Tᶜ)).map X.nat)

def DualTwist : Prop := ∀ (p N : ℕ) [Fact p.Prime] (E : CharactersWithLocalConditions.Fld) [NumberField E] (X : Side p E) (T : Set (Pl E))
  (J : Subgroup (GA E N)) (W : Rep.{0} ℂ J) (ιc : PadicAlgCl p ≃+* ℂ),
  (∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) → ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J → AlgAtF E ιc J W →
  ∀ σ ⊆ Finset.Ioo 0 N, ∃ (d : ℕ) (W' : ArithmeticGroupCohomology.GLq E N →* Matrix (Fin d) (Fin d) ℂ), ArtinGalois.RCt.IsAlgebraicRepresentationGL W' ∧
  ∀ (Sj : Finset (AdelicSymplecticBasics.Pl E)) (ι : Type) (v : ι → AdelicSymplecticBasics.Pl E) (k : ι → ℕ), (∀ j, v j ∉ Sj) → (∀ j, v j ∉ T) →
  (∀ w ∈ T, w ∈ Sj) →
  ∀ (hs : ∀ (γ : GeneralLinearOver E N), ∀ f ∈ compactIndMaximalTame p E N T J W, (X.sys (compactIndMaximalTame p E N T J W) ∅).ρ γ f ∈ compactIndMaximalTame p E N T J W)
    (hl : ∀ j, ∃ g : compactIndMaximalTame p E N T J W →ₗ[ℂ] compactIndMaximalTame p E N T J W, ∀ f : compactIndMaximalTame p E N T J W,
      (g f : GA E N → W) = hk (N := N) v k j f)
    (a : (dualTwistLevel (N := N) X T J).Act (AutomorphicCohomology.TS Sj N)), AutomorphicCohomology.IsSph a → ∀ (n : ℕ) (t : FreeAlgebra ℂ ι),
  (∀ x : AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep (W'.comp (AutomorphicCohomology.standardParabolic E N σ).subtype)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E N).comp (AutomorphicCohomology.standardParabolic E N σ).subtype) n,
      psi (N := N) Sj v k t • x = 0) →
  CoK (parabolicSubmoduleRep X (compactIndMaximalTame p E N T J W) σ hs) (hEnd (compactIndMaximalTame p E N T J W) (hk v k) hl t) n

def Average : Prop := ∀ (p N : ℕ) [Fact p.Prime] (E : CharactersWithLocalConditions.Fld) [NumberField E] (X : Side p E) (T : Set (Pl E))
  (J : Subgroup (GA E N)), (∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) → ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J →
  ∃ m : AdelicSymplecticBasics.Pl E → ℕ, (∀ w : AdelicSymplecticBasics.Pl E, (p : NumberField.RingOfIntegers E) ∉ w.asIdeal → m w = 0) ∧
  ∀ (σ : Finset ℕ) (d : ℕ) (W' : ArithmeticGroupCohomology.GLq E N →* Matrix (Fin d) (Fin d) ℂ) (Sj : Finset (AdelicSymplecticBasics.Pl E)), (∀ w ∈ T, w ∈ Sj) →
  ∀ (aP : (AutomorphicCohomology.principalLevel₂ N m).Act (AutomorphicCohomology.TS Sj N)) (aJ : (dualTwistLevel (N := N) X T J).Act (AutomorphicCohomology.TS Sj N)), AutomorphicCohomology.IsSph aP → AutomorphicCohomology.IsSph aJ →
  ∀ (n : ℕ) (t : AutomorphicCohomology.TS Sj N),
  (∀ x : AutomorphicCohomology.coefficientCohomology aP (AutomorphicCohomology.matRep (W'.comp (AutomorphicCohomology.standardParabolic E N σ).subtype)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E N).comp (AutomorphicCohomology.standardParabolic E N σ).subtype) n,
      t • x = 0) →
  ∀ x : AutomorphicCohomology.coefficientCohomology aJ (AutomorphicCohomology.matRep (W'.comp (AutomorphicCohomology.standardParabolic E N σ).subtype)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E N).comp (AutomorphicCohomology.standardParabolic E N σ).subtype) n,
      t • x = 0

def SphExistJ : Prop := ∀ (p N : ℕ) [Fact p.Prime] (E : CharactersWithLocalConditions.Fld) [NumberField E] (X : Side p E) (T : Set (Pl E))
  (J : Subgroup (GA E N)) (Sj : Finset (AdelicSymplecticBasics.Pl E)), (∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) →
  ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J → (∀ w ∈ T, w ∈ Sj) → ∃ a : (dualTwistLevel (N := N) X T J).Act (AutomorphicCohomology.TS Sj N), AutomorphicCohomology.IsSph a

def CohBridgeJ : Prop := DualTwist → Average → SphExistJ → CohBridge

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
