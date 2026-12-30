import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.LevelStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison.LevelAveraging₂
open ArtinAllFields.Ch ArtinAllFields.Cx CategoryTheory
open ArtinAllFieldsProofs.EfAuto.CohomologyComparison

def AvgKill : Prop := ∀ {T 𝒢 Γ : Type} [CommRing T] [Algebra ℂ T] [Group 𝒢] [Group Γ] {M : Type} [AddCommGroup M]
  [Module ℂ M] (K₁ K₂ : Subgroup 𝒢), K₂ ≤ K₁ → Finite (K₁ ⧸ K₂.subgroupOf K₁) →
  ∀ (a₁ : (ArithmeticGroupCohomology.Level.triv ℂ K₁).Act T) (a₂ : (ArithmeticGroupCohomology.Level.triv ℂ K₂).Act T),
  (∀ t, ∀ f ∈ ArithmeticGroupCohomology.Level.sub M (ArithmeticGroupCohomology.Level.triv ℂ K₁), ArithmeticGroupCohomology.transl M (a₁.op t) f = ArithmeticGroupCohomology.transl M (a₂.op t) f) →
  ∀ (ρ : Representation ℂ Γ M) (ι : Γ →* 𝒢) (n : ℕ) (t : T),
  (∀ x : AutomorphicCohomology.coefficientCohomology a₂ ρ ι n, t • x = 0) → ∀ x : AutomorphicCohomology.coefficientCohomology a₁ ρ ι n, t • x = 0

def AverageHeckeCompatibility : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ) (Sj : Finset (AdelicSymplecticBasics.Pl E))
  (K₁ K₂ : Subgroup (ArithmeticGroupCohomology.GLa E N)), K₂ ≤ K₁ →
  ∀ (a₁ : (ArithmeticGroupCohomology.Level.triv ℂ K₁).Act (AutomorphicCohomology.TS Sj N)) (a₂ : (ArithmeticGroupCohomology.Level.triv ℂ K₂).Act (AutomorphicCohomology.TS Sj N)),
  AutomorphicCohomology.IsSph a₁ → AutomorphicCohomology.IsSph a₂ → ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (t : AutomorphicCohomology.TS Sj N),
  ∀ f ∈ ArithmeticGroupCohomology.Level.sub M (ArithmeticGroupCohomology.Level.triv ℂ K₁), ArithmeticGroupCohomology.transl M (a₁.op t) f = ArithmeticGroupCohomology.transl M (a₂.op t) f

def AvgLevel : Prop := ∀ (p N : ℕ) [Fact p.Prime] (E : CharactersWithLocalConditions.Fld) [NumberField E] (X : Side p E) (T : Set (Pl E))
  (J : Subgroup (GA E N)), (∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) → ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J →
  ∃ m : AdelicSymplecticBasics.Pl E → ℕ, (∀ w : AdelicSymplecticBasics.Pl E, (p : NumberField.RingOfIntegers E) ∉ w.asIdeal → m w = 0) ∧
    (AutomorphicCohomology.principalLevel₂ N m).K ≤ (dualTwistLevel (N := N) X T J).K ∧
    Finite ((dualTwistLevel (N := N) X T J).K ⧸ (AutomorphicCohomology.principalLevel₂ N m).K.subgroupOf (dualTwistLevel (N := N) X T J).K)

def AverageJ : Prop := AvgKill → AverageHeckeCompatibility → AvgLevel → Average

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison.LevelAveraging₂
