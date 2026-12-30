import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.LevelStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Ch ArtinAllFields.Cx

def CompactOpenZariskiDensity : Prop := ∀ (p N : ℕ) [Fact p.Prime] (E : CharactersWithLocalConditions.Fld) [NumberField E] (T : Set (Pl E)) (J : Subgroup (GA E N))
  (ιc : PadicAlgCl p ≃+* ℂ) (m : ℕ) (σ : Fin m → (ArtinSoluble.Z.K.Af E →+* PadicAlgCl p))
  (P : MvPolynomial (Fin m × Fin N × Fin N) ℂ),
  (∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) → ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J → (∀ i, Continuous (σ i)) →
  (∀ j ∈ J, MvPolynomial.eval (fun z => ιc (σ z.1 ((j : GA E N).val z.2.1 z.2.2))) P = 0) →
  ∀ g : GA E N, MvPolynomial.eval (fun z => ιc (σ z.1 ((g : GA E N).val z.2.1 z.2.2))) P = 0

def DualTwistOfDensity : Prop := CompactOpenZariskiDensity → DualTwist

def DualTwistOfDensityAndReduction : Prop := CompactOpenZariskiDensity → DualTwistOfDensity → DualTwist

theorem dualTwistOfDensityAndReduction_holds : DualTwistOfDensityAndReduction := fun f r => r f

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
