import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.CoinvariantsSequence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem exists_hs_double {R G Q : Type} [CommRing R] [IsNoetherianRing R] [Group G] [Group Q] (f : G →* Q)
    (su : Function.Surjective f) (hk : FinHom R f.ker) (hq : FinHom R Q) (A : Rep.{0} R G) (fa : Module.Finite R A) :
    ∃ D : HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ),
      (∀ a b : ℕ, Module.Finite R (E2 D a b)) ∧
        ∀ n : ℕ, Nonempty ((D.total (ComplexShape.down ℕ)).homology n ≅ groupHomology A n) :=
  HochschildSerreOneColumnComplex.exists_double_of_fin A (HochschildSerreOneColumnComplex.fin_G f.ker A fa hk
    (HochschildSerreOneColumnComplex.finHom_of_equiv (QuotientGroup.quotientKerEquivOfSurjective f su) hq))

end ArtinAllFieldsProofs.NeatLevelResolution
