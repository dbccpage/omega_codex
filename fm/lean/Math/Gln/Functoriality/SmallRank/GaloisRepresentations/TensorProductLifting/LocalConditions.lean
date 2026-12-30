import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Steinberg
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CoefficientFields

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m : ℕ} {W : World m} {X : Ext W} {J : ℕ}

def W0 (W : World m) : World m := { W with sim := fun _ _ _ _ _ _ => True }

theorem inputs_of_liftingAssumptions (P : MaassForm.ExplicitHypotheses.CitedGaloisHypotheses W) (O : LiftingAssumptions W X J) : W.AutomorphyTheorems :=
  { P.printed with seed := O.seed }

theorem compat_baseWorld (C : W.GaloisRepCompatibility) : (W0 W).GaloisRepCompatibility := { C with }
theorem citedInputs_baseWorld (C : W.AutomorphyTheorems) : (W0 W).AutomorphyTheorems := { C with }

theorem local_zero_of_liftingAssumptions (hm : 1 ≤ m) (nt : NumberTheoryFacts) (P : MaassForm.ExplicitHypotheses.CitedGaloisHypotheses W) (O : LiftingAssumptions W X J) :
    (W0 W).Local (fun _ => 0) :=
  { P.loc with
    lemma71 := O.lemma71
    prop72 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    prop73 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    sim_unr := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    connects_of_fontaineLaffaille := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    sim_res := fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    st_lift := ST.st_lift (W := W) hm nt.kummer P.loc
    st_of_simB := ST.steinberg_of_simB₂ (W := W) hm P.compat (inputs_of_liftingAssumptions P O) P.loc O.steinbergDeformation
    st_irr := ST.st_irr (W := W) P.compat P.loc }

end TensorProductLifting
