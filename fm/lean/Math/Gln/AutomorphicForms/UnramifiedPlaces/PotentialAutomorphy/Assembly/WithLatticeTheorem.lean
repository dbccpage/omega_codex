import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.FromLatticeTheorem
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.WeylFormulas

namespace UnramifiedPlaces
open GeneralLinearForms

theorem potential_of_rigid (rig : PotentialAutomorphy.Rigid) (t : AdelicTransferComparison.Transfers) : Descent.Potential := PotentialAutomorphy.potential PotentialAutomorphy.lattice rig t

theorem existence_of_rigid (rig : PotentialAutomorphy.Rigid) (t : AdelicTransferComparison.Transfers) (F : Type) [Field F] [NumberField F] : ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F :=
  PotentialAutomorphy.existence PotentialAutomorphy.lattice rig t F

end UnramifiedPlaces
