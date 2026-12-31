import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.AcyclicEnds
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}

theorem quasiIso_incl [NeZero n] (lev : IsLev p S) (nil : IsNilpotent (p : R)) : IsQuasiIsomorphism (incl n R X S) := AcyclicEnds.qis nil

end ArtinAllFields.Zeta.DualThetaLift
