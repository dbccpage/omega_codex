import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.TwoDiscriminants.Separation

namespace NonPolarizableAndCovers

theorem coprimePairReduction_proof : CoprimePairReduction := by
  intro h4 h5 n h hh Y _ p hp hfin hY
  cases n with
  | zero => exact exists_relPrimeAway_discriminants_zero h p hp hfin hY
  | succ m => exact exists_relPrimeAway_discriminants_succ h4 h5 h hh p hp hfin hY

end NonPolarizableAndCovers
