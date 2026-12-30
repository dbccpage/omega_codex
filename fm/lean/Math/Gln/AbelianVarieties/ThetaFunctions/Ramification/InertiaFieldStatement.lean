import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace Five

def InertiaField : Prop :=
  ∀ (k : Fld) [NumberField k] (p : ℕ) [Fact p.Prime] (e : Qb →+* PadicAlgCl p) (z : Qb),
    (∀ g : Gal k, IsFrob e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end Five
