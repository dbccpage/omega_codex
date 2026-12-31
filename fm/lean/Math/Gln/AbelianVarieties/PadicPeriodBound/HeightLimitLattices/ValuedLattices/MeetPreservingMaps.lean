import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings

namespace HeightLimitLattices
open AbcFoundations

theorem mapBox : MapBox := by
  intro N _ W _ f hv ht x y h
  have e : dist (Fil.mapVal f hv ht x) (Fil.mapVal f hv ht y) = dist x y := by
    have h' : ∀ a b, f (y.step a ⊓ x.step b) = f (y.step a) ⊓ f (x.step b) := fun a b => by
      rw [inf_comm, h, inf_comm]
    simp only [Fil.dist_def, Fil.ell, ValLat.rel, Fil.mapVal_step, ← h, ← h', hv]
  exact ⟨e, Fil.mapVal_box_of_dist f hv ht e⟩

end HeightLimitLattices
