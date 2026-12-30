import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.ConjugateValue
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

namespace PadicSections
namespace K

open B V

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] {l : ℕ} {f : F}

theorem ClPerfRes_mem (c : ClPerf_Cov k F F' l f) (P' : HPlace k F') (a : F) :
    algebraMap F F' a ∈ P'.1 ↔ a ∈ (c.res P').1 := by
  have h := (c.hres P').1
  unfold PlaceLiesOver₅ at h
  rw [← h, ValuationSubring.mem_comap]

theorem ClPerfRes_lt (c : ClPerf_Cov k F F' l f) (P' : HPlace k F') (a : F) :
    P'.1.valuation (algebraMap F F' a) < 1 ↔ (c.res P').1.valuation a < 1 := by
  rw [S3ValT.vlt, S3ValT.vlt, ← map_inv₀, ClPerfRes_mem c, map_eq_zero]

theorem ClPerfRes_val (c : ClPerf_Cov k F F' l f) (P' : HPlace k F') (a : F) (x : k) :
    IsValueAtPlace P' (algebraMap F F' a) x ↔ IsValueAtPlace (c.res P') a x := by
  unfold IsValueAtPlace
  rw [IsScalarTower.algebraMap_apply k F F', ← map_sub, ClPerfRes_lt c]

theorem ClPerfRes_uniq {K E : Type} [Field K] [Field E] [Algebra K E] (V : HPlace K E) (a : E)
    (x x' : K) (hx : IsValueAtPlace V a x) (hx' : IsValueAtPlace V a x') : x = x' := by
  by_contra hne
  have h1 : V.1.valuation (algebraMap K E (x' - x)) < 1 := by
    have : algebraMap K E (x' - x) = (a - algebraMap K E x) - (a - algebraMap K E x') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt hx hx')
  rw [coverPlace_valuation_const_eq_one V _ (sub_ne_zero.2 (Ne.symm hne))] at h1
  exact lt_irrefl _ h1

end K
end PadicSections
