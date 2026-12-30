import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.BivariatePolynomial
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.QuotientValues

noncomputable section

namespace PadicSections
namespace G
namespace RationalFunctionEmbedding

open Polynomial HE

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (e : k →+* RatFuncZModClosure p)

def phi : k[X] →+* RatFuncZModClosure p := eval₂RingHom e (cX p)

theorem phi_inj (he : ∀ c, e c ∈ LineArithmeticStep.kA p) : Function.Injective (phi e) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hP : f.map e ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).2 hne
  have hc : ∀ n, (f.map e).coeff n ∈ FrobeniusPeriodicSubfield.sub (F := RatFuncZModClosure p) p := by
    intro n; rw [coeff_map]; exact he _
  have hx : (f.map e).eval (cX p) = 0 := by
    rw [eval_map]; exact hf
  exact QuotientConstantValues.cX_notMem_kA p (FrobeniusPeriodicSubfield.mem_of_root p hP hc hx)

def lift (he : ∀ c, e c ∈ LineArithmeticStep.kA p) : RatFunc k →+* RatFuncZModClosure p :=
  RatFunc.liftRingHom (phi e) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (phi_inj e he))

theorem lift_alg (he : ∀ c, e c ∈ LineArithmeticStep.kA p) (f : k[X]) :
    lift e he (algebraMap k[X] (RatFunc k) f) = phi e f := by
  have := RatFunc.liftRingHom_apply_div (phi e)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (phi_inj e he)) f 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

theorem mem_range (he : ∀ c, e c ∈ LineArithmeticStep.kA p) (r : RatFunc (ZMod p)) :
    algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) r ∈ (lift e he).fieldRange := by
  have hX : cX p ∈ (lift e he).fieldRange :=
    ⟨algebraMap k[X] (RatFunc k) X, by rw [lift_alg]; simp [phi]⟩
  have polarization_condition : ∀ f : (ZMod p)[X], algebraMap (ZMod p)[X] (RatFuncZModClosure p) f ∈ (lift e he).fieldRange := by
    intro f
    rw [← eval_map_eq_algebraMap_polynomial, eval_map, eval₂_eq_sum_range]
    refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ (Subfield.pow_mem _ hX i)
    obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (f.coeff i)
    rw [← hn, map_natCast]
    exact natCast_mem _ n
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := (ZMod p)[X]) r
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact Subfield.div_mem _ (polarization_condition x) (polarization_condition y)

def iota (he : ∀ c, e c ∈ LineArithmeticStep.kA p) : RatFunc (ZMod p) →+* RatFunc k :=
  (lift e he).rangeRestrictFieldEquiv.symm.toRingHom.comp
    ((algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).codRestrict (lift e he).fieldRange (mem_range e he))

theorem iota_spec (he : ∀ c, e c ∈ LineArithmeticStep.kA p) (r : RatFunc (ZMod p)) :
    lift e he (iota e he r) = algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) r := by
  simp [iota]

end RationalFunctionEmbedding
end G
end PadicSections
