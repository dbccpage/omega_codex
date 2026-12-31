import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.SimpleRootUniqueness
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.GaloisConjugatePlaces

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem apply_simple_root_eq_of_places {N A : Type} [Field N] [Field A] (Q Q' : ValuationSubring N) (σ : N ≃+* N)
    (hσ : ∀ x, σ x ∈ Q' ↔ x ∈ Q) (αA : A →+* N) (hfixA : ∀ a, σ (αA a) = αA a)
    (hA : ∀ a, αA a ∈ Q) (hA' : ∀ a, αA a ∈ Q') (p : N[X]) (hpσ : ∀ i, σ (p.coeff i) = p.coeff i)
    (hpQ : ∀ i, p.coeff i ∈ Q') {r : N} (hr : p.eval r = 0) {a d : A}
    (hrQ : Q.valuation (r - αA a) < 1) (hrQ' : Q'.valuation (r - αA a) < 1) (hd : d ≠ 0)
    (hder : Q'.valuation (p.derivative.eval r - αA d) < 1) : σ r = r := by
  have hmap : p.map (σ : N →+* N) = p := Polynomial.ext fun i => by
    rw [Polynomial.coeff_map]; exact hpσ i
  have hr2 : p.eval (σ r) = 0 := by
    have : σ (p.eval r) = (p.map (σ : N →+* N)).eval (σ r) := by
      rw [Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (p := p) (σ : N →+* N) r).symm
    rw [hmap] at this
    rw [← this, hr, map_zero]
  have h1 : r ∈ Q' := mem_of_valuation_sub_const_lt_one Q' αA hA' hrQ'
  have h2 : σ r ∈ Q' := (hσ _).2 (mem_of_valuation_sub_const_lt_one Q αA hA hrQ)
  have hdd : Q'.valuation (σ r - r) < 1 := by
    have e : σ r - r = σ (r - αA a) - (r - αA a) := by rw [map_sub, hfixA]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (valuation_ringEquiv_lt_one_of_mem_iff σ hσ hrQ) hrQ')
  have hu : Q'.valuation (p.derivative.eval r) = 1 := valuation_eq_one_of_sub_const_lt_one₃ Q' αA hA' hd hder
  exact (root_eq_of_congr_of_derivative_unit Q' p hpQ h1 h2 hr hr2 hdd hu).symm

end G
end PadicSections
