import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.MinpolyCoefficients
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.MonicRoot
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.RankOneMaximal
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.PolynomialOfPlaces
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.UniqueExtension
noncomputable section
open Classical Polynomial
namespace PadicSections.G.NoDefectTranscendence
open PadicSections.B PadicSections.V IsLocalRing PadicSections.G.GaussPlaceIntegrality

theorem val_one_of {E : Type} [Field E] (W : ValuationSubring E) {z : E} (hz : z ≠ 0) (h1 : z ∈ W) (h2 : z⁻¹ ∈ W) :
    W.valuation z = 1 := by
  have hU : IsUnit (⟨z, h1⟩ : W) :=
    ⟨⟨⟨z, h1⟩, ⟨z⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hz), Subtype.ext (inv_mul_cancel₀ hz)⟩, rfl⟩
  exact (W.valuation_eq_one_iff _).mp hU

theorem eval₂_mem {R E : Type} [CommRing R] [Field E] (W : ValuationSubring E) (f : R →+* E) (q : R[X])
    (hc : ∀ i, f (q.coeff i) ∈ W) (x : E) (hx : x ∈ W) : q.eval₂ f x ∈ W := by
  rw [eval₂_eq_sum_range]
  exact W.sum_mem (fun i _ => W.mul_mem _ _ (hc i) (W.pow_mem hx i))

theorem trans_of {k E Fb : Type} [Field k] [Field E] [Algebra k E] {u : ValuationSubring k} [Field Fb]
    [Algebra (ResidueField u) Fb] (G : GoodRed k u E Fb) (hk : IsAlgClosed k) (x : E) (hx : G.NoDefectBy x) :
    Transcendental k x := by
  intro hal
  have hint : IsIntegral k x := hal.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k x hdeg
  have hcu : c ∈ u := (G.int_iff c).1 hx.1
  apply hx.2.1
  have : G.red (algebraMap k E c) = algebraMap (ResidueField u) Fb (residue u ⟨c, hcu⟩) := by
    rw [PadicSections.V.Defs_red_mem G ((G.int_iff c).2 hcu)]; exact G.res_const c hcu
  rw [this]; exact isAlgebraic_algebraMap _

end PadicSections.G.NoDefectTranscendence
