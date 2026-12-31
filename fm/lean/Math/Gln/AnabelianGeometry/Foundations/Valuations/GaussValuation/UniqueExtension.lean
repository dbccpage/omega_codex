import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.PolynomialValue
noncomputable section
open Classical Polynomial
namespace PadicSections.G.GaussPlaceUniqueness
open PadicSections.B PadicSections.V IsLocalRing PadicSections.G.GaussPlaceIntegrality

theorem gaussU_of {k E Fb : Type} [Field k] [Field E] [Algebra k E] {u : ValuationSubring k} [Field Fb]
    [Algebra (ResidueField u) Fb] (hC : ClosedRk1 k u) (G : GoodRed k u E Fb) (x : E) (hND : G.NoDefectBy x) :
    GaussU G x := by
  have : IsAlgClosed k := hC.1
  intro B hBu hBx
  have hAx : ∀ c ∈ u, G.A.valuation (x - algebraMap k E c) = 1 := by
    intro c hc
    have h1 := PadicSections.V.valuation_eval_eq_one_of_isUnit_coeff u G x hND.1 hND.2.1 (X - C ⟨c, hc⟩) ⟨1, by simp⟩
    simpa using h1
  refine PadicSections.V.uniqueExtension_holds k u E Fb G x hND B hBu (fun p hp => ?_)
  have hA := PadicSections.V.valuation_eval_eq_one_of_isUnit_coeff u G x hND.1 hND.2.1 p hp
  have hev : p.eval₂ ((algebraMap k E).comp (algebraMap u k)) x = aeval x (p.map (algebraMap u k)) := by
    rw [aeval_def, eval₂_map]
  rw [hev] at hA ⊢
  rw [GaussValuationEquality.val_eq u x B hBu hBx]
  rw [GaussValuationEquality.val_eq u x G.A G.int_iff hAx] at hA
  set c := GaussValuationEquality.gaussValueConstant u (p.map (algebraMap u k))
  have hc0 : c ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hA; exact zero_ne_one hA
  have h1 : c ∈ u := (G.int_iff c).1 ((G.A.valuation_le_one_iff _).1 hA.le)
  have h2 : c⁻¹ ∈ u := (G.int_iff _).1 ((G.A.valuation_le_one_iff _).1 (by rw [map_inv₀, map_inv₀, hA, inv_one]))
  exact NoDefectTranscendence.val_one_of B (by simpa using hc0) ((hBu c).2 h1) (by rw [← map_inv₀]; exact (hBu _).2 h2)

end PadicSections.G.GaussPlaceUniqueness
