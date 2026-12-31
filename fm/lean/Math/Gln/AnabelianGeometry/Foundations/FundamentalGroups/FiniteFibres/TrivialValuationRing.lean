import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

namespace PadicSections
namespace G

theorem valuationSubring_eq_top_of_comap_eq_top₅ {p : ℕ} [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (h : W.comap (HE.kz (F := ZMod p) p).val.toRingHom = ⊤) : W = ⊤ := by
  have hR : ∀ y : RatFunc (ZMod p), algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) y ∈ W := by
    intro y
    have hm : (⟨algebraMap _ _ y, (HE.kz (F := ZMod p) p).algebraMap_mem y⟩ : HE.kz (F := ZMod p) p) ∈
        W.comap (HE.kz (F := ZMod p) p).val.toRingHom := by
      rw [h]; exact ValuationSubring.mem_top _
    exact ValuationSubring.mem_comap.mp hm
  refine eq_top_iff.2 fun x _ => ?_
  have hv := Valuation.valuationSubring.integers W.valuation
  let f : RatFunc (ZMod p) →+* W.valuation.valuationSubring :=
    { toFun := fun y => ⟨algebraMap _ _ y, (W.valuation_le_one_iff _).2 (hR y)⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  have hx : IsIntegral (RatFunc (ZMod p)) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨P, hPm, hP⟩ := hx
  have hi : IsIntegral W.valuation.valuationSubring x := by
    refine ⟨P.map f, hPm.map f, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap W.valuation.valuationSubring (HE.Cl (RatFunc (ZMod p)))).comp f =
        algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) := by
      ext y; rfl
    rw [hc]; exact hP
  have := hv.mem_of_integral hi
  exact (W.valuation_le_one_iff x).1 this

theorem noHitOverTrivialValuation_holds : NoHitOverTrivialValuation := by
  intro p _ K' _ th r s W hh htop
  obtain ⟨ta, ph, n, -, -, -, hne, hin, -⟩ := hh
  have hW := valuationSubring_eq_top_of_comap_eq_top₅ W htop
  subst hW
  apply hne
  ext a
  have h1 := hin.2 a (ValuationSubring.mem_top _)
  by_contra hne'
  have hz : th ta a - a ≠ 0 := sub_ne_zero.2 hne'
  have hle := (⊤ : ValuationSubring (HE.Cl (RatFunc (ZMod p)))).valuation_le_one
    (⟨(th ta a - a)⁻¹, ValuationSubring.mem_top _⟩ : (⊤ : ValuationSubring (HE.Cl (RatFunc (ZMod p)))))
  simp only [map_inv₀] at hle
  have hpos : (0 : _) < (⊤ : ValuationSubring (HE.Cl (RatFunc (ZMod p)))).valuation (th ta a - a) :=
    (Valuation.pos_iff _).2 hz
  exact absurd h1 (not_lt.2 ((inv_le_one₀ hpos).1 hle))

end G
end PadicSections
