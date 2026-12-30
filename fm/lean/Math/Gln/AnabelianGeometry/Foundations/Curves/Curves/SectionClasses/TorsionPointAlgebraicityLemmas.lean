import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.AutomorphismMovingTranscendental
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.LiftOfConstantAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.ClassMapEquivariance
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.PlaceValuations
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

section
variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}

theorem ptDiv_eq_single_of_unique_place (C : KCurve Om F f) {a b : Om} {V : B.HPlace Om F}
    (hu : ∀ W W' : B.HPlace Om F, C.IsFirstChartPoint W a b → C.IsFirstChartPoint W' a b → W = W') (hV : C.IsFirstChartPoint V a b) :
    C.ptDiv a b = Finsupp.single V 1 := by
  have h : ∃ W, C.IsFirstChartPoint W a b := ⟨V, hV⟩
  unfold KCurve.ptDiv
  rw [dif_pos h, hu _ _ h.choose_spec hV]

theorem const_eq_of_congr_at_place (V : B.HPlace Om F) (z : F) {c c' : Om}
    (h : V.1.valuation (z - algebraMap Om F c) < 1) (h' : V.1.valuation (z - algebraMap Om F c') < 1) :
    c = c' := by
  have h2 : V.1.valuation (algebraMap Om F (c' - c)) < 1 := by
    have e : algebraMap Om F (c' - c) = (z - algebraMap Om F c) - (z - algebraMap Om F c') := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  have := const_eq_zero_of_valuation_lt_one₇ V h2
  exact (sub_eq_zero.1 this).symm

theorem secondChart_at_push_lift (C : KCurve Om F f) (g : ℕ) (σ : Om ≃+* Om) (s : B.ConstantPreservingAut₃ Om F)
    (hs : C.Lifts σ s.σ) (V : B.HPlace Om F) (u w : Om) (h : C.IsSecondChartPoint g V u w) :
    C.IsSecondChartPoint g (B.HPlace.push s V) (σ u) (σ w) := by
  have hx : s.σ.symm C.x = C.x := by rw [RingEquiv.symm_apply_eq]; exact hs.2.1.symm
  have hy : s.σ.symm C.y = C.y := by rw [RingEquiv.symm_apply_eq]; exact hs.2.2.symm
  have hc : ∀ c : Om, s.σ.symm (algebraMap Om F (σ c)) = algebraMap Om F c := fun c => by
    rw [RingEquiv.symm_apply_eq]; exact (hs.1 c).symm
  constructor
  · have h1 := (B.HPlace.push_lt_iff s V (C.x⁻¹ - algebraMap Om F (σ u)) 1).2
      (by simp only [map_sub, map_inv₀, hx, hc, map_one]; exact h.1)
    rwa [map_one] at h1
  · have h1 := (B.HPlace.push_lt_iff s V (C.y / C.x ^ (g + 1) - algebraMap Om F (σ w)) 1).2
      (by simp only [map_sub, map_div₀, map_pow, hx, hy, hc, map_one]; exact h.2)
    rwa [map_one] at h1

theorem uniformizer_ne_zero₈ (V : B.HPlace Om F) {t : F} (ht : B.IsUnif V t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨z, hz⟩ : ∃ z, z ∉ V.1 := by
    by_contra hc
    push Not at hc
    exact V.2.2 (eq_top_iff.2 fun z _ => hc z)
  have hz0 : z ≠ 0 := fun e => hz (e ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation z := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hz
  have h2 : V.1.valuation z⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht.2 _ h2
  rw [map_zero, le_zero_iff, map_inv₀, inv_eq_zero, Valuation.zero_iff] at h3
  exact hz0 h3

theorem inL_of_isDivOf_of_neg_le₂ {h : F} {E D : B.HDiv Om F} (hE : B.IsDivOf Om F h E) (hD : ∀ V, -(D V) ≤ E V) :
    B.InL D h := by
  intro V t ht
  rw [hE V t ht]
  have h0 : 0 < V.1.valuation t := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]; exact uniformizer_ne_zero₈ V ht
  exact zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (hD V)

end

end K
end PadicSections

end
