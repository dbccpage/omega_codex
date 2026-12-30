import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.PullbackDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

namespace PadicSections
namespace G

open B

section
variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E] [Algebra F E]
  [Algebra k E] [IsScalarTower k F E]
variable (hF : IsFunField k F) (hE : IsFunField k E) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F} (hD : IsDivOf k F f D)

include hF hE hl hlk hf hy hadj hD

theorem kummer_canonical_degree_of_ord_eq (KF : HDiv k F) (KE : HDiv k E) (s : Finset (HPlace k F))
    (hs : ∀ P, P ∈ s ↔ ¬ (l : ℤ) ∣ D P) {c : E} (hc0 : c ≠ 0)
    (hc : ∀ W : HPlace k E, PadicSections.V.PlaceOrder₂ W c =
      (KummerRamificationIdx hl hy hadj (D := D) W : ℤ) * KF (KummerPlaceBelow hl.pos hy hadj W) +
        ((KummerRamificationIdx hl hy hadj (D := D) W : ℤ) - 1) - KE W) :
    KE.deg = l * KF.deg + ((l : ℤ) - 1) * s.card := by
  classical
  obtain ⟨-, -, -, -, -, hdF, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hUE, hDE, -, -, hdE, -⟩ := PadicSections.V.CBaseT_base k E hE
  obtain ⟨Dc, hDc⟩ := hDE c hc0
  have h0 : Dc.deg = 0 := PadicSections.K.deg_principal_eq_zero k E hE Dc ⟨c, hc0, hDc⟩
  set TV := KummerPlacesAbove hF hE hl hlk hf hy hadj hD
  set term : HPlace k E → ℤ := fun W => (KummerRamificationIdx hl hy hadj (D := D) W : ℤ) *
      KF (KummerPlaceBelow hl.pos hy hadj W) + ((KummerRamificationIdx hl hy hadj (D := D) W : ℤ) - 1)
  set A := (KF.support ∪ s).biUnion TV
  set B := A ∪ KE.support ∪ Dc.support
  have hpt : ∀ W, Dc W = term W - KE W := fun W => by
    rw [← PadicSections.V.placeOrder_eq_of_isDivOf hUE hDc W, hc W]
  have hM := sum_pullback_add_kummerRamificationIdx_sub_one hF hE hl hlk hf hy hadj hD KF s hs
  have e1 : Dc.deg = ∑ W ∈ B, Dc W := by
    rw [deg_eq_sum_support_of_deg_one₂ hdE]
    exact Finset.sum_subset Finset.subset_union_right fun W _ hW => Finsupp.notMem_support_iff.1 hW
  have e2 : KE.deg = ∑ W ∈ B, KE W := by
    rw [deg_eq_sum_support_of_deg_one₂ hdE]
    exact Finset.sum_subset (fun W hW => Finset.mem_union_left _ (Finset.mem_union_right _ hW))
      fun W _ hW => Finsupp.notMem_support_iff.1 hW
  have e3 : ∑ W ∈ A, term W = ∑ W ∈ B, term W := by
    refine Finset.sum_subset (fun W hW => Finset.mem_union_left _ (Finset.mem_union_left _ hW))
      fun W _ hW => ?_
    have hV : KummerPlaceBelow hl.pos hy hadj W ∉ KF.support ∪ s := by
      intro hV
      exact hW (Finset.mem_biUnion.2 ⟨_, hV,
        (mem_kummerPlacesAbove_iff_kummerPlaceBelow_eq hF hE hl hlk hf hy hadj hD _ W).2 rfl⟩)
    rw [Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not, hs, not_not] at hV
    simp only [term, KummerRamificationIdx, if_pos hV.2, hV.1]
    simp
  have e4 : KF.deg = ∑ V ∈ KF.support, KF V := deg_eq_sum_support_of_deg_one₂ hdF KF
  rw [e1, Finset.sum_congr rfl fun W _ => hpt W, Finset.sum_sub_distrib, ← e3, ← e2] at h0
  rw [e4]
  linarith

end

end G
end PadicSections
