import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Evaluation

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem grdVal_eq_of_valuation_sub_lt_one (V : HPlace k F) {f : F} {c : k}
    (h : V.1.valuation (f - algebraMap k F c) < 1) : grdVal V f = c := by
  classical
  unfold grdVal
  have hex : ∃ c : k, V.1.valuation (f - algebraMap k F c) < 1 := ⟨c, h⟩
  rw [dif_pos hex]
  exact valueAtPlace₂_uniq V hex.choose_spec h

theorem valuation_sub_placeValue_lt_one₂ (hF : IsFunField k F) (V : HPlace k F) {f : F} (hf : f ∈ V.1) :
    V.1.valuation (f - algebraMap k F (grdVal V f)) < 1 := by
  obtain ⟨c, hc⟩ := PadicSections.V.CPDeg1_value hF V hf
  rw [grdVal_eq_of_valuation_sub_lt_one V hc]
  exact hc

theorem place_valuation_algebraMap_le_one₂ (V : HPlace k F) (c : k) : V.1.valuation (algebraMap k F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem grdVal_add (hF : IsFunField k F) (V : HPlace k F) {f g : F} (hf : f ∈ V.1)
    (hg : g ∈ V.1) : grdVal V (f + g) = grdVal V f + grdVal V g := by
  apply grdVal_eq_of_valuation_sub_lt_one
  have e : f + g - algebraMap k F (grdVal V f + grdVal V g) =
      (f - algebraMap k F (grdVal V f)) + (g - algebraMap k F (grdVal V g)) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (V.1.valuation.map_add _ _)
    (max_lt (valuation_sub_placeValue_lt_one₂ hF V hf) (valuation_sub_placeValue_lt_one₂ hF V hg))

theorem grdVal_mul (hF : IsFunField k F) (V : HPlace k F) {f g : F} (hf : f ∈ V.1)
    (hg : g ∈ V.1) : grdVal V (f * g) = grdVal V f * grdVal V g := by
  apply grdVal_eq_of_valuation_sub_lt_one
  have e : f * g - algebraMap k F (grdVal V f * grdVal V g) =
      (f - algebraMap k F (grdVal V f)) * g + algebraMap k F (grdVal V f) *
        (g - algebraMap k F (grdVal V g)) := by
    rw [map_mul]; ring
  rw [e]
  have hg1 : V.1.valuation g ≤ 1 := (V.1.valuation_le_one_iff _).2 hg
  refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hg1) (valuation_sub_placeValue_lt_one₂ hF V hf)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_valuation_algebraMap_le_one₂ V _))
      (valuation_sub_placeValue_lt_one₂ hF V hg)

theorem grdVal_smul (hF : IsFunField k F) (V : HPlace k F) (c : k) {f : F}
    (hf : f ∈ V.1) : grdVal V (c • f) = c * grdVal V f := by
  rw [Algebra.smul_def, grdVal_mul hF V (V.2.1 c) hf]
  congr 1
  apply grdVal_eq_of_valuation_sub_lt_one
  simp

theorem grdVal_symm_pow_eq_grdVal_push (hF : IsFunField k F) (p a : ℕ) (hp : p.Prime) (hch : CharP k p)
    (s : ConstantPreservingAut₃ k F) (hs : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ a)))
    (V : HPlace k F) {x : F} (hx : x ∈ (HPlace.push s V).1) :
    grdVal V (s.σ.symm x ^ (p ^ a)) = grdVal (HPlace.push s V) x := by
  have hd := valuation_sub_placeValue_lt_one₂ hF _ hx
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (grdVal (HPlace.push s V) x) (pow_pos hp.pos a)
  have h1 : s.σ.symm (algebraMap k F (grdVal (HPlace.push s V) x)) = algebraMap k F b := by
    rw [RingEquiv.symm_apply_eq, hs, hb]
  have h2 : V.1.valuation (s.σ.symm x - algebraMap k F b) < 1 := by
    have := (HPlace.push_lt_iff s V (x - algebraMap k F (grdVal (HPlace.push s V) x)) 1).1
      (by simpa using hd)
    simpa [map_sub, h1] using this
  apply grdVal_eq_of_valuation_sub_lt_one
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  rw [← hb, map_pow, ← sub_pow_char_pow, map_pow]
  exact pow_lt_one₀ zero_le' h2 (pow_ne_zero _ hp.ne_zero)

theorem valuation_symm_le_unif_pow (s : ConstantPreservingAut₃ k F) (V : HPlace k F)
    (hu : ∃ t', IsUnif (HPlace.push s V) t') {x : F} {m : ℤ}
    (hx : ∀ t, IsUnif (HPlace.push s V) t →
      (HPlace.push s V).1.valuation x ≤ (HPlace.push s V).1.valuation t ^ m)
    {t : F} (ht : IsUnif V t) : V.1.valuation (s.σ.symm x) ≤ V.1.valuation t ^ m := by
  obtain ⟨t', ht'⟩ := hu
  have h1 := hx t' ht'
  rw [← map_zpow₀, HPlace.push_le_iff, map_zpow₀, map_zpow₀] at h1
  have ht2 := IsUnif.of_push s V ht'
  have heq : V.1.valuation (s.σ.symm t') = V.1.valuation t :=
    le_antisymm (ht.2 _ ht2.1) (ht2.2 _ ht.1)
  rwa [heq] at h1

end G
end PadicSections
