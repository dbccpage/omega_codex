import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.CoefficientScaling

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ExactOrderQuotient

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem placeValue_eq_zero_of_valuation_lt_one (V : C.CurvePlace₂) {x : C.F} (hx : V.1.valuation x < 1) : C.vl V x = 0 := by
  unfold Cv.vl
  have hex : ∃ a : Ω, V.1.valuation (x - algebraMap Ω C.F a) < 1 := ⟨0, by simpa using hx⟩
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  by_contra hne
  have h1 := ConstantValueCoefficient.val_const (C := C) V hne
  have h2 : algebraMap Ω C.F (Classical.choose hex) = x - (x - algebraMap Ω C.F (Classical.choose hex)) := by
    ring
  have h3 := Valuation.map_sub V.1.valuation x (x - algebraMap Ω C.F (Classical.choose hex))
  rw [← h2, h1] at h3
  exact absurd (lt_of_le_of_lt h3 (max_lt hx hs)) (lt_irrefl _)

theorem exact_ord (V : C.CurvePlace₂) (t : C.F) (ht : B.IsUnif V t) {h : C.F} {m : ℤ}
    (hcf : C.cf V t m h = C.vl V (h * t ^ m))
    (hb : V.1.valuation h ≤ V.1.valuation t ^ (-m)) (hne : C.cf V t m h ≠ 0) :
    V.1.valuation h = V.1.valuation t ^ (-m) := by
  have ht0 := B.Voc_unif_ne_zero V ht
  have hle : V.1.valuation (h * t ^ m) ≤ 1 := by
    rw [map_mul, map_zpow₀]
    calc V.1.valuation h * V.1.valuation t ^ m ≤ V.1.valuation t ^ (-m) * V.1.valuation t ^ m :=
          mul_le_mul' hb le_rfl
      _ = 1 := by rw [← zpow_add₀ ht0]; simp
  have hge : ¬ V.1.valuation (h * t ^ m) < 1 := fun hlt => hne (by rw [hcf, placeValue_eq_zero_of_valuation_lt_one V hlt])
  have heq : V.1.valuation h * V.1.valuation t ^ m = 1 := by
    rw [← map_zpow₀, ← map_mul]; exact le_antisymm hle (not_lt.1 hge)
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left heq

theorem quot_le (V : C.CurvePlace₂) (t : C.F) (ht : B.IsUnif V t) {G H : C.F} {a b : ℤ}
    (hG : V.1.valuation G ≤ V.1.valuation t ^ (-(a + b)))
    (hH : V.1.valuation H = V.1.valuation t ^ (-a)) :
    V.1.valuation (G / H) ≤ V.1.valuation t ^ (-b) := by
  have ht0 := B.Voc_unif_ne_zero V ht
  have hH0 : 0 < V.1.valuation H := by rw [hH]; exact zero_lt_iff.2 (zpow_ne_zero _ ht0)
  rw [map_div₀, div_le_iff₀ hH0, hH, ← zpow_add₀ ht0]
  convert hG using 2; ring

theorem zero_sec (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (n : ℕ) (A : T.M) :
    (0 : T.M → Ω) ∈ T.Sec L n A := by
  intro Bs _ _
  refine ⟨fun X _ => ⟨by simp, by simp, fun σ _ => by simp⟩, fun s X _ _ => ?_⟩
  simp only [Pi.zero_apply, zero_div]
  exact ⟨zero_mem _, map_zero _⟩

end ExactOrderQuotient

end PadicSections.G.ThetaVarieties
