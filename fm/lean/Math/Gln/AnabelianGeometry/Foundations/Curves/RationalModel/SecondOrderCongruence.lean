import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.SpanGenerators
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue

noncomputable section

namespace PadicSections.G.SecondOrderCongruence

set_option linter.unusedSectionVars false

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

def W2 (V : B.HPlace Ω F) (t : F) : Submodule Ω F where
  carrier := {x | ∃ a : Ω, V.1.valuation (x - algebraMap Ω F a) ≤ V.1.valuation t ^ (2 : ℤ)}
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    have e : x + y - algebraMap Ω F (a + b) = (x - algebraMap Ω F a) + (y - algebraMap Ω F b) := by
      rw [map_add]; ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le ha hb)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c x ⟨a, ha⟩
    refine ⟨c * a, ?_⟩
    have e : c • x - algebraMap Ω F (c * a) = algebraMap Ω F c * (x - algebraMap Ω F a) := by
      rw [Algebra.smul_def, map_mul]; ring
    rw [e, map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans ha

theorem mono {D D' : B.HDiv Ω F} (h : D ≤ D') : B.LSp D ≤ B.LSp D' := by
  intro f hf
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃] at hf ⊢
  intro U t ht
  exact (hf U t ht).trans ((PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht).2 (neg_le_neg (h U)))

theorem isUnif_of_eq {V : B.HPlace Ω F} {t s : F} (ht : B.IsUnif V t)
    (h : V.1.valuation s = V.1.valuation t) : B.IsUnif V s :=
  ⟨h ▸ ht.1, fun a ha => h ▸ ht.2 a ha⟩

theorem ne_zero_of_notin {D : B.HDiv Ω F} {f : F} (h : f ∉ B.LSp D) : f ≠ 0 := by
  rintro rfl; exact h (Submodule.zero_mem _)

end PadicSections.G.SecondOrderCongruence
