import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem isUnif_chosen_uniformizer {C : Cv K Ω} (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) : B.IsUnif V (un C V) := by
  have h : ∃ τ : C.F, B.IsUnif V τ := PadicSections.G.SUnitFiniteGeneration.unif_ex hF V
  unfold un
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem uniformizer_ne_zero₄ {C : Cv K Ω} {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) : t ≠ 0 := by
  intro h0
  apply B.Voc_unif_ne_zero V ht
  rw [h0, map_zero]

theorem derivation_uniformizer_ne_zero₂ {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) :
    Δ.dr t ≠ 0 := by
  intro h0
  have h1 := Δ.hK V t ht
  rw [h0, map_zero] at h1
  exact zpow_ne_zero _ (B.Voc_unif_ne_zero V ht) h1.symm

end PadicSections.G.Mv
