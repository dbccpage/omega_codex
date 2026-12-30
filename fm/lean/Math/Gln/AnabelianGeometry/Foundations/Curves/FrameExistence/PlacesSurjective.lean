import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.ModelStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.KummerClassPrimary
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.ExistsOver

noncomputable section

open Classical

namespace PadicSections.G.PlacesSurjective

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

theorem unS (hMp0 : FunctionFieldMapProperties) : PadicSections.G.KummerPrimaryClasses.UnS := by
  intro p k Ω _ _ _ hp hU C₂ C' j hC₂ hC' hMp V
  letI : Algebra C₂.F C'.F := (j : C₂.F →+* C'.F).toAlgebra
  obtain ⟨W, hW⟩ := PadicSections.G.ValuationSubringExistsOver.exists_over (L := C₂.F) (Y := C'.F) V.1
  have hW' : W.comap (j : C₂.F →+* C'.F) = V.1 := hW
  obtain ⟨-, hund, -⟩ := hMp0 p k k Ω hp hU C₂ C' hC₂ hC' j hMp
  refine ⟨⟨W, fun c => ?_, fun h => V.2.2 ?_⟩, ?_⟩
  · show algebraMap Ω C'.F c ∈ W
    rw [← j.commutes c]
    have h1 : algebraMap Ω C₂.F c ∈ W.comap (j : C₂.F →+* C'.F) := by rw [hW']; exact V.2.1 c
    exact h1
  · rw [← hW', h]; ext x; simp
  · apply Subtype.ext
    exact (hund _).trans hW'

theorem gpE (hGv : GenericValuesStatement) : PadicSections.G.ModelStatements.GpE := by
  intro k Ω _ _ _ p hp hU C hC
  have halg : Algebra.IsAlgebraic k (k0 k k Ω) := by
    constructor
    intro x
    obtain ⟨c, hc⟩ := (AlgHom.mem_fieldRange).1 x.2
    have e : x = algebraMap k (k0 k k Ω) c := Subtype.ext hc.symm
    rw [e]; exact isAlgebraic_algebraMap c
  exact (hGv p k k Ω hp hU C hC (k0 k k Ω)).1 (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos)

end PadicSections.G.PlacesSurjective
