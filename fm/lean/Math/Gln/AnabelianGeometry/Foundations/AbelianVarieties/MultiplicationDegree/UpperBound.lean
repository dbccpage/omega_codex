import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.SectionValues
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.DegreeUpperBoundProof

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeDimensionBounds

theorem sectionValues_eq_map_span {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (T : ThetaVarietyData K Ω) (N : ℕ) (Y : T.M) :
    SectionValueSpan K k Ω T N Y = (Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) N 0)).map
      (LinearMap.proj (R := k0 K k Ω) (φ := fun _ : T.M => Ω) Y) := by
  rw [Submodule.map_span]
  unfold SectionValueSpan
  congr 1
  ext a
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩

theorem degreeUpperBound_of (hSn : JacobianBaseChangeAuxiliary) : DegreeUpperBound := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT Y N hN
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hfin := (hT.o13.choose_spec (k0 K k Ω) N 0 hC hF0 hN).1
  rw [sectionValues_eq_map_span]
  exact (Submodule.finrank_map_le _ _).trans (hSn p K k Ω hp hU h T hT (k0 K k Ω) N 0 hC hN hF0)

end PadicSections.G.DegreeUpperBoundProof
