import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ThetaLatticeShift
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.CanonicalDegree
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.Avoidance

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace OneDimensionalRiemannRochSpace

theorem one_dim {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (W : C.Dv)
    (M : IntermediateField K Ω) (hOvr : B.LSp W = Submodule.span Ω ((B.LSp W : Set C.F) ∩ C.FunctionSubfieldOver M))
    (hℓ : C.ℓ W = 1) (g : C.F) (hg : g ∈ B.LSp W) :
    ∃ (c : Ω) (f : C.F), f ∈ C.FunctionSubfieldOver M ∧ f ≠ 0 ∧ g = c • f := by
  have hne : ∃ f ∈ (B.LSp W : Set C.F) ∩ C.FunctionSubfieldOver M, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : B.LSp W = ⊥ := by rw [hOvr]; exact (Submodule.span_eq_bot).2 hcon
    have : C.ℓ W = 0 := by unfold Cv.ℓ; rw [hbot]; simp
    omega
  obtain ⟨f, ⟨hfW, hfM⟩, hf0⟩ := hne
  have hfW' : f ∈ B.LSp W := hfW
  have h1 := (finrank_eq_one_iff_of_nonzero' (⟨f, hfW'⟩ : B.LSp W) (by simpa using hf0)).1 hℓ ⟨g, hg⟩
  obtain ⟨c, hc⟩ := h1
  refine ⟨c, f, hfM, hf0, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

theorem ell_one (hJh : PlaceDivisorSeventhStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (Φ : C.Frm) (d : C.Dv → Ω) (hTh : Cv.IsThetaDeterminant Φ d) (Z : C.Dv)
    (hZ : Z.deg = (C.g : ℤ)) (V : C.CurvePlace₂) (hd : d (Z - C.pnt V) ≠ 0) : C.ℓ Z = 1 := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hdeg : (Z - C.pnt V).deg = (C.g : ℤ) - 1 := by
    have := PointDivisorDegreeEll.deg_sub Z (C.pnt V)
    rw [PointDivisorDegreeEll.deg_pointDivisor hU hC] at this
    change B.HDiv.deg (Z - C.pnt V) = _
    rw [this, show B.HDiv.deg Z = (C.g : ℤ) from hZ]
  have h0 : C.ℓ (Z - C.pnt V) = 0 := by
    by_contra hne
    exact hd (((hJh p K k Ω hp hU C hC Φ d hTh).2.1 _ hdeg).2 hne)
  have hstep : C.ℓ (Z - C.pnt V + C.pnt V) ≤ C.ℓ (Z - C.pnt V) + 1 := PadicSections.K.riemann_roch_one_point_step Ω C.F hF _ V
  rw [sub_add_cancel, h0] at hstep
  have hrr := (riemannRoch_and_deg_canonical hU hC Δ).1 Z
  have hZ' : B.HDiv.deg Z = (C.g : ℤ) := hZ
  rw [hZ'] at hrr
  omega

end OneDimensionalRiemannRochSpace

end PadicSections.G.Mv
