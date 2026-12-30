import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TameCoverForms.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Main02
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionSystems.ActionPowers
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem raX_of_ra_j5 (hRa : PlaceDivisorFifthStatement) (hJ5 : J5) : RaX := by
  intro p k Ω _ _ _ hp hU C C' hC hC' P hP G _ _ ρ ρ' ε hcard hAu hAu' X hCor
  haveI : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨⟨hX0, hflP, hflk, heX⟩, hgal⟩ := hCor
  obtain ⟨Gg, hGL1, -, hGL3⟩ := hRa p k k Ω hp hU C hC (C'.ptF (k0 k k Ω) P)
  obtain ⟨y, hy, hXy⟩ := (hGL3 X hX0).1.1 hflP
  have hy0 : y ∈ B.DegreeZeroDivisors Ω C.F := PadicSections.G.PrincipalDegreeZero.mem_Div0_of_mem_Prin hC.1 hy
  have hfl : ∀ Z ∈ B.DegreeZeroDivisors Ω C.F, ∀ w ∈ B.Prin Ω C.F, C.fl (Z + w) = C.fl Z := fun Z hZ w hw =>
    ((hJ5 p k k Ω hp hU C hC (k0 k k Ω) Z 0 hZ (B.DegreeZeroDivisors Ω C.F).zero_mem).2.1 w hw).1
  refine ⟨X + y, by simpa using hy, ⟨(hGL1 _).1 hXy, (B.DegreeZeroDivisors Ω C.F).add_mem hX0 hy0⟩, ?_, ?_⟩
  · refine ⟨(B.DegreeZeroDivisors Ω C.F).add_mem hX0 hy0, by rw [hfl X hX0 y hy]; exact hflP,
      by rw [hfl X hX0 y hy]; exact hflk, ?_⟩
    have e : eX ρ ε (X + y) - Fintype.card G • (X + y) =
        (eX ρ ε X - Fintype.card G • X) + (eX ρ ε y - Fintype.card G • y) := by
      simp only [eX, map_add, smul_add, Finset.sum_add_distrib]; abel
    rw [e]
    refine (B.Prin Ω C.F).add_mem heX ((B.Prin Ω C.F).sub_mem ?_ ((B.Prin Ω C.F).nsmul_mem hy _))
    exact (B.Prin Ω C.F).sum_mem fun g _ => (B.Prin Ω C.F).zsmul_mem (B.push_mem_Prin _ hy) _
  · intro g σ hσ hPσ
    have h := hgal g σ hσ hPσ
    have e : C.gs σ (X + y) - B.HDiv.push (ka (ρ g)) (X + y) =
        (C.gs σ X - B.HDiv.push (ka (ρ g)) X) + (C.gs σ y - B.HDiv.push (ka (ρ g)) y) := by
      simp only [Cv.gs, map_add]; abel
    have hZ : C.gs σ X - B.HDiv.push (ka (ρ g)) X ∈ B.DegreeZeroDivisors Ω C.F :=
      (B.DegreeZeroDivisors Ω C.F).sub_mem (PadicSections.K.div0_push _ hX0) (PadicSections.K.div0_push _ hX0)
    have hw : C.gs σ y - B.HDiv.push (ka (ρ g)) y ∈ B.Prin Ω C.F :=
      (B.Prin Ω C.F).sub_mem (B.push_mem_Prin _ hy) (B.push_mem_Prin _ hy)
    rw [e, hfl _ hZ _ hw]
    exact h

end PadicSections.G.Mv
