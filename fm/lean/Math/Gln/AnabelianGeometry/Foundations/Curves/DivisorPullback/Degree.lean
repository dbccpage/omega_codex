import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.DegreeZeroStatement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.DegreeZeroStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.SinglePole
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.DegreeTower
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Explicit
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique02
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

namespace VDegMain

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem sa_single_deg [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁)
    (z : F →ₐ[k] K₁) (V : HPlace k F) :
    HDiv.deg (PullbackExistsPrincipal.pull hF hK z (Finsupp.single V 1)) = VDegTow.idx z := by
  obtain ⟨f, htr, D, hD, m, hpole⟩ := VDegOne.pole_single hF V
  have hdegF : ∀ W : HPlace k F, W.deg = 1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1
  have hF1 := (PadicSections.K.poleDegreeEqFieldDegree_holds k F hF f htr).2 D hD
  have hzD : IsDivOf k K₁ (z f) (PullbackExistsPrincipal.pull hF hK z D) :=
    PullbackExistsPrincipal.isDivOf_pullback_algHom hF hK z f D _ hD (PullbackExistsPrincipal.sa_pull_spec hF hK z D)
  have hK1 := (PadicSections.K.poleDegreeEqFieldDegree_holds k K₁ hK (z f) (VDegTow.transc z htr)).2 _ hzD
  rw [VDegPull.pole_pull, hpole, VDegPull.pull_single, VDegPull.deg_zsmul] at hK1
  rw [hpole, VDegPull.deg_single, hdegF] at hF1
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k {f}) F := by
    haveI := hF1.1
    exact Module.finrank_pos
  have e1 : ((Module.finrank (IntermediateField.adjoin k {f}) F * VDegTow.idx z : ℕ) : ℤ) =
      (Module.finrank (IntermediateField.adjoin k {z f}) K₁ : ℤ) := by
    rw [VDegTow.tower z f]
  push_cast at e1
  rw [hF1.2, hK1.2] at e1
  have hm : m ≠ 0 := by
    have := hF1.2
    push_cast at this
    omega
  have e2 : m * (VDegTow.idx z : ℤ) =
      m * HDiv.deg (PullbackExistsPrincipal.pull hF hK z (Finsupp.single V 1)) := by
    rw [← e1]
    push_cast
    ring
  exact (mul_left_cancel₀ hm e2).symm

end VDegMain

theorem sa_vPullDeg : GeometricPullbackDegreeZero := by
  intro k F _ _ _ p l n hS K₁ _ _ hK z D D' hP hD0
  obtain ⟨hk, -, -, -, -, hF, -⟩ := hS
  have hdegF : ∀ W : HPlace k F, W.deg = 1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1
  rw [PullbackAdditiveUnique.sa_uniq hF hK z D D' _ hP (PullbackExistsPrincipal.sa_pull_spec hF hK z D),
    VDegPull.deg_pull hF hK z (VDegTow.idx z) hdegF (fun V => VDegMain.sa_single_deg hF hK z V) D,
    hD0, mul_zero]

end G
end PadicSections

end
