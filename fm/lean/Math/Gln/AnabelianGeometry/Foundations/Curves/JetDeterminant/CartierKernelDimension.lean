import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.Cartier
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.CartierBasic
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def VDetDim_Q (t : F) (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (ω : KaehlerDifferential k F) : F :=
  Classical.choose (hS ω)

theorem VDetDim_Q_spec (t : F) (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (ω : KaehlerDifferential k F) : ω = VDetDim_Q t hS ω • dd (k := k) t :=
  Classical.choose_spec (hS ω)

theorem VDetDim_Q_uniq (t : F) (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (hdt : dd (k := k) t ≠ 0) (ω : KaehlerDifferential k F) (h : F) (hh : ω = h • dd (k := k) t) :
    VDetDim_Q t hS ω = h := by
  have e := (VDetDim_Q_spec t hS ω).symm.trans hh
  exact smul_left_injective F hdt e

theorem VDetDim_Q_add (t : F) (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (hdt : dd (k := k) t ≠ 0) (ω η : KaehlerDifferential k F) :
    VDetDim_Q t hS (ω + η) = VDetDim_Q t hS ω + VDetDim_Q t hS η := by
  apply VDetDim_Q_uniq t hS hdt
  rw [add_smul, ← VDetDim_Q_spec, ← VDetDim_Q_spec]

theorem VDetDim_Q_smul (t : F) (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (hdt : dd (k := k) t ≠ 0) (f : F) (ω : KaehlerDifferential k F) :
    VDetDim_Q t hS (f • ω) = f * VDetDim_Q t hS ω := by
  apply VDetDim_Q_uniq t hS hdt
  rw [mul_smul, ← VDetDim_Q_spec]

theorem VDetDim_Q_zero (t : F) (hS : ∀ ω : KaehlerDifferential k F, ∃ h : F, ω = h • dd (k := k) t)
    (hdt : dd (k := k) t ≠ 0) : VDetDim_Q t hS 0 = 0 := by
  apply VDetDim_Q_uniq t hS hdt
  rw [zero_smul]

end G
end PadicSections
