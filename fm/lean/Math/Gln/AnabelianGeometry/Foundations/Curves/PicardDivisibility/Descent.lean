import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GoodReduction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.PlaceOver
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Places
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.ClassOfPoints

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def degZeroDivisible (n : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] : Prop :=
  ∀ D ∈ B.DegreeZeroDivisors k L, ∃ y ∈ B.DegreeZeroDivisors k L, D - n • y ∈ B.Prin k L

def degZeroDivisibleDescent : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ n : ℕ, degZeroDivisible n κ F → degZeroDivisible n k L

theorem degZeroDivisibleDescent_holds : degZeroDivisibleDescent := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hc htop hex n hDv D hD
  obtain ⟨up, hup, -, -⟩ := curveBaseChange_places_holds k L κ F ⟨hL, hF, hc, htop⟩
  have hG := existsGoodReductionDivisorPoints_holds
  unfold existsGoodReductionDivisorPoints ForAllConstantFieldExtensions at hG
  obtain ⟨w, u, rd, rp, hRd, -, -⟩ := hG k L κ F hL hF htr hc htop hex 0 ∅
  obtain ⟨-, huL, hdL, -, -, hdegL, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨-, huF, hdF, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base κ F hF
  have hD0 : D.deg = 0 := hD
  have hD' : (Finsupp.mapDomain up D : B.HDiv κ F) ∈ B.DegreeZeroDivisors κ F := by
    show B.HDiv.deg _ = 0
    rw [deg_mapDomain_of_forall_deg_eq_one hdegL hdegF]; exact hD0
  obtain ⟨y, hy, hP⟩ := hDv _ hD'
  have hm := reduction_nsmul_add_principal hRd huF hdF hdL n _ y hP
  have hru : ∀ x : B.HPlace k L, rp (up x) = x := fun x => reduction_place_eq_of_liesOver hRd huL hdL (up x) x (hup x)
  have hcomp : (Finsupp.mapDomain rp (Finsupp.mapDomain up D) : B.HDiv k L) = D := by
    rw [← Finsupp.mapDomain_comp]
    have : (rp ∘ up) = id := funext hru
    rw [this, Finsupp.mapDomain_id]
  rw [hcomp] at hm
  refine ⟨Finsupp.mapDomain rp y, ?_, hm⟩
  have hy0 : y.deg = 0 := hy
  show B.HDiv.deg _ = 0
  rw [deg_mapDomain_of_forall_deg_eq_one hdegF hdegL]; exact hy0

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
