import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmResidue.LogarithmicDerivative
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmResidue.ResidueFormula
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem LtL_R1_of (hL1 : L1) : R1 := by
  intro l r O S K _ _ _ D C hQ
  obtain ⟨hp, ⟨i, hiA, hiB, hli⟩, hl⟩ := hQ
  have : IsUltrametricDist K := C.um.1
  have : CompleteSpace K := C.um.2.1
  have h1 : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  have hI : IsUnit (l : K) := IsUnit.of_mul_eq_one _ hli
  obtain ⟨_, hd, hm, _⟩ := hL1 r S K C.toLr
  refine ⟨fun u hu => mul_laurentDerivation_padicLog C.toLr (fun x y => ⟨(hd x y).1, (hd x y).2.1, (hd x y).2.2.1⟩) h1 hp hl hI u hu,
    fun η hη => ⟨fun y hy => ?_, fun j z hz => residue_padicLog_point_mul C.toLr h1 hp hl hI j z hz η⟩⟩
  have hpo := (hm y η 0 0 ((C.ft y).2.1.1 hy) ((C.ft η).2.1.1 hη) (by simp)).1
  unfold Lr.re
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h2 := congrFun hpo (j, 0)
  simpa [po] using h2
end PadicSections.G.LocalCurveModels
