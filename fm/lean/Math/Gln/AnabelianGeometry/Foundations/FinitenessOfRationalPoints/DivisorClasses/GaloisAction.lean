import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses


universe u

namespace PadicSections
namespace B

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem HDiv.deg_push (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ K F) (D : HDiv K F) :
    HDiv.deg (HDiv.push s D) = HDiv.deg D := by
  unfold HDiv.deg HDiv.push
  rw [Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp only [hd K F s]

noncomputable def DegreeZeroDivisors.push (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ K F) : DegreeZeroDivisors K F →+ DegreeZeroDivisors K F :=
  ((HDiv.push s).comp (DegreeZeroDivisors K F).subtype).codRestrict (DegreeZeroDivisors K F) fun D => by
    have h := D.2
    simp only [DegreeZeroDivisors, AddMonoidHom.mem_ker] at h ⊢
    change HDiv.deg (HDiv.push s D.1) = 0
    rw [HDiv.deg_push hd]
    exact h

noncomputable def PicardZero.push (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ K F) : PicardZero K F →+ PicardZero K F :=
  QuotientAddGroup.map _ _ (DegreeZeroDivisors.push hd s) fun D hD => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact push_mem_Prin s hD

noncomputable def Pic0Tors.push (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ K F) (n : ℕ) :
    Pic0Tors K F n →+ Pic0Tors K F n :=
  ((PicardZero.push hd s).comp (Pic0Tors K F n).subtype).codRestrict (Pic0Tors K F n) fun x => by
    have h : n • (x : PicardZero K F) = 0 := x.2
    change n • PicardZero.push hd s x = 0
    rw [← map_nsmul, h, map_zero]

end B
end PadicSections
