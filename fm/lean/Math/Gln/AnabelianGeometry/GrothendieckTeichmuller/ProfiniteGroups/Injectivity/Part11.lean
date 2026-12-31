import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Injectivity.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace UnitSquareSides

open unitInterval

def bo : Path ((0, 0) : I × I) (1, 0) :=
  { toFun := fun s => (s, 0), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
def ri : Path ((1, 0) : I × I) (1, 1) :=
  { toFun := fun s => (1, s), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
def le : Path ((0, 0) : I × I) (0, 1) :=
  { toFun := fun s => (0, s), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
def tp : Path ((0, 1) : I × I) (1, 1) :=
  { toFun := fun s => (s, 1), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }

instance cI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

theorem hsq : (bo.trans ri).Homotopic (le.trans tp) :=
  SimplyConnectedSpace.paths_homotopic _ _

end UnitSquareSides

open UnitSquareSides in
theorem CuspLoopStars.sq_holds : CuspLoopStars.SquareCommutes := by
  intro X _ F p q l t hp hq hl ht
  have e1 : cls p = cls (bo.map F.continuous) := cls_congr _ _ hp
  have e2 : cls q = cls (ri.map F.continuous) := cls_congr _ _ hq
  have e3 : cls l = cls (le.map F.continuous) := cls_congr _ _ hl
  have e4 : cls t = cls (tp.map F.continuous) := cls_congr _ _ ht
  rw [e1, e2, e3, e4, ← cls_trans, ← cls_trans, ← Path.map_trans, ← Path.map_trans]
  exact cls_hom (hsq.map F)

end PadicSections.GrothendieckTeichmullerTheory
