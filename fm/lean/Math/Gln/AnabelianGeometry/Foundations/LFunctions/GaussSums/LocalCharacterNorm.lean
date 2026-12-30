import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ResidueMap
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ResidueNormStatement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def ideleSingleAtPlace (v : B.HPlace ka K) (u : Kˣ) : Ide ka K :=
  ⟨Function.update 1 v u, (Set.finite_singleton v).subset fun w hw => by
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    exact hw (by simp [Function.update_of_ne h])⟩

theorem ideleSingleAtPlace_isLocU (v : B.HPlace ka K) (u : Kˣ) (hu : v.1.valuation (u : K) = 1) :
    IsLocU v (ideleSingleAtPlace v u) :=
  ⟨fun w hw => by simp [ideleSingleAtPlace, Function.update_of_ne hw], by simpa [ideleSingleAtPlace] using hu⟩

theorem ideleSingleAtPlace_val (v : B.HPlace ka K) (u : Kˣ) :
    ((ideleSingleAtPlace v u : Ide ka K) : B.HPlace ka K → Kˣ) v = u := by
  simp [ideleSingleAtPlace]

theorem coe_residueUnit_eq_residue (V : B.HPlace ka K) {b : K} (hb : V.1.valuation b = 1) :
    ((residueUnit₂ V b : (PlaceResidueField ka K V)ˣ) : PlaceResidueField ka K V) =
      IsLocalRing.residue V.1 ⟨b, (V.1.valuation_le_one_iff b).1 hb.le⟩ := by
  unfold residueUnit₂
  rw [dif_pos ⟨(V.1.valuation_le_one_iff b).1 hb.le, hb⟩]
  rfl

theorem valuation_eq_one_of_valuation_sub_lt_one₂ (V : B.HPlace ka K) {a b : K} (hb : V.1.valuation b = 1)
    (h : V.1.valuation (a - b) < 1) : V.1.valuation a = 1 := by
  have e : a = (a - b) + b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hb]; exact h), hb]

end FunctionFieldLFunctionRoots
end G
end PadicSections
