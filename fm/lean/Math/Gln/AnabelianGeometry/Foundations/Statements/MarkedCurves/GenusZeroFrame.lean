import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.DefinableFunctions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open ProjectiveLineFamily

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

theorem act_one_eq (u : ValuationSubring (HE.Cl K)) : HE.act 1 u = u := by
  ext x; simp [HE.act]; exact Iff.rfl

theorem act_mul_eq (g h : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.act (g * h) u = HE.act g (HE.act h u) := by
  ext x; simp [HE.act, ValuationSubring.mem_comap]; rfl

def inOf (F : MarkedFamilyData p l n π) (hF : ∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)) : GenusZeroMaximalIdealLemmas.In K where
  U := {u // Mem F u}
  pl := Subtype.val
  placeInjective₂ := Subtype.val_injective
  act g u := ⟨HE.act g u.1, hF g u.1 u.2⟩
  place_act _ _ := rfl
  act_one u := Subtype.ext (act_one_eq u.1)
  act_mul g h u := Subtype.ext (act_mul_eq g h u.1)
  DF := DFm F

end HR
end G
end PadicSections
