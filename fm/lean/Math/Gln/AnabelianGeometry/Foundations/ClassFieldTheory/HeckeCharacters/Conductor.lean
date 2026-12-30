import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def bCondLoc (v : B.HPlace ka K) (x : Ide ka K) : Ide ka K :=
  ⟨Pi.mulSingle v ((x : B.HPlace ka K → Kˣ) v), (Set.finite_singleton v).subset fun w hw => by
    by_contra h
    exact hw (by simp [Pi.mulSingle_eq_of_ne (Set.mem_singleton_iff.not.mp h)])⟩

theorem bCondLoc_apply (v : B.HPlace ka K) (x : Ide ka K) (w : B.HPlace ka K) :
    ((bCondLoc v x : Ide ka K) : B.HPlace ka K → Kˣ) w =
      if w = v then (x : B.HPlace ka K → Kˣ) v else 1 := by
  by_cases h : w = v
  · subst h; simp [bCondLoc]
  · simp [bCondLoc, h]

theorem bCond_holds : HeckeCharacterModConductor := by
  intro ka K _ _ _ R _ M ch hH
  refine ⟨hH.1, hH.2.1, fun x hu hM => ?_⟩
  have key : ∀ T : Finset (B.HPlace ka K), (∀ v ∈ T, v ∈ M ∧ v ∉ HeckeConductorPlaces M ch) →
      ∀ x : Ide ka K, (∀ v : B.HPlace ka K, v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) = 1) →
        (∀ v ∈ M, v ∉ T → v.1.valuation (((x : B.HPlace ka K → Kˣ) v : K) - 1) < 1) → ch x = 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ x hu hM; exact hH.2.2 x hu fun v hv => hM v hv (by simp)
    | insert a T ha ih =>
      intro hT x hu hM
      have haT := hT a (Finset.mem_insert_self a T)
      have hloc : ch (bCondLoc a x) = 1 := by
        by_contra hne
        apply haT.2
        simp only [HeckeConductorPlaces, Finset.mem_filter]
        refine ⟨haT.1, bCondLoc a x, ⟨fun w hw => ?_, ?_⟩, hne⟩
        · rw [bCondLoc_apply, if_neg hw]
        · rw [bCondLoc_apply, if_pos rfl]; exact hu a
      have hy := ih (fun v hv => hT v (Finset.mem_insert_of_mem hv)) (x * (bCondLoc a x)⁻¹)
        (fun v => by
          by_cases h : v = a
          · subst h; simp [bCondLoc_apply]
          · simp [bCondLoc_apply, h, hu v])
        (fun v hv hvT => by
          by_cases h : v = a
          · subst h; simp [bCondLoc_apply]
          · have := hM v hv (by simp [h, hvT])
            simpa [bCondLoc_apply, h] using this)
      have : ch x = ch (x * (bCondLoc a x)⁻¹) * ch (bCondLoc a x) := by
        rw [← map_mul, inv_mul_cancel_right]
      rw [this, hy, hloc, one_mul]
  exact key (M.filter fun v => v ∉ HeckeConductorPlaces M ch) (fun v hv => (Finset.mem_filter.mp hv)) x hu
    fun v hv hvT => hM v (by
      by_contra h
      exact hvT (Finset.mem_filter.mpr ⟨hv, h⟩))

end FunctionFieldLFunctionRoots
end G
end PadicSections
