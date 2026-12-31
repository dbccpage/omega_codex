import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.Statements
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.OrderReduction
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.GenericFibreCount

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem smul_single_eq_placeMultipleDivisor (c : HPlace k L) (j : ℤ) : j • Finsupp.single c (1 : ℤ) = placeMultipleDivisor c j := by
  unfold placeMultipleDivisor; rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem regularOffPlace_and_hasPoleOrderAt_of_poleEx [IsAlgClosed k] (hF : IsFunField k L) {c : HPlace k L} {j : ℕ} {f : L}
    (h : PoleEx c j f) : f ∈ regularOffPlace c ∧ f ≠ 0 ∧ HasPoleOrderAt c f j := by
  have h1 : f ∈ LSp (placeMultipleDivisor c j) := by rw [← smul_single_eq_placeMultipleDivisor]; exact h.1
  have h2 : f ∉ LSp (placeMultipleDivisor c ((j : ℤ) - 1)) := by rw [← smul_single_eq_placeMultipleDivisor]; exact h.2
  have hne : f ≠ 0 := by rintro rfl; exact h2 (Submodule.zero_mem _)
  obtain ⟨N, hN⟩ := exists_hasPoleOrderAt hF c hne
  have hA := (regular_and_poleOrder_le_of_mem_riemannRochSpace hF h1).1
  have hle := (regular_and_poleOrder_le_of_mem_riemannRochSpace hF h1).2 N hN
  refine ⟨hA, hne, ?_⟩
  by_cases hlt : N ≤ (j : ℤ) - 1
  · exact absurd (mem_riemannRochSpace_of_poleOrder_le hA hN hlt) h2
  · have : N = j := by omega
    rw [← this]; exact hN

theorem poleEx_of_regularOff_of_poleOrder (hF : IsFunField k L) {c : HPlace k L} {j : ℕ} {f : L}
    (hA : f ∈ regularOffPlace c) (hP : HasPoleOrderAt c f j) : PoleEx c j f := by
  refine ⟨by rw [smul_single_eq_placeMultipleDivisor]; exact mem_riemannRochSpace_of_poleOrder_le hA hP le_rfl, fun h => ?_⟩
  rw [smul_single_eq_placeMultipleDivisor] at h
  have := (regular_and_poleOrder_le_of_mem_riemannRochSpace hF h).2 _ hP
  omega

theorem hasPoleOnlyAt_of_exactPole [IsAlgClosed k] (hF : IsFunField k L) {c : HPlace k L} {j : ℕ} {f : L}
    (hj : 1 ≤ j) (h : PoleEx c j f) : HasPoleOnlyAt c f j :=
  pole_only hF (regularOffPlace_and_hasPoleOrderAt_of_poleEx hF h).1 hj (regularOffPlace_and_hasPoleOrderAt_of_poleEx hF h).2.2

end

def constantsToRegularFunctions (M : FilteredFunctionFieldFamily) (hc : ∀ ta ∈ M.DX, (fun o => algebraMap M.k (M.L o) (ta o)) ∈ M.AA) :
    M.DX →+* M.AA where
  toFun ta := ⟨fun o => algebraMap M.k (M.L o) ((ta : M.O → M.k) o), hc ta ta.2⟩
  map_one' := Subtype.ext <| funext fun o => by simp
  map_mul' a b := Subtype.ext <| funext fun o => by simp
  map_zero' := Subtype.ext <| funext fun o => by simp
  map_add' a b := Subtype.ext <| funext fun o => by simp

theorem constantsToRegularFunctions_ev (M : FilteredFunctionFieldFamily) (hc : ∀ ta ∈ M.DX, (fun o => algebraMap M.k (M.L o) (ta o)) ∈ M.AA)
    (o : M.O) : (evalDefinableFunction M o).comp (constantsToRegularFunctions M hc) = (algebraMap M.k (M.L o)).comp (evalDefinableValue M o) := by
  ext ta; rfl

end HR
end G
end PadicSections
