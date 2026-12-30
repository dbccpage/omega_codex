import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.GenusFormulas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

def fibreFinset (M : CoordinatisedFunctionField k) (x : Option k) : Finset M.FunctionFieldPlace := (finite_places_over_point (M := M) x).toFinset

variable {M : CoordinatisedFunctionField k}

theorem mem_fibreFinset_iff {x : Option k} {P : M.FunctionFieldPlace} : P ∈ fibreFinset M x ↔ CoordinatisedFunctionField.xp P = x := by
  simp [fibreFinset]

theorem finsum_F (x : Option k) (g : M.FunctionFieldPlace → ℤ) :
    ∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x), g P = ∑ P ∈ fibreFinset M x, g P :=
  finsum_mem_eq_finite_toFinset_sum g (finite_places_over_point x)

theorem sum_ordw_one_fibreFinset_some (a : k) : ∑ P ∈ fibreFinset M (some a), formOrder₂ P (1 : M.F) =
    ∑ P ∈ fibreFinset M (some a), CoordinatisedFunctionField.e P - ((fibreFinset M (some a)).card : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [ordw_one_of_xp_eq_some (mem_fibreFinset_iff.mp hP)]
  simp

theorem sum_ordw_one_fibreFinset_none : ∑ P ∈ fibreFinset M none, formOrder₂ P (1 : M.F) =
    -∑ P ∈ fibreFinset M none, CoordinatisedFunctionField.e P - ((fibreFinset M none).card : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [ordw_one_of_xp_eq_none (mem_fibreFinset_iff.mp hP)]
  simp

theorem pairwiseDisjoint_fibreFinset (T : Finset (Option k)) : (T : Set (Option k)).PairwiseDisjoint (fibreFinset M) := by
  intro x _ y _ hxy
  rw [Function.onFun, Finset.disjoint_left]
  intro P h1 h2
  exact hxy ((mem_fibreFinset_iff.mp h1).symm.trans (mem_fibreFinset_iff.mp h2))

theorem finsum_ordw_one_eq_sum_fibreFinset (T : Finset (Option k)) (hT : ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P ∉ T → formOrder₂ P (1 : M.F) = 0) :
    ∑ᶠ P : M.FunctionFieldPlace, formOrder₂ P (1 : M.F) = ∑ x ∈ T, ∑ P ∈ fibreFinset M x, formOrder₂ P (1 : M.F) := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_fibreFinset T)]
  apply finsum_eq_sum_of_support_subset
  intro P hP
  simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  refine ⟨CoordinatisedFunctionField.xp P, ?_, mem_fibreFinset_iff.mpr rfl⟩
  by_contra h
  exact hP (hT P h)

theorem ncard_preimage_eq_sum_card_fibreFinset (S : Finset (Option k)) :
    ({P : M.FunctionFieldPlace | CoordinatisedFunctionField.xp P ∈ S}.ncard : ℤ) = ∑ x ∈ S, ((fibreFinset M x).card : ℤ) := by
  have h : {P : M.FunctionFieldPlace | CoordinatisedFunctionField.xp P ∈ S} = ↑(S.biUnion (fibreFinset M)) := by
    ext P
    simp [mem_fibreFinset_iff]
  rw [h, Set.ncard_coe_finset, Finset.card_biUnion (pairwiseDisjoint_fibreFinset S)]
  push_cast
  rfl

end

theorem cna_of_nrm : FunctionAndNormValues₂ → CNa := by
  intro hN k _ _ _ M
  have hE : ∀ x, ∑ P ∈ fibreFinset M x, CoordinatisedFunctionField.e P = (M.deg : ℤ) := fun x => by
    rw [← finsum_F]
    exact ((hN k M).2 x).2.1
  have hO : ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P ≠ none → CoordinatisedFunctionField.e P = 1 → formOrder₂ P (1 : M.F) = 0 := by
    intro P h1 h2
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h1
    simp [ordw_one_of_xp_eq_some ha, h2]
  refine ⟨?_, fun S hS => ?_⟩
  · apply ((finite_support_ordw (k := k) (1 : M.F)).union (finite_places_over_point (M := M) none)).subset
    intro P hP
    by_cases h : CoordinatisedFunctionField.xp P = none
    · exact Or.inr h
    · left
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h
      show formOrder₂ P (1 : M.F) ≠ 0
      rw [ordw_one_of_xp_eq_some ha]
      exact sub_ne_zero.mpr hP
  · have hR := ((rr (k := k) (F := M.F) 0).2.2.2 1 one_ne_zero).2
    have hT : ∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P ∉ insert none S → formOrder₂ P (1 : M.F) = 0 := by
      intro P hP
      apply hO P
      · intro h
        exact hP (by rw [h]; exact Finset.mem_insert_self _ _)
      · exact hS P (fun h => hP (Finset.mem_insert_of_mem h))
    have hn : none ∉ S.erase none := Finset.notMem_erase none S
    have hI : insert none S = insert none (S.erase none) := by
      ext x
      by_cases hx : x = none <;> simp [hx]
    have hg : ∀ x ∈ S.erase none, ∑ P ∈ fibreFinset M x, formOrder₂ P (1 : M.F) = (M.deg : ℤ) - ((fibreFinset M x).card : ℤ) := by
      intro x hx
      obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp (Finset.ne_of_mem_erase hx)
      rw [sum_ordw_one_fibreFinset_some, hE]
    rw [finsum_ordw_one_eq_sum_fibreFinset (insert none S) hT, hI, Finset.sum_insert hn, sum_ordw_one_fibreFinset_none, hE, Finset.sum_congr rfl hg,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hR
    rw [ncard_preimage_eq_sum_card_fibreFinset]
    by_cases h0 : none ∈ S
    · have h1 : insert none (S.erase none) = S := Finset.insert_erase h0
      have h2 := Finset.card_insert_of_notMem hn
      rw [h1] at h2
      rw [← h1, Finset.sum_insert hn, h1, h2]
      push_cast
      linear_combination -hR
    · have h1 : S.erase none = S := Finset.erase_eq_of_notMem h0
      have hc : ((fibreFinset M none).card : ℤ) = M.deg := by
        rw [← hE none, Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun P hP => ?_
        have hP' := mem_fibreFinset_iff.mp hP
        rw [hS P (by rw [hP']; exact h0)]
        simp
      rw [h1] at hR
      linear_combination -hR - hc

end ProPGrothendieck.NodalCurveReduction
