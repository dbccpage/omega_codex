import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsInClass
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_ncard_places_deg_eq_le [Finite ka] (hF : IsFunField ka K) : ∃ C : ℕ, ∀ n : ℕ,
    {v : HPlace ka K | v.deg = n}.Finite ∧
      {v : HPlace ka K | v.deg = n}.ncard ≤ C * Nat.card ka ^ n := by
  classical
  obtain ⟨S0, hS0⟩ := exists_finset_divisorClasses_deg_eq hF 0
  refine ⟨S0.card * Nat.card ka, fun n => ⟨(finite_places_deg_le hF n).subset fun v hv => le_of_eq hv, ?_⟩⟩
  rcases ({v : HPlace ka K | v.deg = n}).eq_empty_or_nonempty with h0 | ⟨v0, hv0⟩
  · rw [h0, Set.ncard_empty]; exact Nat.zero_le _
  set E0 : HDiv ka K := Finsupp.single v0 1
  set U := ⋃ D' ∈ S0, {E : HDiv ka K | 0 ≤ E ∧ E.deg = n ∧ E - (E0 + D') ∈ Prin ka K}
  have hsd : ∀ v : HPlace ka K, v.deg = n → HDiv.deg (Finsupp.single v (1 : ℤ) : HDiv ka K) = n :=
    fun v hv => by rw [divisor_deg_single₈, hv, one_mul]
  have hUf : U.Finite := by
    refine (S0.finite_toSet.biUnion fun D' _ => (ncard_effectiveDivisors_in_class_le hF n (E0 + D')).1).subset ?_
    intro E hE
    simp only [U, Set.mem_iUnion] at hE
    obtain ⟨D', hD', hE⟩ := hE
    exact Set.mem_biUnion (Finset.mem_coe.2 hD') hE
  have h1 : {v : HPlace ka K | v.deg = n}.ncard ≤ U.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun v => (Finsupp.single v (1 : ℤ) : HDiv ka K)) ?_ ?_ hUf
    · intro v hv
      have hd0 : HDiv.deg (Finsupp.single v (1 : ℤ) - E0 : HDiv ka K) = 0 := by
        rw [show HDiv.deg (Finsupp.single v (1 : ℤ) - E0 : HDiv ka K) =
          HDiv.deg (Finsupp.single v (1 : ℤ) : HDiv ka K) - E0.deg from (degHom ka K).map_sub _ _,
          hsd v hv, hsd v0 hv0, sub_self]
      obtain ⟨D', hD', hp⟩ := hS0 _ hd0
      simp only [U, Set.mem_iUnion]
      refine ⟨D', hD', ?_, hsd v hv, ?_⟩
      · rw [Finsupp.le_def]; intro w
        rw [Finsupp.single_apply]; split_ifs <;> simp
      · have : (Finsupp.single v (1 : ℤ) : HDiv ka K) - (E0 + D') =
            Finsupp.single v (1 : ℤ) - E0 - D' := by abel
        rw [this]; exact hp
    · intro v _ w _ h
      exact Finsupp.single_left_injective one_ne_zero h
  have h2 : U.ncard ≤ S0.card * Nat.card ka ^ (n + 1) := by
    refine (Finset.set_ncard_biUnion_le S0 _).trans ?_
    calc ∑ D' ∈ S0, {E : HDiv ka K | 0 ≤ E ∧ E.deg = n ∧ E - (E0 + D') ∈ Prin ka K}.ncard
        ≤ ∑ _D' ∈ S0, Nat.card ka ^ (n + 1) :=
          Finset.sum_le_sum fun D' _ => (ncard_effectiveDivisors_in_class_le hF n (E0 + D')).2
      _ = S0.card * Nat.card ka ^ (n + 1) := by rw [Finset.sum_const, smul_eq_mul]
  calc {v : HPlace ka K | v.deg = n}.ncard ≤ S0.card * Nat.card ka ^ (n + 1) := h1.trans h2
    _ = S0.card * Nat.card ka * Nat.card ka ^ n := by ring

theorem FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds : FunctionFieldLFunctionRoots.FunctionFieldDivisorFiniteness := by
  intro ka K _ _ _ _ hF
  exact ⟨finite_effectiveDivisors_deg_eq hF, exists_finset_divisorClasses_deg_eq hF, exists_ncard_places_deg_eq_le hF⟩

end G
end PadicSections
