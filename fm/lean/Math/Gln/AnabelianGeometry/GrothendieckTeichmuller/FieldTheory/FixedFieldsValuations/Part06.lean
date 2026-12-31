import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

section
variable {K : Type} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]

private def dg (z : K) : ℕ := (minpoly ℚ z).natDegree

private def Gd (Z : Set K) : Prop := ∃ h : ℚ[X], 0 < h.natDegree ∧
  ∀ z : K, (z ∈ Z ∨ aeval z (derivative h) = 0) → aeval z h ∈ Set.range (algebraMap ℚ K)

private theorem isI (z : K) : IsIntegral ℚ z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral

private theorem dg_aeval_le (z : K) (f : ℚ[X]) : dg (aeval z f) ≤ dg z := by
  unfold dg
  rw [← IntermediateField.adjoin.finrank (isI z), ← IntermediateField.adjoin.finrank (isI _)]
  have := IntermediateField.adjoin.finiteDimensional (isI z)
  apply IntermediateField.finrank_le_of_le_right
  rw [IntermediateField.adjoin_simple_le_iff]
  exact IntermediateField.algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ z)

omit [Algebra.IsAlgebraic ℚ K] in
private theorem gd_of_critical_values_mem (Z W : Set K) (f : ℚ[X]) (hf : 0 < f.natDegree)
    (h : ∀ z : K, (z ∈ Z ∨ aeval z (derivative f) = 0) → aeval z f ∈ W) (hW : Gd W) : Gd Z := by
  obtain ⟨g, g0, hg⟩ := hW
  refine ⟨g.comp f, by rw [natDegree_comp]; exact Nat.mul_pos g0 hf, fun z hz => ?_⟩
  rw [aeval_comp]
  rcases hz with hz | hz
  · exact hg _ (Or.inl (h z (Or.inl hz)))
  · rw [derivative_comp, map_mul, aeval_comp, mul_eq_zero] at hz
    rcases hz with hz | hz
    · exact hg _ (Or.inl (h z (Or.inr hz)))
    · exact hg _ (Or.inr hz)

private theorem gd_degree_induction_step (d : ℕ)
    (ih : ∀ Z : Set K, Z.Finite → (∀ z ∈ Z, dg z ≤ d + 1) → Gd Z) (n : ℕ) :
    ∀ (L : List K) (Z : Set K), L.length = n → Z.Finite → (∀ z ∈ L, dg z ≤ d + 2) →
      (∀ z ∈ Z, dg z ≤ d + 1 ∨ z ∈ L) → Gd Z := by
  induction n with
  | zero =>
    intro L Z hL hZ _ h
    obtain rfl := List.length_eq_zero_iff.1 hL
    exact ih Z hZ fun z hz => by simpa using h z hz
  | succ n ihn =>
    intro L Z hL hZ hd h
    obtain ⟨a, L, rfl⟩ := List.exists_cons_of_length_eq_add_one hL
    have f0 : 0 < (minpoly ℚ a).natDegree := minpoly.natDegree_pos (isI a)
    have fd : (minpoly ℚ a).natDegree ≤ d + 2 := hd a (by simp)
    have hne : derivative (minpoly ℚ a) ≠ 0 := fun e =>
      f0.ne' (derivative_eq_zero.1 e)
    have hlt := natDegree_derivative_lt f0.ne'
    refine gd_of_critical_values_mem Z ((fun z => aeval z (minpoly ℚ a)) ''
      (Z ∪ (derivative (minpoly ℚ a)).rootSet K)) _ f0 (fun z hz => ⟨z, ?_, rfl⟩) ?_
    · exact hz.imp id fun e => mem_rootSet.2 ⟨hne, e⟩
    refine ihn (L.map fun z => aeval z (minpoly ℚ a)) _ (by simpa using hL)
      ((hZ.union (rootSet_finite _ _)).image _) ?_ ?_
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
      exact (dg_aeval_le z _).trans (hd z (List.mem_cons_of_mem _ hz))
    · rintro _ ⟨z, hz | hz, rfl⟩
      · rcases h z hz with h1 | h1
        · exact Or.inl ((dg_aeval_le z _).trans h1)
        · rcases List.mem_cons.1 h1 with rfl | h1
          · left
            simp [dg, minpoly.zero]
          · exact Or.inr (List.mem_map.2 ⟨z, h1, rfl⟩)
      · left
        refine (dg_aeval_le z _).trans ?_
        have : dg z ≤ (derivative (minpoly ℚ a)).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd ℚ z (mem_rootSet.1 hz).2) hne
        omega

private theorem gd_of_degree_le (d : ℕ) : ∀ Z : Set K, Z.Finite → (∀ z ∈ Z, dg z ≤ d + 1) → Gd Z := by
  induction d with
  | zero =>
    intro Z _ h
    refine ⟨X, by simp, fun z hz => ?_⟩
    have hz' : z ∈ Z := by simpa using hz
    have h1 : (minpoly ℚ z).natDegree = 1 :=
      le_antisymm (h z hz') (minpoly.natDegree_pos (isI z))
    rw [aeval_X]
    exact minpoly.natDegree_eq_one_iff.1 h1
  | succ d ih =>
    intro Z hZ h
    exact gd_degree_induction_step d ih _ hZ.toFinset.toList Z rfl hZ (fun z hz => h z (by simpa using hz))
      fun z hz => Or.inr (by simpa using hz)

private theorem gd_of_finite (Z : Set K) (hZ : Z.Finite) : Gd Z := by
  obtain ⟨d, hd⟩ := (hZ.image dg).bddAbove
  exact gd_of_degree_le d Z hZ fun z hz => Nat.le_succ_of_le (hd ⟨z, hz, rfl⟩)

end

theorem belyiStep1_holds : BelyiStep1 := by
  intro Z hZ
  have : Algebra.IsAlgebraic ℚ Qb := algebraicClosure.isAlgebraic ℚ RatFuncClosure₂
  obtain ⟨h, h0, hh⟩ := gd_of_finite Z hZ
  refine ⟨h, ?_⟩
  exact ⟨h0, hh⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
