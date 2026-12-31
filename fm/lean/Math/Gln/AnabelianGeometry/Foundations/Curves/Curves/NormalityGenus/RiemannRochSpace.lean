import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.Part01
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

universe u

namespace PadicSections
namespace V

open B

section
variable {K F : Type u} [Field K] [Field F] [Algebra K F] {m : ℕ} {d : Fin (m + 1) → ℕ}
  {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} {x : F} {om : Fin (m + 1) → F}

theorem zpow_neg_pow_eq_pow_of_pow_mul_eq_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {t s : Γ} (n k : ℕ)
    (ht : t ^ n * s = 1) : (t ^ (-(k : ℤ))) ^ n = s ^ k := by
  have hts : t ^ n = s⁻¹ := eq_inv_of_mul_eq_one_left ht
  rw [← zpow_natCast (t ^ (-(k : ℤ))) n, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hts,
    inv_zpow, zpow_neg, inv_inv, zpow_natCast]

theorem mem_riemannRochSpace_single_iff_weight_le (P : HPlace K F) (hd : MulTableDegreeCondition m d c)
    (hrel : SatisfiesMulTable (algebraMap K F) c x om)
    (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤) (hx : x ∉ P.1)
    (hU : ∀ V : HPlace K F, ∃ t, IsUnif V t)
    (hA : ∀ f : F, f ∉ Algebra.adjoin K (insert x (Set.range om)) → ∃ V : ValuationSubring F,
      (∀ y ∈ Algebra.adjoin K (insert x (Set.range om)), y ∈ V) ∧ f ∉ V)
    (k : ℕ) (f : F) :
    InL (Finsupp.single P (k : ℤ)) f ↔ ∃ l : ℕ × Fin (m + 1) →₀ K, TableMaxSupportWeight d l ≤ k ∧
      f = Finsupp.linearCombination K (TableMonomial x om) l := by
  classical
  have hK := P.2.1
  have hs : 1 < P.1.valuation x := lt_of_not_ge fun h => hx ((P.1.valuation_le_one_iff _).1 h)
  obtain ⟨t, ht, htv⟩ := normalityGenus_lemma1 P hd hrel hg hx
  have hunif : ∀ t', IsUnif P t' → P.1.valuation t' = P.1.valuation t := fun t' ht' =>
    le_antisymm (ht.2 t' ht'.1) (ht'.2 t ht.1)
  have hplace : ∀ V' : HPlace K F, V' ≠ P → x ∈ V'.1 := by
    intro V' hne
    by_contra hxV
    exact hne (Subtype.ext (valuationSubring_eq_of_notMem_of_mulTable V'.1 P.1 V'.2.1 hK hd hrel hg hxV hx))
  have hmemA : ∀ l : ℕ × Fin (m + 1) →₀ K,
      Finsupp.linearCombination K (TableMonomial x om) l ∈
        Algebra.adjoin K (insert x (Set.range om)) := by
    intro l
    rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_eq_tableMonomialSpan hrel]
    exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨l, by rw [Finsupp.linearCombination_apply]⟩
  constructor
  · intro hf
    have hfA : f ∈ Algebra.adjoin K (insert x (Set.range om)) := by
      by_contra hnot
      obtain ⟨V', hV'A, hfV'⟩ := hA f hnot
      have hK' : ∀ a : K, algebraMap K F a ∈ V' := fun a => hV'A _ (Subalgebra.algebraMap_mem _ a)
      have hne : V' ≠ ⊤ := fun h => hfV' (h ▸ ValuationSubring.mem_top _)
      let Q : HPlace K F := ⟨V', hK', hne⟩
      have hQP : Q ≠ P := fun h => hx (by
        rw [← h]; exact hV'A x (Algebra.subset_adjoin (Set.mem_insert _ _)))
      obtain ⟨t', ht'⟩ := hU Q
      have h1 := hf Q t' ht'
      rw [Finsupp.single_apply, if_neg (Ne.symm hQP), neg_zero, zpow_zero] at h1
      exact hfV' ((V'.valuation_le_one_iff f).1 h1)
    rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_eq_tableMonomialSpan hrel] at hfA
    unfold TableMonomialSpan at hfA
    obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hfA
    rw [← Finsupp.linearCombination_apply] at hl
    refine ⟨l, ?_, hl.symm⟩
    by_cases hl0 : l = 0
    · subst hl0; simp [TableMaxSupportWeight]
    have h1 := hf P t ht
    rw [Finsupp.single_eq_same, ← hl] at h1
    have h2 := pow_le_pow_left₀ zero_le h1 (m + 1)
    rw [v_ev P.1 hK hd hrel hx l hl0, zpow_neg_pow_eq_pow_of_pow_mul_eq_one (m + 1) k htv] at h2
    exact (pow_le_pow_iff_right₀ hs).1 h2
  · rintro ⟨l, hW, rfl⟩ V' t' ht'
    by_cases hV : V' = P
    · subst hV
      rw [Finsupp.single_eq_same, hunif t' ht']
      by_cases hl0 : l = 0
      · subst hl0; simp
      refine (pow_le_pow_iff_left₀ zero_le zero_le (Nat.succ_ne_zero m)).1 ?_
      rw [v_ev V'.1 hK hd hrel hx l hl0, zpow_neg_pow_eq_pow_of_pow_mul_eq_one (m + 1) k htv]
      exact pow_le_pow_right₀ hs.le hW
    · rw [Finsupp.single_apply, if_neg (Ne.symm hV), neg_zero, zpow_zero]
      exact (V'.1.valuation_le_one_iff _).2
        (mem_valuationSubring_of_mem_adjoin_of_mulTable V'.1 V'.2.1 hrel (hplace V' hV) _ (hmemA l))

end

end V
end PadicSections
