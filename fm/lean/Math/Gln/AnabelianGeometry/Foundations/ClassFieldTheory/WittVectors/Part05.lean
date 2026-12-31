import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.Part05Lemmas
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
open FunctionFieldLFunctionRoots₂ FunctionFieldLFunctionRoots
theorem exists_pole_order_bound {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (f : K) :
    ∃ s : ℕ, ∀ (V : B.HPlace ka K) t, B.IsUnif V t → V.1.valuation f * V.1.valuation t ^ s ≤ 1 := by
  by_cases hf : f = 0
  · exact ⟨0, fun V t _ => by simp [hf]⟩
  obtain ⟨D, hD⟩ := (base_holds ka K hK).2.2.2.2.1 f hf
  refine ⟨D.support.sup fun V => (D V).natAbs, fun V t ht => ?_⟩
  have h0 : V.1.valuation t ≠ 0 := by simpa using ne_zero_of_isUnif₂ V t ht
  have h1 : (D V).natAbs ≤ D.support.sup fun V => (D V).natAbs := by
    by_cases h : V ∈ D.support
    · exact Finset.le_sup (f := fun V => (D V).natAbs) h
    · simp [Finsupp.notMem_support_iff.1 h]
  rw [hD V t ht, ← zpow_natCast, ← zpow_add₀ h0]
  exact zpow_le_one₀ (zero_lt_iff.2 h0) ht.1.le (by omega)
theorem wittVector_lemma_five_holds : W5 := by
  intro l p _ _ ka K _ _ _ hB f n
  obtain ⟨-, -, _, _, hK⟩ := hB
  obtain ⟨s, hs⟩ := exists_pole_order_bound hK f
  refine ⟨s * n, ?_⟩
  rintro a F _ rfl hog i hi
  have hta := transcendental_of_finiteDimensional_adjoin hK a
  have hne : a - algebraMap ka K 1 ≠ 0 := by
    intro h0
    exact hta ⟨Polynomial.X - 1, Polynomial.X_sub_C_ne_zero 1, by simp [sub_eq_zero.1 h0]⟩
  obtain ⟨D, hD⟩ := (base_holds ka K hK).2.2.2.2.1 _ hne
  choose pi hpi using (base_holds ka K hK).1
  rw [charpoly_reverse_coeff_eq_det_oneAddGenericMatrix_coeff (Module.finBasis _ K)]
  refine asCst_holds ka K hK _ fun V => ?_
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₁₃ (E := K) (L := AlgebraicClosure K) V.1
  refine wittVector_lemma_of_rationalPlaceBelowZero (rationalPlaceBelowZero_of_zerosDegreeEqFinrank zerosDegreeEqFinrank_holds) hK a hta D hD pi hpi (s * n + 1) s (fun _ => -f) (fun _ W hW => ?_) _ V _
    (by rw [Finsupp.degree_single]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hi)) (IsScalarTower.algebraMap_eq _ _ _) O hO
  have h1 := hog W (fun h => hW (W.1.neg_mem _ h)) _ (hpi W)
  rw [← Nat.cast_succ, zpow_natCast] at h1
  refine ⟨lt_of_le_of_lt h1 (pow_lt_one₀ zero_le (hpi W).1 (by omega)), ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_pow, map_pow, Valuation.map_neg]
  calc _ ≤ (W.1.valuation (pi W) ^ (s * n + 1)) ^ s * W.1.valuation f ^ (s * n + 1) := by gcongr
    _ = (W.1.valuation f * W.1.valuation (pi W) ^ s) ^ (s * n + 1) := by rw [mul_pow, pow_right_comm, mul_comm]
    _ ≤ 1 := pow_le_one₀ zero_le (hs W _ (hpi W))

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
