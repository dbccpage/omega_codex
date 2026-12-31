import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.FrobeniusPower
variable {F : Type} [Field F]
theorem step (B : Subring F) (hB : ∀ x, IsIntegral B x → x ∈ B) (s : ValuationSubring F) (hs : ∀ b ∈ B, b ∈ s) {x : F} (hx : x ∈ s) (n : ℕ) :
    ∀ P : B[X], P.natDegree ≤ n → aeval x P = 0 → (∃ i, s.valuation (P.coeff i) = 1) → ∃ c ∈ B, s.valuation c = 1 ∧ c * x ∈ B := by
  induction n with
  | zero =>
    rintro P h1 h2 ⟨i, hi⟩
    rw [eq_C_of_natDegree_le_zero h1] at h2 hi
    rw [aeval_C] at h2
    rw [show P.coeff 0 = 0 from Subtype.ext h2] at hi
    simp at hi
  | succ n ih =>
    rintro P h1 h2 ⟨i, hi⟩
    rcases h1.lt_or_eq with h1 | h1
    · exact ih P (by omega) h2 ⟨i, hi⟩
    have hm : P.leadingCoeff.1 * x ∈ B := hB _ (isIntegral_leadingCoeff_smul P x h2)
    rcases ((s.valuation_le_one_iff _).2 (hs _ P.leadingCoeff.2)).lt_or_eq with h3 | h3
    swap
    · exact ⟨_, P.leadingCoeff.2, h3, hm⟩
    have h4 : i ≠ P.natDegree := fun e => h3.ne (by rw [← hi, e]; rfl)
    refine ih (P.eraseLead + monomial n ⟨_, hm⟩) (natDegree_add_le_of_degree_le (by have := eraseLead_natDegree_le P; omega) (natDegree_monomial_le _)) ?_ ⟨i, ?_⟩
    · rw [← h2]
      conv_rhs => rw [← eraseLead_add_monomial_natDegree_leadingCoeff P]
      rw [map_add, map_add, aeval_monomial, aeval_monomial, h1, pow_succ', ← mul_assoc]; rfl
    · rw [coeff_add, eraseLead_coeff_of_ne _ h4, Subring.coe_add, Valuation.map_add_eq_of_lt_left, hi]
      rw [hi, coeff_monomial]
      split_ifs
      · rw [map_mul]; exact (mul_le_of_le_one_right' ((s.valuation_le_one_iff _).2 hx)).trans_lt h3
      · simp
theorem loc {K : Type} [Field K] [Algebra K F] (B : Subring F) (hB : ∀ x, IsIntegral B x → x ∈ B) (s : ValuationSubring F) (hs : ∀ b ∈ B, b ∈ s)
    (hK : ∀ a : K, algebraMap K F a ∈ s → ∃ c ∈ B, s.valuation c = 1 ∧ c * algebraMap K F a ∈ B) {x : F} (ha : IsAlgebraic K x) (hx : x ∈ s) :
    ∃ c ∈ B, s.valuation c = 1 ∧ c * x ∈ B := by
  obtain ⟨P, h0, hP⟩ := ha
  obtain ⟨m, hm, hM⟩ := P.support.exists_max_image (fun i => s.valuation (algebraMap K F (P.coeff i))) (support_nonempty.2 h0)
  have m0 : algebraMap K F (P.coeff m) ≠ 0 := (_root_.map_ne_zero _).2 (mem_support_iff.1 hm)
  have h1 : ∀ i : P.support, algebraMap K F (P.coeff i / P.coeff m) ∈ s := fun i => by
    rw [← s.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 m0)]; exact hM _ i.2
  choose c c1 c2 c3 using fun i => hK _ (h1 i)
  let Q : F[X] := C ((∏ i, c i) / algebraMap K F (P.coeff m)) * P.map (algebraMap K F)
  obtain ⟨R, hR⟩ : Q ∈ lifts (algebraMap B F) := (lifts_iff_coeff_lifts _).2 fun i => by
    refine ⟨⟨Q.coeff i, ?_⟩, rfl⟩
    rw [coeff_C_mul, coeff_map]
    by_cases hi : i ∈ P.support
    · have := mul_mem (prod_mem (t := Finset.univ.erase ⟨i, hi⟩) fun k _ => c1 k) (c3 ⟨i, hi⟩)
      rw [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ _), map_div₀] at this
      convert this using 1; ring
    · rw [notMem_support_iff.1 hi]; simp
  have hR : R.map (algebraMap B F) = Q := hR
  refine step B hB s hs hx _ R le_rfl ?_ ⟨m, ?_⟩
  · rw [← eval_map_algebraMap, hR, eval_mul, eval_map_algebraMap, hP, mul_zero]
  · have : (R.coeff m).1 = Q.coeff m := by rw [← hR, coeff_map]; rfl
    rw [this, coeff_C_mul, coeff_map, div_mul_cancel₀ _ m0, map_prod]; simp [c2]
theorem dom {B : Type} [CommRing B] (β : B →+* F) (hβ : Function.Injective β) (I : Ideal B) (hI : I ≠ ⊤) :
    ∃ s : ValuationSubring F, (∀ b, β b ∈ s) ∧ ∀ b ∈ I, s.valuation (β b) < 1 := by
  let e : B ≃+* β.range := RingEquiv.ofBijective β.rangeRestrict ⟨fun a b h => hβ (congrArg Subtype.val h), β.rangeRestrict_surjective⟩
  obtain ⟨s, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (I.comap e.symm) (Ideal.comap_ne_top _ hI)
  exact ⟨s, fun b => h1 ⟨b, rfl⟩, fun b hb => s.mem_nonunits_iff.1 (h2 ⟨e b, by simpa using hb, rfl⟩)⟩
theorem pw {k L ι : Type} [Field k] [Finite k] [Field L] [Algebra k L] [IsAlgClosure k L] [Finite ι] (σ : L ≃ₐ[k] L) (x : ι → L) : ∃ b, ∀ i, σ (x i) = x i ^ Nat.card k ^ b := by
  let M := IntermediateField.adjoin k (Set.range x)
  have : FiniteDimensional k M := IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have : Finite M := Module.finite_of_finite k
  obtain ⟨p, hp⟩ := CharP.exists k
  have := Fact.mk (CharP.char_is_prime k p)
  obtain ⟨b, hb⟩ := FiniteField.exists_forall_apply_eq_pow k p M (σ.restrictNormal M)
  refine ⟨b, fun i => ?_⟩
  have := σ.restrictNormal_commutes M ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  rw [hb] at this
  exact this.symm
end PadicSections.G.FunctionFieldLanglands.FrobeniusPower
