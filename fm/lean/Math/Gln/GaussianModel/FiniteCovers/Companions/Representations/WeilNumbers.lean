import Gln.GaussianModel.FiniteCovers.Companions.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.PowerSums

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Reps
open Polynomial Module IntermediateField
open scoped ComplexConjugate

variable {c : ℝ} {α : ℂ} {E : Subfield ℂ} {m N a p : ℕ}

structure IsWeilNumber (c : ℝ) (α : ℂ) : Prop where
  integral : IsIntegral ℤ α
  norm_eq : ∀ β ∈ (minpoly ℚ α).aroots ℂ, ‖β‖ = c

theorem IsWeilNumber.norm_map (h : IsWeilNumber c α) (σ : ℂ →+* ℂ) : ‖σ α‖ = c :=
  h.2 _ (mem_aroots.2 ⟨minpoly.ne_zero h.1.tower_top, minpoly.aeval_algHom ℚ σ.toRatAlgHom α⟩)

variable (E) in
theorem exists_real_field [NumberField E] : ∃ F : Subfield ℝ, NumberField F ∧ ∀ x ∈ E, x.re ∈ F := by
  let b := finBasis ℚ E
  let r : E →ₗ[ℚ] ℝ := (Complex.reAddGroupHom.comp E.subtype.toAddMonoidHom).toRatLinearMap
  let K := adjoin ℚ (Set.range (r ∘ b))
  have (x : E) : IsIntegral ℚ x.1.re := by
    have i : IsIntegral ℚ x.1 := (Algebra.IsIntegral.isIntegral x).map E.subtype.toRatAlgHom
    rw [← isIntegral_algebraMap_iff (B := ℂ), Complex.coe_algebraMap, Complex.re_eq_add_conj]
    exact (i.add (i.map (starRingEnd ℂ).toRatAlgHom)).mul (isIntegral_natCast 2).inv
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin (Set.forall_mem_range.2 fun _ => this _)
  refine ⟨K.toSubfield, NumberField.of_module_finite ℚ K, fun x i => ?_⟩
  exact Submodule.span_le (p := K.toSubalgebra.toSubmodule.comap r).2 (Set.range_subset_iff.2 fun i => subset_adjoin _ _ ⟨i, rfl⟩) (b.mem_span ⟨x, i⟩)

theorem natDegree_minpoly_le [NumberField E] {Q : ℂ[X]} (monic : Q.Monic) (h : ∀ i, Q.coeff i ∈ E) (root : α ∈ Q.roots) :
    (minpoly ℚ α).natDegree ≤ finrank ℚ E * Q.natDegree := by
  obtain ⟨P, rfl, deg, monic⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap E ℂ) ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, h i⟩, rfl⟩) monic
  have zero : aeval α P = 0 := (mem_aroots.1 root).2
  have i : IsIntegral E α := ⟨P, monic, zero⟩
  have := adjoin.finiteDimensional i
  have := NumberField.of_module_finite E E⟮α⟯
  grw [← deg, ← natDegree_le_natDegree (minpoly.min E α monic zero), ← adjoin.finrank i, finrank_mul_finrank,
    ← minpoly.natDegree_le (A := ℚ) (AdjoinSimple.gen E α)]
  exact (congrArg natDegree (minpoly.algHom_eq (algebraMap E⟮α⟯ ℂ).toRatAlgHom Subtype.val_injective (AdjoinSimple.gen E α))).le

theorem separable_expand {Q : ℂ[X]} (h : Q.Separable) (zero : Q.coeff 0 ≠ 0) (pos : 0 < m) : (expand ℂ m Q).Separable := by
  rw [Separable, derivative_expand]
  refine (IsCoprime.map h (expand ℂ m).toRingHom).mul_right (.mul_right ?_ (irreducible_X.coprime_iff_not_dvd.2 ?_).symm.pow_right)
  · exact isCoprime_one_right.of_isCoprime_of_dvd_right (isUnit_C.2 (Nat.cast_ne_zero.2 pos.ne').isUnit).dvd
  · simpa [X_dvd_iff, coeff_expand pos]

theorem exists_weilPoly (s : Finset ℂ) (pos : 0 < m) (hp : 0 < p) (h : ∀ α ∈ s, IsWeilNumber ((√p ^ a) ^ m) α ∧ (minpoly ℚ α).natDegree ≤ N) :
    ∃ Q, IsWeilPoly (s.card * N * m) a p (expand ℤ m Q) ∧ ∀ α ∈ s, aeval α Q = 0 := by
  classical
  let Q := ∏ P ∈ s.image (minpoly ℤ), P
  have rat {α} (i : α ∈ s) := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (h α i).1.1
  have monic : Q.Monic := monic_prod_of_monic _ _ (Finset.forall_mem_image.2 fun α i => minpoly.monic (h α i).1.1)
  have norm (β : ℂ) (e : aeval β Q = 0) : ‖β‖ = (√p ^ a) ^ m := by
    obtain ⟨α, i, e⟩ := Finset.exists_mem_image.1 (Finset.prod_eq_zero_iff.1 ((map_prod ..).symm.trans e))
    exact (h α i).1.2 β (mem_aroots.2 ⟨minpoly.ne_zero (h α i).1.1.tower_top, by rwa [rat i, aeval_map_algebraMap]⟩)
  have sep : (Q.map (algebraMap ℤ ℚ)).Separable := by
    have int {α} (i : α ∈ s) : IsIntegral ℚ α := (h α i).1.1.tower_top
    rw [Polynomial.map_prod]
    refine separable_prod' (Finset.forall_mem_image.2 fun α i => Finset.forall_mem_image.2 fun β j ne => ?_)
      (Finset.forall_mem_image.2 fun α i => rat i ▸ (minpoly.irreducible (int i)).separable)
    rw [← rat i, ← rat j, (minpoly.irreducible (int i)).coprime_iff_not_dvd]
    refine fun d => ne (Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective ?_)
    rw [← rat i, ← rat j]
    exact eq_of_monic_of_associated (minpoly.monic (int i)) (minpoly.monic (int j)) ((minpoly.irreducible (int i)).associated_of_dvd (minpoly.irreducible (int j)) d)
  refine ⟨Q, ⟨monic.expand pos, ?_, nodup_roots ?_, fun β i => ?_⟩, fun α i => ?_⟩
  · grw [natDegree_expand, natDegree_prod_le, Finset.sum_le_card_nsmul _ _ N, smul_eq_mul, Finset.card_image_le]
    exact Finset.forall_mem_image.2 fun α i => by rw [← (minpoly.monic (h α i).1.1).natDegree_map (algebraMap ℤ ℚ), ← rat i]; exact (h α i).2
  · rw [map_expand]
    refine separable_expand (by simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] using sep.map (f := algebraMap ℚ ℂ)) (fun e => ?_) pos
    exact absurd (norm 0 (by simpa [← coeff_zero_eq_aeval_zero'] using e)) (by rw [norm_zero]; positivity)
  · rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) pos.ne', ← norm_pow]
    exact norm _ (by rw [← expand_aeval]; exact (mem_aroots.1 i).2)
  · exact (map_prod ..).trans (Finset.prod_eq_zero (Finset.mem_image_of_mem _ i) (minpoly.aeval ℤ α))

theorem sum_expand {K : Type*} [CommRing K] (Q : ℤ[X]) (u : ℕ → K) :
    ∑ i ∈ .range ((expand ℤ m Q).natDegree + 1), (expand ℤ m Q).coeff i * u i = ∑ i ∈ .range (Q.natDegree + 1), Q.coeff i * u (m * i) := by
  rw [← sum_over_range (f := fun i (c : ℤ) => c * u i) _ (by simp), ← sum_over_range (f := fun i (c : ℤ) => c * u (m * i)) _ (by simp)]
  induction Q using Polynomial.induction_on' with
  | add P Q a b => rw [map_add, sum_add_index, sum_add_index, a, b] <;> simp [add_mul]
  | monomial n c => simp [mul_comm]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Reps
