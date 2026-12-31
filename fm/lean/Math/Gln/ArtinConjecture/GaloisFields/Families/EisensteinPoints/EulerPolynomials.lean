import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8E_7a
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

section mult
variable {R : Type} [CommRing R]

lemma coeff_eulerPolynomial_eq_esymm (a : Multiset R) (k : ℕ) :
    (a.map fun z => 1 - C z * X).prod.coeff k = (-1) ^ k * a.esymm k := by
  induction a using Multiset.induction_on generalizing k with
  | empty => rcases k with _ | k <;> simp [Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons z a ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]
    rcases k with _ | k
    · simp [ih, Multiset.esymm]
    · rw [coeff_X_mul, ih, ih]
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
      ring

lemma prod_X_sub_C_eq_of_eulerPolynomial_eq {a b : Multiset R} (hc : a.card = b.card)
    (h : (a.map fun z => 1 - C z * X).prod = (b.map fun z => 1 - C z * X).prod) :
    (a.map fun z => X - C z).prod = (b.map fun z => X - C z).prod := by
  ext k
  rcases le_or_gt k a.card with hk | hk
  · rw [Multiset.prod_X_sub_C_coeff _ hk, Multiset.prod_X_sub_C_coeff _ (hc ▸ hk), ← hc,
      ← coeff_eulerPolynomial_eq_esymm, ← coeff_eulerPolynomial_eq_esymm, h]
  · rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card]),
        coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card, ← hc])]

lemma mult_ext [IsDomain R] {a b : Multiset R} (hc : a.card = b.card)
    (h : (a.map fun z => 1 - C z * X).prod = (b.map fun z => 1 - C z * X).prod) : a = b := by
  simpa [roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots (prod_X_sub_C_eq_of_eulerPolynomial_eq hc h)

lemma exists_sub {ι β : Type} (s : Finset ι) (α : ι → β) : ∀ A : Multiset β, A ≤ s.val.map α →
    ∃ t, t ⊆ s ∧ t.val.map α = A := by
  induction s using Finset.induction_on with
  | empty => exact fun A hA => ⟨∅, subset_rfl, by simp_all⟩
  | insert x s hx ih =>
    intro A hA
    rw [Finset.insert_val_of_notMem hx, Multiset.map_cons] at hA
    by_cases hm : α x ∈ A
    · obtain ⟨t, ht, e⟩ := ih (A.erase (α x)) (Multiset.erase_le_iff_le_cons.2 hA)
      refine ⟨insert x t, Finset.insert_subset_insert _ ht, ?_⟩
      rw [Finset.insert_val_of_notMem fun h => hx (ht h), Multiset.map_cons, e, Multiset.cons_erase hm]
    · obtain ⟨t, ht, e⟩ := ih A ((Multiset.le_cons_of_notMem hm).1 hA)
      exact ⟨t, ht.trans (Finset.subset_insert _ _), e⟩

end mult

section nrm
variable {p : ℕ} [Fact p.Prime]

lemma sub_le (a b : Ql p) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

lemma root_le {P : (Ql p)[X]} (hP : P.Monic) (hc : ∀ k, ‖P.coeff k‖ ≤ 1) {t : Ql p}
    (ht : P.eval t = 0) : ‖t‖ ≤ 1 := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · rw [Monic.natDegree_eq_zero] at h0
    · simp [h0] at ht
    · exact hP
  rw [eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul, add_eq_zero_iff_eq_neg] at ht
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.2 h0.ne') fun i => P.coeff i * t ^ i
  rw [ht, norm_neg, norm_pow, norm_mul, norm_pow] at hle
  have h1 : ‖t‖ ^ i < ‖t‖ ^ P.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have h2 : ‖P.coeff i‖ * ‖t‖ ^ i ≤ ‖t‖ ^ i := mul_le_of_le_one_left (by positivity) (hc i)
  linarith

lemma norm_le_one_of_eulerPolynomial_coeff_le (a : Multiset (Ql p)) (hc : ∀ k, ‖(a.map fun z => 1 - C z * X).prod.coeff k‖ ≤ 1) :
    ∀ z ∈ a, ‖z‖ ≤ 1 := fun z hz => by
  refine root_le (monic_multiset_prod_of_monic _ _ fun i _ => monic_X_sub_C i) (fun k => ?_)
    (t := z) (eval_eq_zero_of_dvd_of_eval_eq_zero (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hz)) (by simp))
  rcases le_or_gt k a.card with hk | hk
  · rw [Multiset.prod_X_sub_C_coeff _ hk, ← coeff_eulerPolynomial_eq_esymm]; exact hc _
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card])]; simp

lemma norm_eisensteinProduct_le_factor {n : ℕ} (α : Fin n → Ql p) (hα : ∀ i, ‖α i‖ ≤ 1) (J : Finset (Fin n)) (h0 : J ≠ ∅)
    (h1 : J ≠ Finset.univ) : ‖ProperSubsetEulerProduct α‖ ≤ ‖1 - ∏ i ∈ J, α i‖ := by
  have hJ : J ∈ Finset.univ.filter fun I : Finset (Fin n) => I ≠ ∅ ∧ I ≠ Finset.univ := by simp [h0, h1]
  rw [ProperSubsetEulerProduct, ← Finset.mul_prod_erase _ _ hJ, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun I _ => (sub_le _ _).trans ?_
  simp only [norm_one, max_le_iff, le_refl, true_and, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hα i

end nrm

lemma exists_lies {K : Fld} [NumberField K] (w : RamanujanSelberg.Pl K) :
    ∃ P f, Lies P w ∧ IsFrob K P f := by
  have := w.isMaximal
  obtain ⟨P, h1, h2⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := DworkFamily.St.Zb) w.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) DworkFamily.St.Zb)).1
          (FaithfulSMul.algebraMap_injective _ _)]; exact bot_le)
  have := h1
  obtain ⟨f, hf⟩ := CharactersWithLocalConditions.exists_frob K P
  exact ⟨P, f, ⟨h1, h2⟩, hf⟩

end ArtinGaloisProofs.F8E_7a
