import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.CuttingPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Statement
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.ConstantValuations
import Gln.AnabelianGeometry.Foundations.Algebra.Polynomials.BihomogeneousZeroSetUnion
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.ClosednessBihomogeneous
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁]

theorem coeff_mul_mem_place (P : HPlace k K₁) {σ : Type} {a b : MvPolynomial σ K₁}
    (ha : ∀ d, a.coeff d ∈ P.1) (hb : ∀ d, b.coeff d ∈ P.1) : ∀ d, (a * b).coeff d ∈ P.1 := by
  classical
  intro d
  rw [CompatibilityTheory.MvPolynomial.coeff_mul]
  exact sum_mem fun x _ => P.1.mul_mem _ _ (ha _) (hb _)

theorem coeff_one_mem_place (P : HPlace k K₁) {σ : Type} :
    ∀ d, (1 : MvPolynomial σ K₁).coeff d ∈ P.1 := by
  classical
  intro d
  rw [CompatibilityTheory.MvPolynomial.coeff_one]
  split_ifs
  · exact P.1.one_mem
  · exact P.1.zero_mem

theorem coeff_prod_mem_place (P : HPlace k K₁) {σ ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ K₁) (hf : ∀ i ∈ s, ∀ d, (f i).coeff d ∈ P.1) :
    ∀ d, (∏ i ∈ s, f i).coeff d ∈ P.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_one_mem_place P
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mul_mem_place P (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem coeff_map_algebraMap_mem_place (P : HPlace k K₁) {σ : Type} (q : MvPolynomial σ k) :
    ∀ d, (MvPolynomial.map (algebraMap k K₁) q).coeff d ∈ P.1 := by
  intro d
  rw [CompatibilityTheory.MvPolynomial.coeff_map]
  exact P.2.1 _

theorem coeff_mem_place_of_coeffs (P : HPlace k K₁) {σ : Type} {h : MvPolynomial σ K₁}
    (hh : ∀ c ∈ h.coeffs, c ∈ P.1) : ∀ d, h.coeff d ∈ P.1 := by
  intro d
  by_cases h0 : h.coeff d = 0
  · rw [h0]; exact P.1.zero_mem
  · exact hh _ (MvPolynomial.coeff_mem_coeffs d h0)

theorem exists_polynomial_reduction_of_coeff_mem [IsAlgClosed k] (hK : IsFunField k K₁) (P : HPlace k K₁) {σ : Type}
    (h : MvPolynomial σ K₁) (hh : ∀ d, h.coeff d ∈ P.1) : ∃ hb, E2RedAt P h hb := by
  classical
  have hv : ∀ c : K₁, c ∈ P.1 → ∃ a : k, VValAt P c a := fun c hc => PadicSections.V.CPDeg1_value hK P hc
  let f : K₁ → k := fun c => if hc : c ∈ P.1 ∧ c ≠ 0 then (hv c hc.1).choose else 0
  have hf0 : f 0 = 0 := by simp [f]
  refine ⟨∑ d ∈ h.support, MvPolynomial.monomial d (f (h.coeff d)), fun d => ?_⟩
  have hc : (∑ d ∈ h.support, MvPolynomial.monomial d (f (h.coeff d))).coeff d = f (h.coeff d) := by
    rw [CompatibilityTheory.MvPolynomial.coeff_sum]
    simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hd, hf0]
  rw [hc]
  by_cases h0 : h.coeff d = 0
  · rw [h0, hf0]; simp [VValAt]
  · have e : f (h.coeff d) = (hv _ (hh d)).choose := by
      simp only [f, dif_pos (And.intro (hh d) h0)]
    rw [e]; exact (hv _ (hh d)).choose_spec

theorem redAt_reductionAtPlace [IsAlgClosed k] (hK : IsFunField k K₁) (P : HPlace k K₁) {σ : Type}
    (h : MvPolynomial σ K₁) (hh : ∀ d, h.coeff d ∈ P.1) : E2RedAt P h (ReductionAtPlace P h) := by
  have hex := exists_polynomial_reduction_of_coeff_mem hK P h hh
  unfold ReductionAtPlace
  rw [dif_pos hex]
  exact hex.choose_spec

theorem eval_reductionAtPlace_eq_zero_iff [IsAlgClosed k] (hK : IsFunField k K₁) (P : HPlace k K₁) {r r' : ℕ}
    (h : MvPolynomial (Fin r ⊕ Fin r') K₁) (hh : ∀ d, h.coeff d ∈ P.1) (s : Fin r → k)
    (s' : Fin r' → k) :
    MvPolynomial.eval (Sum.elim s s') (ReductionAtPlace P h) = 0 ↔ JRedZero P h s s' := by
  have h1 := valuation_eval_sub_eval_reduction_lt_one P (Sum.elim s s') h _ (redAt_reductionAtPlace hK P h hh)
  unfold JRedZero
  constructor
  · intro h0
    rw [h0, map_zero, sub_zero] at h1
    exact h1
  · intro hlt
    by_contra hne
    have hc := hPlace_valuation_algebraMap_eq_one P hne
    have e : algebraMap k K₁ (MvPolynomial.eval (Sum.elim s s') (ReductionAtPlace P h)) =
        MvPolynomial.eval (fun x => algebraMap k K₁ (Sum.elim s s' x)) h -
          (MvPolynomial.eval (fun x => algebraMap k K₁ (Sum.elim s s' x)) h -
            algebraMap k K₁ (MvPolynomial.eval (Sum.elim s s') (ReductionAtPlace P h))) := by ring
    have h2 : P.1.valuation (algebraMap k K₁ (MvPolynomial.eval (Sum.elim s s') (ReductionAtPlace P h))) < 1 := by
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hlt h1)
    rw [hc] at h2
    exact lt_irrefl _ h2

theorem valuation_mul_lt_one_iff_of_le_one (P : HPlace k K₁) {a b : K₁} (ha : P.1.valuation a ≤ 1)
    (hb : P.1.valuation b ≤ 1) :
    P.1.valuation (a * b) < 1 ↔ P.1.valuation a < 1 ∨ P.1.valuation b < 1 := by
  rw [map_mul]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h1 : P.1.valuation a = 1 := le_antisymm ha hc.1
    have h2 : P.1.valuation b = 1 := le_antisymm hb hc.2
    rw [h1, h2, one_mul] at h
    exact lt_irrefl _ h
  · rintro (h | h)
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) h
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) h

theorem valuation_eval_sum_elim_le_one (P : HPlace k K₁) {r r' : ℕ} (h : MvPolynomial (Fin r ⊕ Fin r') K₁)
    (hh : ∀ d, h.coeff d ∈ P.1) (s : Fin r → k) (s' : Fin r' → k) :
    P.1.valuation (MvPolynomial.eval (fun x => algebraMap k K₁ (Sum.elim s s' x)) h) ≤ 1 :=
  valuation_eval_constants_le P (Sum.elim s s') h fun d => (P.1.valuation_le_one_iff _).2 (hh d)

theorem jRedZero_mul_iff (P : HPlace k K₁) {r r' : ℕ} {a b : MvPolynomial (Fin r ⊕ Fin r') K₁}
    (ha : ∀ d, a.coeff d ∈ P.1) (hb : ∀ d, b.coeff d ∈ P.1) (s : Fin r → k) (s' : Fin r' → k) :
    JRedZero P (a * b) s s' ↔ JRedZero P a s s' ∨ JRedZero P b s s' := by
  unfold JRedZero
  rw [map_mul]
  exact valuation_mul_lt_one_iff_of_le_one P (valuation_eval_sum_elim_le_one P a ha s s') (valuation_eval_sum_elim_le_one P b hb s s')

theorem not_reducesToZero_one (P : HPlace k K₁) {r r' : ℕ} (s : Fin r → k) (s' : Fin r' → k) :
    ¬ JRedZero P (1 : MvPolynomial (Fin r ⊕ Fin r') K₁) s s' := by
  unfold JRedZero
  rw [map_one, map_one]
  exact lt_irrefl _

theorem jRedZero_prod_iff (P : HPlace k K₁) {r r' : ℕ} {ι : Type} (t : Finset ι)
    (f : ι → MvPolynomial (Fin r ⊕ Fin r') K₁) (hf : ∀ i ∈ t, ∀ d, (f i).coeff d ∈ P.1)
    (s : Fin r → k) (s' : Fin r' → k) :
    JRedZero P (∏ i ∈ t, f i) s s' ↔ ∃ i ∈ t, JRedZero P (f i) s s' := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using not_reducesToZero_one P s s'
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, jRedZero_mul_iff P (hf a (Finset.mem_insert_self a t))
      (coeff_prod_mem_place P t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    simp only [Finset.mem_insert, exists_eq_or_imp]

theorem jRedZero_map_iff (P : HPlace k K₁) {r r' : ℕ} (q : MvPolynomial (Fin r ⊕ Fin r') k)
    (s : Fin r → k) (s' : Fin r' → k) :
    JRedZero P (MvPolynomial.map (algebraMap k K₁) q) s s' ↔
      MvPolynomial.eval (Sum.elim s s') q = 0 := by
  unfold JRedZero
  rw [eval_algebraMap_map_eq_algebraMap_eval]
  constructor
  · intro h
    by_contra hne
    rw [hPlace_valuation_algebraMap_eq_one P hne] at h
    exact lt_irrefl _ h
  · intro h
    rw [h, map_zero, map_zero]
    exact zero_lt_one

open Classical in
theorem forall_jRedZero_mul_prod_piFinset_iff (P : HPlace k K₁) {r r' : ℕ} {ι : Type} [Fintype ι]
    (L : MvPolynomial (Fin r ⊕ Fin r') K₁) (hL : ∀ d, L.coeff d ∈ P.1)
    (T : ι → Finset (MvPolynomial (Fin r ⊕ Fin r') K₁)) (hT : ∀ i, ∀ h ∈ T i, ∀ d, h.coeff d ∈ P.1)
    (s : Fin r → k) (s' : Fin r' → k) :
    (∀ q ∈ (Fintype.piFinset T).image (fun f => L * ∏ i, f i), JRedZero P q s s') ↔
      (JRedZero P L s s' ∨ ∃ i, ∀ h ∈ T i, JRedZero P h s s') := by
  classical
  have key : ∀ f ∈ Fintype.piFinset T, (JRedZero P (L * ∏ i, f i) s s' ↔
      JRedZero P L s s' ∨ ∃ i, JRedZero P (f i) s s') := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [jRedZero_mul_iff P hL (coeff_prod_mem_place P _ f fun i _ => hT i _ (hf i)),
      jRedZero_prod_iff P _ f (fun i _ => hT i _ (hf i))]
    simp
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hL0, hc⟩ := hc
    choose f hf hfn using hc
    have hm : f ∈ Fintype.piFinset T := Fintype.mem_piFinset.2 hf
    have := (key f hm).1 (h _ (Finset.mem_image_of_mem _ hm))
    rcases this with h1 | ⟨i, hi⟩
    · exact hL0 h1
    · exact hfn i hi
  · intro h q hq
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hq
    rw [key f hf]
    rcases h with h1 | ⟨i, hi⟩
    · exact Or.inl h1
    · exact Or.inr ⟨i, hi _ (Fintype.mem_piFinset.1 hf i)⟩

open Classical in
theorem bihomogeneous_mul_prod_image {ι : Type} [Fintype ι]
    (L : MvPolynomial (Fin 3 ⊕ Fin 3) K₁) (hL : JBiHom L)
    (T : ι → Finset (MvPolynomial (Fin 3 ⊕ Fin 3) K₁)) (hT : ∀ i, ∀ h ∈ T i, JBiHom h) :
    ∀ q ∈ (Fintype.piFinset T).image (fun f => L * ∏ i, f i), IsBihomogeneousForm q := by
  classical
  intro q hq
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hq
  rw [Fintype.mem_piFinset] at hf
  apply netBihom_of_bihom
  obtain ⟨a, b, ha, hb⟩ := hL
  obtain ⟨c, d, hc, hd⟩ := bihomogeneous_finset_prod Finset.univ f fun i _ => hT i _ (hf i)
  exact ⟨a + c, b + d, ha.mul hc, hb.mul hd⟩

end G
end PadicSections

end
