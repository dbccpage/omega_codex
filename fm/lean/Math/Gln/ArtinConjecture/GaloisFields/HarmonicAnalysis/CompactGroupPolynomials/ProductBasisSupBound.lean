import Mathlib
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading

section FP
variable {V : Type} [Fintype V] {G : V → Type} [∀ v, TopologicalSpace (G v)] [∀ v, CompactSpace (G v)]
  [∀ v, SecondCountableTopology (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
  (μ : ∀ v, Measure (G v)) [∀ v, IsProbabilityMeasure (μ v)]
  {d : V → ℕ} (e : ∀ v, Fin (d v) → G v → ℂ)

def ProductBasisFunction (a : ∀ v, Fin (d v)) (y : ∀ v, G v) : ℂ := ∏ v, e v (a v) (y v)

variable {e}

lemma continuous_productBasisFunction (hc : ∀ v a, Continuous (e v a)) (a : ∀ v, Fin (d v)) : Continuous (ProductBasisFunction e a) :=
  continuous_finset_prod _ fun v _ => (hc v (a v)).comp (continuous_apply v)

lemma integrable_pi_of_continuous {f : (∀ v, G v) → ℂ} (hf : Continuous f) : Integrable f (Measure.pi μ) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_Ep_mul_conj_Ep (ho : ∀ v a b, ∫ x, e v a x * conj (e v b x) ∂μ v = if a = b then 1 else 0)
    (a b : ∀ v, Fin (d v)) : ∫ y, ProductBasisFunction e a y * conj (ProductBasisFunction e b y) ∂Measure.pi μ = if a = b then 1 else 0 := by
  have h : (fun y => ProductBasisFunction e a y * conj (ProductBasisFunction e b y)) =
      fun y => ∏ v, (fun v x => e v (a v) x * conj (e v (b v) x)) v (y v) := by
    funext y; simp [ProductBasisFunction, Finset.prod_mul_distrib, map_prod]
  rw [h]
  erw [integral_fintype_prod_eq_prod (μ := μ) (fun v x => e v (a v) x * conj (e v (b v) x))]
  simp only [ho]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨v, hv⟩ : ∃ v, a v ≠ b v := by
      by_contra hc; push_neg at hc; exact hab (funext hc)
    rw [if_neg hab]; exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

theorem norm_sq_le_integral_mul_sum_productBasis (hc : ∀ v a, Continuous (e v a))
    (ho : ∀ v a b, ∫ x, e v a x * conj (e v b x) ∂μ v = if a = b then 1 else 0)
    (A : Finset (∀ v, Fin (d v))) (F : (∀ v, G v) → ℂ)
    (hF : F ∈ Submodule.span ℂ (Set.range fun a : A => ProductBasisFunction e a.1)) (y : ∀ v, G v) :
    ‖F y‖ ^ 2 ≤ (∫ x, ‖F x‖ ^ 2 ∂Measure.pi μ) * ∑ a ∈ A, ‖ProductBasisFunction e a y‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hF
  have hint : ∀ a b : A, Integrable (fun x => c a * conj (c b) * (ProductBasisFunction e a.1 x * conj (ProductBasisFunction e b.1 x))) (Measure.pi μ) :=
    fun a b => integrable_pi_of_continuous μ (continuous_const.mul ((continuous_productBasisFunction hc _).mul (Complex.continuous_conj.comp (continuous_productBasisFunction hc _))))
  have hI : ∫ x, (∑ a, c a • ProductBasisFunction e a.1) x * conj ((∑ a, c a • ProductBasisFunction e a.1) x) ∂Measure.pi μ =
      ∑ a, c a * conj (c a) := by
    have h1 : (fun x => (∑ a, c a • ProductBasisFunction e a.1) x * conj ((∑ a, c a • ProductBasisFunction e a.1) x)) =
        fun x => ∑ a, ∑ b, c a * conj (c b) * (ProductBasisFunction e a.1 x * conj (ProductBasisFunction e b.1 x)) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      rw [Finset.sum_mul_sum]
      first
        | (refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
        | (conv_lhs => rw [Finset.sum_comm]
           refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
    rw [h1, integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finset_sum _ fun b _ => hint a b]
    simp_rw [integral_const_mul, integral_Ep_mul_conj_Ep μ ho, Subtype.ext_iff.symm]
    simp
  have hN : ((∫ x, ‖(∑ a, c a • ProductBasisFunction e a.1) x‖ ^ 2 ∂Measure.pi μ : ℝ) : ℂ) = ∑ a, ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    simp_rw [← Complex.mul_conj']
    rw [hI]
  have hN' : ∫ x, ‖(∑ a, c a • ProductBasisFunction e a.1) x‖ ^ 2 ∂Measure.pi μ = ∑ a, ‖c a‖ ^ 2 := by
    exact_mod_cast hN
  rw [hN']
  have h2 : ‖(∑ a, c a • ProductBasisFunction e a.1) y‖ ≤ ∑ a : A, ‖c a‖ * ‖ProductBasisFunction e a.1 y‖ := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _))
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : A => ‖c a‖) (fun a => ‖ProductBasisFunction e a.1 y‖)
  have h4 : ∑ a : A, ‖ProductBasisFunction e a.1 y‖ ^ 2 = ∑ a ∈ A, ‖ProductBasisFunction e a y‖ ^ 2 :=
    Finset.sum_coe_sort A (fun a => ‖ProductBasisFunction e a y‖ ^ 2)
  rw [← h4]
  calc ‖(∑ a, c a • ProductBasisFunction e a.1) y‖ ^ 2 ≤ (∑ a : A, ‖c a‖ * ‖ProductBasisFunction e a.1 y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ _ := h3
end FP

end ArtinGaloisProofs.CompactGroupHaarGrading
