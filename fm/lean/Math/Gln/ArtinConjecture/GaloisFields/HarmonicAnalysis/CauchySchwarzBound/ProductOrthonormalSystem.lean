import Mathlib
set_option autoImplicit false
open MeasureTheory Complex
open scoped ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.hCS
section fin
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ v, MeasurableSpace (G v)]
  (μ : ∀ v, Measure (G v)) [∀ v, IsProbabilityMeasure (μ v)]
  {I : ι → Type} (e : ∀ v, I v → G v → ℂ)

def BoundedMeasurable {X : Type} [MeasurableSpace X] (f : X → ℂ) : Prop := Measurable f ∧ ∃ C, ∀ x, ‖f x‖ ≤ C

theorem BoundedMeasurable.integrable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℂ} (h : BoundedMeasurable f) :
    Integrable f ν := by
  obtain ⟨C, hC⟩ := h.2
  exact Integrable.of_bound h.1.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem BoundedMeasurable.mul {X : Type} [MeasurableSpace X] {f g : X → ℂ} (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) : BoundedMeasurable (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.mul hg.1, C * D, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem BoundedMeasurable.conj {X : Type} [MeasurableSpace X] {f : X → ℂ} (hf : BoundedMeasurable f) : BoundedMeasurable (fun x => conj (f x)) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨Complex.continuous_conj.measurable.comp hf.1, C, fun x => by rw [Complex.norm_conj]; exact hC x⟩

theorem BoundedMeasurable.const {X : Type} [MeasurableSpace X] (c : ℂ) : BoundedMeasurable (fun _ : X => c) := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem BoundedMeasurable.sum {X : Type} [MeasurableSpace X] {κ : Type} (T : Finset κ) {f : κ → X → ℂ} (hf : ∀ k ∈ T, BoundedMeasurable (f k)) :
    BoundedMeasurable (fun x => ∑ k ∈ T, f k x) := by
  classical
  induction T using Finset.induction with
  | empty => simpa using BoundedMeasurable.const (X := X) 0
  | @insert a T ha ih =>
    have h1 := hf a (Finset.mem_insert_self a T)
    have h2 := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
    obtain ⟨C, hC⟩ := h1.2
    obtain ⟨D, hD⟩ := h2.2
    refine ⟨?_, C + D, fun x => ?_⟩
    · simp only [Finset.sum_insert ha]; exact h1.1.add h2.1
    · simp only [Finset.sum_insert ha]; exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))

theorem BoundedMeasurable.prod {X : Type} [MeasurableSpace X] {κ : Type} (T : Finset κ) {f : κ → X → ℂ} (hf : ∀ k ∈ T, BoundedMeasurable (f k)) :
    BoundedMeasurable (fun x => ∏ k ∈ T, f k x) := by
  classical
  induction T using Finset.induction with
  | empty => simpa using BoundedMeasurable.const (X := X) 1
  | @insert a T ha ih =>
    have h := (hf a (Finset.mem_insert_self a T)).mul (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
    simpa only [Finset.prod_insert ha] using h

def E (k : ∀ v, I v) (g : ∀ v, G v) : ℂ := ∏ v, e v (k v) (g v)

structure IsLocalOrthonormalSystem : Prop where
  bm : ∀ v k, BoundedMeasurable (e v k)
  orth : ∀ v k k', ∫ h, conj (e v k h) * e v k' h ∂μ v = if k = k' then 1 else 0

theorem boundedMeasurable_product_system {e} (h : IsLocalOrthonormalSystem μ e) (k : ∀ v, I v) : BoundedMeasurable (E e k) :=
  BoundedMeasurable.prod Finset.univ fun v _ => ⟨(h.bm v (k v)).1.comp (measurable_pi_apply v),
    (h.bm v (k v)).2.choose, fun g => (h.bm v (k v)).2.choose_spec (g v)⟩

theorem E_orth {e} (h : IsLocalOrthonormalSystem μ e) (k k' : ∀ v, I v) :
    ∫ g, conj (E e k g) * E e k' g ∂Measure.pi μ = if k = k' then 1 else 0 := by
  have e1 : (fun g => conj (E e k g) * E e k' g) = fun g : ∀ v, G v => ∏ v, (conj (e v (k v) (g v)) * e v (k' v) (g v)) := by
    funext g; simp [E, map_prod, Finset.prod_mul_distrib]
  rw [e1, integral_fintype_prod_eq_prod (f := fun v x => conj (e v (k v) x) * e v (k' v) x)]
  simp_rw [h.orth]
  by_cases hk : k = k'
  · subst hk; simp
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hk
    rw [if_neg hk]; exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

theorem E_V (k : ∀ v, I v) (Vv : ∀ v, G v → ℂ) :
    ∫ g, E e k g * ∏ v, Vv v (g v) ∂Measure.pi μ = ∏ v, ∫ x, e v (k v) x * Vv v x ∂μ v := by
  rw [← integral_fintype_prod_eq_prod]; congr 1; funext g; simp [E, Finset.prod_mul_distrib]

end fin

section fin2
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ v, MeasurableSpace (G v)]
  (μ : ∀ v, Measure (G v)) [∀ v, IsProbabilityMeasure (μ v)]
  {I : ι → Type} {e : ∀ v, I v → G v → ℂ}

theorem integral_norm_sq_sum_eq_sum_norm_sq (h : IsLocalOrthonormalSystem μ e) (T : Finset (∀ v, I v)) (α : (∀ v, I v) → ℂ) :
    ∫ g, ‖∑ k ∈ T, α k * E e k g‖ ^ 2 ∂Measure.pi μ = ∑ k ∈ T, ‖α k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have e1 : (fun g => ((‖∑ k ∈ T, α k * E e k g‖ ^ 2 : ℝ) : ℂ)) =
      fun g => ∑ k ∈ T, ∑ k' ∈ T, (conj (α k) * α k') * (conj (E e k g) * E e k' g) := by
    funext g
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    rw [map_mul]; ring
  have hi : ∀ k k', Integrable (fun g => conj (E e k g) * E e k' g) (Measure.pi μ) := fun k k' =>
    ((boundedMeasurable_product_system μ h k).conj.mul (boundedMeasurable_product_system μ h k')).integrable
  rw [e1, integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun k' _ => (hi k k').const_mul _)]
  simp_rw [integral_finsetSum _ (fun k' _ => (hi _ k').const_mul _), integral_const_mul, E_orth μ h]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hk, if_true]
  rw [Complex.conj_mul']

theorem cs_main (h : IsLocalOrthonormalSystem μ e) (Vv : ∀ v, G v → ℂ) (hV : ∀ v, BoundedMeasurable (Vv v))
    (T : Finset (∀ v, I v)) (α : (∀ v, I v) → ℂ) (J : ∀ v, Finset (I v)) (hT : ∀ k ∈ T, ∀ v, k v ∈ J v)
    (q : ι → ℝ) (hq : ∀ v, 1 ≤ q v) (s : ∀ v, I v → ℕ) (l x : ℝ) (hx : 0 ≤ x)
    (hl0 : 0 ≤ l) (hl : ∀ k ∈ T, ∏ v, q v ^ s v (k v) ≤ l) :
    ‖∫ g, (∑ k ∈ T, α k * E e k g) * ∏ v, Vv v (g v) ∂Measure.pi μ‖ ≤
      Real.sqrt (∫ g, ‖∑ k ∈ T, α k * E e k g‖ ^ 2 ∂Measure.pi μ) * l ^ x *
      Real.sqrt (∏ v, ∑ j ∈ J v, ‖∫ y, e v j y * Vv v y ∂μ v‖ ^ 2 * q v ^ (-2 * x * s v j)) := by
  set d : ∀ v, I v → ℂ := fun v j => ∫ y, e v j y * Vv v y ∂μ v with hd
  set D : (∀ v, I v) → ℂ := fun k => ∏ v, d v (k v) with hD
  have hVb : BoundedMeasurable (fun g : ∀ v, G v => ∏ v, Vv v (g v)) :=
    BoundedMeasurable.prod Finset.univ fun v _ => ⟨(hV v).1.comp (measurable_pi_apply v), (hV v).2.choose,
      fun g => (hV v).2.choose_spec (g v)⟩
  have e1 : ∫ g, (∑ k ∈ T, α k * E e k g) * ∏ v, Vv v (g v) ∂Measure.pi μ = ∑ k ∈ T, α k * D k := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun k _ => (((boundedMeasurable_product_system μ h k).mul hVb).integrable).const_mul (α k) |>.congr
      (Filter.Eventually.of_forall fun g => by simp only; ring))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_assoc]; rw [integral_const_mul, E_V]
  rw [e1, integral_norm_sq_sum_eq_sum_norm_sq μ h]
  have hq0 : ∀ v, 0 < q v := fun v => lt_of_lt_of_le one_pos (hq v)
  have hDk : ∀ k ∈ T, ‖D k‖ ^ 2 ≤ l ^ (2 * x) * ∏ v, (‖d v (k v)‖ ^ 2 * q v ^ (-2 * x * s v (k v))) := by
    intro k hk
    have hprod : ∏ v, q v ^ (2 * x * s v (k v)) ≤ l ^ (2 * x) := by
      have e2 : ∀ v, q v ^ (2 * x * s v (k v)) = (q v ^ s v (k v)) ^ (2 * x) := fun v => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hq0 v).le]; ring_nf
      simp_rw [e2]
      rw [Real.finsetProd_rpow _ _ (fun v _ => pow_nonneg (hq0 v).le _)]
      exact Real.rpow_le_rpow (Finset.prod_nonneg fun v _ => pow_nonneg (hq0 v).le _) (hl k hk) (by linarith)
    have e3 : ‖D k‖ ^ 2 = (∏ v, (‖d v (k v)‖ ^ 2 * q v ^ (-2 * x * s v (k v)))) * ∏ v, q v ^ (2 * x * s v (k v)) := by
      rw [← Finset.prod_mul_distrib, hD, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [mul_assoc, ← Real.rpow_add (hq0 v)]; ring_nf; rw [Real.rpow_zero, mul_one]
    rw [e3, mul_comm (l ^ (2 * x))]
    exact mul_le_mul_of_nonneg_left hprod (Finset.prod_nonneg fun v _ =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hq0 v).le _))
  have hsum : ∑ k ∈ T, ‖D k‖ ^ 2 ≤ l ^ (2 * x) *
      ∏ v, ∑ j ∈ J v, ‖d v j‖ ^ 2 * q v ^ (-2 * x * s v j) := by
    refine (Finset.sum_le_sum hDk).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hl0 _)
    rw [Finset.prod_univ_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Fintype.mem_piFinset.mpr (hT k hk)) ?_
    intro k _ _; exact Finset.prod_nonneg fun v _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hq0 v).le _)
  calc ‖∑ k ∈ T, α k * D k‖ ≤ ∑ k ∈ T, ‖α k‖ * ‖D k‖ := (norm_sum_le _ _).trans (by simp_rw [norm_mul]; rfl)
    _ ≤ Real.sqrt (∑ k ∈ T, ‖α k‖ ^ 2) * Real.sqrt (∑ k ∈ T, ‖D k‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (∑ k ∈ T, ‖α k‖ ^ 2) * Real.sqrt (l ^ (2 * x) * ∏ v, ∑ j ∈ J v, ‖d v j‖ ^ 2 * q v ^ (-2 * x * s v j)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (Real.rpow_nonneg hl0 _), mul_assoc]
      congr 2
      rw [show 2 * x = x * (2 : ℕ) by push_cast; ring, Real.rpow_mul hl0, Real.rpow_natCast,
        Real.sqrt_sq (Real.rpow_nonneg hl0 _)]
end fin2
end ArtinGaloisProofs.hCS
