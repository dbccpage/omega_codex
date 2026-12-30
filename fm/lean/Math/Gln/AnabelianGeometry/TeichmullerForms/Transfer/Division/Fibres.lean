import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Division.Generation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Division
open Submodule
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {K : IntermediateField Qbar F} {t e : Set F}
  {s f : F} {d j n : ℕ} {C : Coordinates F d} {U : Submodule Qbar F} {z : Point F}

theorem value_sub_algebraMap (hf : f ∈ z.ring) (c : Qbar) : z (f - algebraMap Qbar F c) = z f - c := by
  rw [z.value_sub hf (z.algebraMap_mem c), z.value_algebraMap]

theorem mem_topForms_linearEquations (ht : IsLinearSystem K t) (hs : s ∈ t) (he : e.Nonempty)
    (hf : f ∈ C.topForms (e * t ^ n)) (hf' : f ∈ chartForms C K t (e * linearEquations t s z ^ n) s) :
    f ∈ C.topForms (e * linearEquations t s z ^ n) := by
  have hne : (e * linearEquations t s z ^ n).Nonempty := he.mul (ht.nonempty.image _).pow
  have hs₀ := ht.ne_zero hs
  refine (C.mem_topForms hne).2 fun z' => ?_
  by_cases hz' : z'.InChart t s
  · obtain ⟨k, hk, -⟩ := (mem_chartForms ht hs).1 hf'
    obtain ⟨_, ⟨ε, hε, τ, hτ, rfl⟩, y, hy, h, hh, hk⟩ := (C.mem_topForms (hne.mul ht.nonempty.pow)).1 hk z'
    refine ⟨ε, hε, y, hy, _, mul_mem hh ((hz'.pow k).2 τ hτ), ?_⟩
    field_simp
    linear_combination hk
  · obtain ⟨s', hs'⟩ := ht.exists_inChart z'
    have hs'₀ := ht.ne_zero hs'.1
    have h₀ : z' (s / s') = 0 := by simpa [hs'.inChart_iff ht, hs] using hz'
    have h₁ : z' ((s' - z (s' / s) • s) / s') ≠ 0 := by
      rw [sub_div, div_self hs'₀, smul_div_assoc, z'.value_sub (one_mem _) (z'.smul_mem _ (hs'.2 s hs))]
      simp [h₀]
    have h₂ := (div_ne_zero_iff.1 (z'.ne_zero_of_value_ne_zero h₁)).1
    obtain ⟨_, ⟨ε, hε, τ, hτ, rfl⟩, y, hy, h, hh, rfl⟩ := (C.mem_topForms (he.mul ht.nonempty.pow)).1 hf z'
    refine ⟨_, Set.mul_mem_mul hε (Set.pow_mem_pow ⟨s', hs'.1, rfl⟩), y, hy, _,
      mul_mem (mul_mem hh ((hs'.pow n).2 τ hτ)) (pow_mem (z'.inv_mem h₁) n), ?_⟩
    simp only [inv_div, div_pow]
    field_simp

namespace SkodaOn
variable (h : SkodaOn C K t) (he : IsFree K t e) (hs : s ∈ t)
include h he hs

theorem mem_mul_poleForms_of_pow (hj : d + 2 ≤ j) (hf : f ∈ poleForms C K t e s (j + 1))
    (hf' : f ∈ fibreEquations t s z ^ (d + 2) * chartForms C K t e s) :
    f ∈ fibreEquations t s z * poleForms C K t e s j := by
  have ht := h.isLinearSystem
  have hs₀ := ht.ne_zero hs
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hl := linearEquations_subset (z := z) ht hs
  have hle : fibreEquations t s z ^ (d + 2) * chartForms C K t e s ≤ divBy (s ^ (i + (d + 2) + 1))
      (chartForms C K t (e * t ^ i * t * linearEquations t s z ^ (d + 2)) s) := by
    refine mul_le.2 fun g hg ω hω => ?_
    rw [fibreEquations, divBy_pow hs₀, span_pow, mem_divBy] at hg
    obtain ⟨k, hk⟩ := (mem_chartForms ht hs).1 hω
    refine (mem_chartForms ht hs).2 ⟨k, ?_⟩
    convert mul_mem_forms (pow_mem_sections (subset_sections ht.subset hs) (i + 1)) (mul_mem_forms
      (span_le.2 (pow_subset_sections (subset_sections fun _ h => mem_of_mem_sections (hl h)) _) hg) hk) using 1
    · rw [pow_succ t i]
      generalize t ^ i = t₁, t ^ k = t₂
      ac_rfl
    · rw [LinearMap.mulRight_apply]
      ring
  have hei := he.mul ht (ht.isFree.pow ht i)
  have := h.forms_le (u := linearEquations t s z) (a := 1) hei (ht.finite.image _) (by simpa using hl)
    ⟨mem_topForms_linearEquations ht hs (hei.1.mul ht).nonempty
      (by rw [mul_assoc e, mul_assoc e, ← pow_succ, ← pow_add, add_right_comm i 1]; exact hf.1) (hle hf'), hf.2⟩
  rw [one_mul, mul_assoc e, ← pow_add] at this
  rwa [fibreEquations, poleForms, divBy_mul hs₀ (pow_ne_zero _ hs₀), ← pow_succ']

theorem mem_mul_poleForms (hj : d + 2 + d ≤ j) (hf : f ∈ poleForms C K t e s (j + 1))
    (hf' : f ∈ fibreEquations t s z * chartForms C K t e s) :
    f ∈ fibreEquations t s z * poleForms C K t e s j := by
  have := mul_le_mul' le_rfl (h.chartForms_le_sup_pow he hs z hj) hf'
  rw [Submodule.mul_sup, ← mul_assoc, ← pow_succ'] at this
  obtain ⟨f₁, h₁, f₂, h₂, rfl⟩ := mem_sup.1 this
  exact add_mem h₁ (h.mem_mul_poleForms_of_pow he hs (by omega)
    ((Submodule.add_mem_iff_right _ (fibreEquations_mul_le h.isLinearSystem hs h₁)).1 hf) h₂)

theorem mem_mul_forms {w : ℕ} (hj : d + 2 + d ≤ j) (hU : U ≤ sections K (t ^ (w + 1)))
    (hl : span Qbar (linearEquations t s z) * span Qbar (t ^ w) ≤ U)
    (hf : f ∈ forms C K (e * t ^ (j + (w + 1))))
    (hf' : f / s ^ (j + (w + 1)) ∈ divBy (s ^ (w + 1)) U * chartForms C K t e s) :
    f ∈ U * forms C K (e * t ^ j) := by
  have ht := h.isLinearSystem
  have hs₀ := ht.ne_zero hs
  have hpow := fun n => pow_ne_zero n hs₀
  have := mul_le_mul' le_rfl (h.chartForms_le_sup he hs z (j := j) (by omega)) hf'
  rw [Submodule.mul_sup, mul_left_comm, poleForms, divBy_mul (hpow _) (hpow _), ← pow_add,
    add_comm (w + 1)] at this
  obtain ⟨f₁, h₁, f₂, h₂, h₁₂⟩ := mem_sup.1 this
  rw [eq_div_iff (hpow _), add_mul] at h₁₂
  subst h₁₂
  have h₃ := h.mem_mul_poleForms he hs (j := j + w) (f := f₂) (by omega)
    ((Submodule.add_mem_iff_right _ (sections_mul_forms_le _ _ (mul_le_mul' hU le_rfl h₁))).1 hf)
    (mul_le_mul' le_rfl (mul_le.2 fun g hg _ hω =>
      mul_mem_chartForms ht hs (mem_chart_of_mul_pow_mem ht hs (hU hg)) hω) h₂)
  rw [fibreEquations, poleForms, divBy_mul hs₀ (hpow _), ← pow_succ', h.forms_add he (by omega),
    ← mul_assoc] at h₃
  exact add_mem h₁ (mul_le_mul' hl le_rfl h₃)

end SkodaOn

theorem mem_mul_chartForms (ht : IsLinearSystem K t) (hs : s ∈ t) (hU : U ≤ (chart K t s).toSubmodule)
    (hl : fibreEquations t s z ≤ U) (hf : f ∈ chartForms C K t e s)
    (h : ∀ z' : Point F, z'.InChart t s → (∀ g ∈ U, z' g = 0) →
      (∃ C' : Coordinates F d, C'.IsEtaleAt K t z' ∧ ∀ i, C'.x i * s ∈ t) ∧
      ∃ γ ∈ chartForms C K t e s, ∃ g ∈ z'.stalk K t, z' g = 0 ∧ f = g * γ) :
    f ∈ U * chartForms C K t e s := by
  have hle : (chart K t s).toSubmodule * (U * chartForms C K t e s) ≤ U * chartForms C K t e s := by
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (mul_le.2 fun _ hg _ hω => mul_mem_chartForms ht hs hg hω)
  let I : Ideal (chart K t s) :=
    { carrier := {b | b.1 * f ∈ U * chartForms C K t e s}
      zero_mem' := by simp
      add_mem' := fun ha hb => by simpa [add_mul] using Submodule.add_mem _ ha hb
      smul_mem' := fun a b hb => by simpa [mul_assoc] using hle (mul_mem_mul a.2 hb) }
  by_contra hI
  obtain ⟨z', hz', hzI⟩ := exists_point_of_ne_top ht hs (I.ne_top_iff_one.2 (by simpa [I] using hI))
  have hzU : ∀ g ∈ U, z' g = 0 := fun g hg => hzI ⟨g, hU hg⟩ (mul_mem_mul hg hf)
  obtain ⟨⟨C', hC', hx⟩, γ, hγ, g, hg, hg₀, hfg⟩ := h z' hz' hzU
  obtain ⟨a, ha, rfl⟩ := hC'.exists_eq_sum ht hg hg₀
  obtain ⟨b, hb, hzb, hba⟩ := hz'.exists_denominator ht (Set.finite_range a) (Set.range_subset_iff.2 ha)
  refine hzb (hzI ⟨b, hb⟩ (show b * f ∈ U * _ from ?_))
  rw [hfg, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  have hi := hl (sub_mem_fibreEquations ht hs (hx i))
  rw [mul_div_cancel_right₀ _ (ht.ne_zero hs)] at hi
  have hv := hzU _ hi
  rw [value_sub_algebraMap (Point.mem_ring_of_mem_stalk (hC'.x_mem i)), sub_eq_zero] at hv
  simpa only [hv, mul_assoc] using hle (mul_mem_mul (hba _ ⟨i, rfl⟩) (mul_mem_mul hi hγ))

end MainClauses.AnabelianReciprocity.Forms.Transfer.Division
