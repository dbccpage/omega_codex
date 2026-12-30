import Mathlib

set_option autoImplicit false

open scoped MatrixGroups ModularForm Manifold Topology
open UpperHalfPlane hiding I
open Function.Periodic (qParam)
open Derivative (normalizedDerivOfComplex)
open PowerSeries

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Forms

def seriesOver (R : Subring ℂ) : Subring ℂ⟦X⟧ where
  carrier := {p | ∀ n, coeff n p ∈ R}
  zero_mem' := by simp
  one_mem' n := by rw [coeff_one]; split_ifs <;> simp
  neg_mem' := by simp
  add_mem' hp hp' n := by simpa using add_mem (hp n) (hp' n)
  mul_mem' hp hp' n := by
    rw [coeff_mul]
    exact sum_mem fun x _ => mul_mem (hp _) (hp' _)

theorem C_mem_seriesOver {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) : C c ∈ seriesOver R := fun n => by
  rw [coeff_C]; split_ifs <;> simp [hc]

theorem X_mem_seriesOver (R : Subring ℂ) : X ∈ seriesOver R := fun n => by
  rw [coeff_X]; split_ifs <;> simp

theorem expand_mem_seriesOver {R : Subring ℂ} {p : ℂ⟦X⟧} {u : ℕ} (hu : u ≠ 0) :
    expand u hu p ∈ seriesOver R ↔ p ∈ seriesOver R := by
  refine ⟨fun h n => by simpa using h (u * n), fun h n => ?_⟩
  rw [coeff_expand]
  split_ifs
  exacts [h _, zero_mem _]

def HasQSeries (M : ℕ) (p : ℂ⟦X⟧) (f : ℍ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n => coeff n p * qParam M τ ^ n) (f τ)

variable {M : ℕ} {p p' : ℂ⟦X⟧} {f g : ℍ → ℂ}

theorem hasQSeries_const (M : ℕ) (c : ℂ) : HasQSeries M (C c) fun _ => c := fun τ => by
  convert hasSum_ite_eq 0 c with n
  rw [coeff_C]; split_ifs with h <;> simp [h]

theorem hasQSeries_one (M : ℕ) : HasQSeries M 1 1 := hasQSeries_const M 1

theorem hasQSeries_X (M : ℕ) : HasQSeries M X fun τ => qParam M τ := fun τ => by
  convert hasSum_ite_eq 1 (qParam M τ) with n
  rw [coeff_X]; split_ifs with h <;> simp [h]

namespace HasQSeries

theorem add (hf : HasQSeries M p f) (hg : HasQSeries M p' g) : HasQSeries M (p + p') (f + g) :=
  fun τ => by simpa [add_mul] using (hf τ).add (hg τ)

theorem sub (hf : HasQSeries M p f) (hg : HasQSeries M p' g) : HasQSeries M (p - p') (f - g) :=
  fun τ => by simpa [sub_mul] using (hf τ).sub (hg τ)

theorem mul (hf : HasQSeries M p f) (hg : HasQSeries M p' g) : HasQSeries M (p * p') (f * g) := by
  intro τ
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm (hf τ).summable.norm
    (hg τ).summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf τ).summable.norm
    (hg τ).summable.norm, (hf τ).tsum_eq, (hg τ).tsum_eq] at h
  refine h.congr_fun fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain rfl : x.1 + x.2 = n := by simpa using hx
  ring

theorem smul (hf : HasQSeries M p f) (c : ℂ) : HasQSeries M (C c * p) (c • f) :=
  (hasQSeries_const M c).mul hf

theorem pow (hf : HasQSeries M p f) (n : ℕ) : HasQSeries M (p ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using hasQSeries_one M
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem comp (hf : HasQSeries M p f) {u : ℕ} (hu : u ≠ 0) (v : ℕ) (s : ℂ) {φ : ℍ → ℍ}
    (hφ : ∀ τ, (φ τ : ℂ) = u / v * τ + s) :
    HasQSeries (M * v) (expand u hu (rescale (qParam M s) p)) (f ∘ φ) := by
  intro τ
  have hq : qParam M (φ τ) = qParam M s * qParam (M * v : ℕ) τ ^ u := by
    simp only [qParam, hφ, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← (mul_right_injective₀ hu).hasSum_iff]
  · refine (hf (φ τ)).congr_fun fun n => ?_
    simp only [Function.comp_apply, coeff_expand_mul, coeff_rescale, hq]
    ring
  · intro n hn
    rw [coeff_expand_of_not_dvd, zero_mul]
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩

theorem expand (hf : HasQSeries M p f) {u : ℕ} (hu : u ≠ 0) :
    HasQSeries (M * u) (expand u hu p) f := by
  simpa [qParam] using hf.comp hu u 0 (φ := id) (by simp [hu])

theorem tendsto (hf : HasQSeries M p f) (hM : M ≠ 0) :
    Filter.Tendsto f atImInfty (𝓝 (coeff 0 p)) :=
  tendsto_atImInfty_of_hasSum_qExpansion (h := M) (c := fun n => coeff n p) (by positivity) hf

theorem shift (hf : HasQSeries M p f) :
    HasQSeries M (mk fun n => coeff (n + 1) p) fun τ => (f τ - coeff 0 p) / qParam M τ := by
  intro τ
  have h := ((hasSum_nat_add_iff' 1).mpr (hf τ)).div_const (qParam M τ)
  simpa [pow_succ, ← mul_assoc, Function.Periodic.qParam_ne_zero] using h

theorem unique (hf : HasQSeries M p f) (hg : HasQSeries M p' f) (hM : M ≠ 0) : p = p' := by
  ext n
  induction n generalizing p p' f with
  | zero => exact tendsto_nhds_unique (hf.tendsto hM) (hg.tendsto hM)
  | succ n ih =>
    have h := hg.shift
    rw [← tendsto_nhds_unique (hf.tendsto hM) (hg.tendsto hM)] at h
    simpa using ih hf.shift h

private theorem weierstrass (hf : HasQSeries M p f) (τ : ℍ) :
    DifferentiableAt ℂ (f ∘ ofComplex) τ ∧
      HasSum (fun n => deriv (fun z => coeff n p * qParam M z ^ n) τ) (deriv (f ∘ ofComplex) τ) := by
  let τ' : ℍ := ⟨⟨0, τ.im / 2⟩, half_pos τ.im_pos⟩
  let U : Set ℂ := {z | τ.im / 2 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτ : (τ : ℂ) ∈ U := half_lt_self τ.im_pos
  have hd (n : ℕ) : DifferentiableOn ℂ (fun z => coeff n p * qParam M z ^ n) U := by fun_prop
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖coeff n p * qParam M z ^ n‖ ≤ ‖coeff n p * qParam M τ' ^ n‖ := by
    simp only [norm_mul, norm_pow, Function.Periodic.norm_qParam, neg_mul]
    gcongr
    exact le_of_lt hz
  have he : f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' n, coeff n p * qParam M z ^ n := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]
    exact (hf ⟨z, hz⟩).tsum_eq.symm
  rw [he.differentiableAt_iff, he.deriv_eq]
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm (hf τ').summable.norm hd hU hb).differentiableAt
    (hU.mem_nhds hτ), Complex.hasSum_deriv_of_summable_norm (hf τ').summable.norm hd hU hb hτ⟩

theorem mdifferentiable (hf : HasQSeries M p f) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  fun τ => UpperHalfPlane.mdifferentiableAt_iff.mpr (hf.weierstrass τ).1

theorem derivative (hf : HasQSeries M p f) :
    HasQSeries M (mk fun n => n * (M : ℂ)⁻¹ * coeff n p) (normalizedDerivOfComplex f) := by
  intro τ
  refine ((hf.weierstrass τ).2.mul_left (2 * Real.pi * Complex.I)⁻¹).congr_fun fun n => ?_
  simp only [qParam, ← Complex.exp_nat_mul, coeff_mk]
  rw [(((((hasDerivAt_id' (τ : ℂ)).const_mul _).div_const _).const_mul _).cexp.const_mul _).deriv]
  push_cast
  field_simp

end HasQSeries

theorem hasQSeries_qExpansion {k : ℤ} (F : ModularForm 𝒮ℒ k) : HasQSeries 1 (qExpansion 1 F) F :=
  fun τ => by simpa using ModularForm.hasSum_qExpansion F one_pos one_mem_strictPeriods_SL τ

end MainClauses.AnabelianReciprocity.ProP.Seeds.Forms
