import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalKernel.OrthonormalBasis
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalKernelBound

section alg
variable {d : ℕ}
theorem weighted_sum_unitary_invariant (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d → ℕ)
    (hb : ∀ a b, U a b ≠ 0 → j a = j b) (w : ℕ → ℂ) (u v : Fin d → ℂ) :
    ∑ a, w (j a) * (conj (∑ b, U a b * u b) * ∑ c, U a c * v c) = ∑ a, w (j a) * (conj (u a) * v a) := by
  have hU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have step1 : ∀ a, w (j a) * (conj (∑ b, U a b * u b) * ∑ c, U a c * v c) =
      ∑ b, ∑ c, (w (j b) * conj (u b) * v c) * (conj (U a b) * U a c) := by
    intro a; rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [map_mul]
    by_cases h : U a b = 0
    · simp [h]
    · rw [hb a b h]; ring
  have step2 : ∀ b c, ∑ a, conj (U a b) * U a c = if b = c then 1 else 0 := by
    intro b c
    have := congrFun (congrFun hU' b) c
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]; rfl
  rw [Finset.sum_congr rfl (fun a _ => step1 a), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, step2]
  simp [mul_assoc]
end alg

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]

theorem intg {f : G → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable {d : ℕ} (e : Fin d → G → ℂ) (hc : ∀ a, Continuous (e a))
  (hon : ∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0)
include hc hon

theorem coef (s : Finset (Fin d)) (c : Fin d → ℂ) (b : Fin d) :
    ∫ x, (∑ i ∈ s, c i * e i x) * conj (e b x) ∂μ = if b ∈ s then c b else 0 := by
  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => intg μ (by fun_prop))]
  simp_rw [mul_assoc]
  simp_rw [integral_const_mul, hon]
  simp

theorem expand (f : G → ℂ) (hf : f ∈ Submodule.span ℂ (Set.range e)) :
    ∀ x, f x = ∑ b, (∫ y, f y * conj (e b y) ∂μ) * e b x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  intro x
  have h : ∀ y, (∑ i, c i • e i) y = ∑ i ∈ Finset.univ, c i * e i y := by
    intro y; simp [Finset.sum_apply]
  simp_rw [h, coef μ e hc hon]
  simp

theorem orth (S : Set (Fin d)) (f : G → ℂ) (hf : f ∈ Submodule.span ℂ (e '' S)) (b : Fin d) (hb : b ∉ S) :
    ∫ y, f y * conj (e b y) ∂μ = 0 := by
  classical
  obtain ⟨t, ht, c, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hf
  have h : ∀ y, (∑ i, c i • e i) y = ∑ i ∈ t, (fun a => if h : a ∈ t then c ⟨a, h⟩ else 0) i * e i y := by
    intro y; rw [Finset.sum_apply, ← Finset.sum_coe_sort t]; simp
  simp_rw [h, coef μ e hc hon]
  rw [if_neg (fun h => hb (ht (Finset.mem_coe.mpr h)))]

theorem transl (E : ℕ → Submodule ℂ (G → ℂ)) (hE : Monotone E) (j : Fin d → ℕ) (L : ℕ)
    (hj : ∀ a, j a ≤ L ∧ e a ∈ E (j a)) (hsp : ∀ k ≤ L, E k = Submodule.span ℂ (e '' {a | j a ≤ k}))
    (φ ψ : G → G) (hφc : Continuous φ) (hψc : Continuous ψ) (hφψ : ∀ x, φ (ψ x) = x)
    (hφi : ∀ F : G → ℂ, ∫ x, F (φ x) ∂μ = ∫ x, F x ∂μ) (hψi : ∀ F : G → ℂ, ∫ x, F (ψ x) ∂μ = ∫ x, F x ∂μ)
    (hφE : ∀ k, ∀ f ∈ E k, f ∘ φ ∈ E k) (hψE : ∀ k, ∀ f ∈ E k, f ∘ ψ ∈ E k) :
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, (∀ a b, U a b ≠ 0 → j a = j b) ∧
      ∀ a x, e a (φ x) = ∑ b, U a b * e b x := by
  let U : Matrix (Fin d) (Fin d) ℂ := fun a b => ∫ x, e a (φ x) * conj (e b x) ∂μ
  have hrange : E L = Submodule.span ℂ (Set.range e) := by
    rw [hsp L le_rfl]; congr 1; ext x; simp [(hj _).1]
  have hexp : ∀ a x, e a (φ x) = ∑ b, U a b * e b x := by
    intro a x
    have hm : e a ∘ φ ∈ Submodule.span ℂ (Set.range e) := hrange ▸ hE (hj a).1 (hφE _ _ (hj a).2)
    exact expand μ e hc hon (e a ∘ φ) hm x
  refine ⟨U, ?_, ?_, hexp⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∫ x, e a (φ x) * conj (e b (φ x)) ∂μ = if a = b then 1 else 0 := by
      rw [hφi (fun y => e a y * conj (e b y)), hon]
    have h2 : ∫ x, e a (φ x) * conj (e b (φ x)) ∂μ = ∑ c, U a c * conj (U b c) := by
      simp_rw [hexp a]
      simp_rw [Finset.sum_mul]
      rw [integral_finset_sum _ (fun i _ => intg μ (by have := hc b; have := hc i; fun_prop))]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      simp_rw [mul_assoc]; rw [integral_const_mul]; congr 1
      rw [← integral_conj]; congr 1; ext x; simp [mul_comm]
    rw [← h1, h2]; simp [Matrix.star_apply]
  · intro a b hab
    by_contra hne
    apply hab
    rcases lt_or_gt_of_ne hne with h | h
    · have hm : e a ∘ φ ∈ Submodule.span ℂ (e '' {c | j c ≤ j a}) := hsp (j a) (hj a).1 ▸ hφE _ _ (hj a).2
      exact orth μ e hc hon _ (e a ∘ φ) hm b (by simpa using h)
    · have hm : e b ∘ ψ ∈ Submodule.span ℂ (e '' {c | j c ≤ j b}) := hsp (j b) (hj b).1 ▸ hψE _ _ (hj b).2
      have h0 := orth μ e hc hon _ (e b ∘ ψ) hm a (by simpa using h)
      change ∫ x, e a (φ x) * conj (e b x) ∂μ = 0
      rw [← hψi (fun x => e a (φ x) * conj (e b x))]
      simp_rw [hφψ]
      have h0' := congrArg conj h0
      rw [map_zero, ← integral_conj] at h0'
      rw [← h0']; congr 1; ext x; simp [mul_comm]

end ArtinGaloisProofs.LocalKernelBound
