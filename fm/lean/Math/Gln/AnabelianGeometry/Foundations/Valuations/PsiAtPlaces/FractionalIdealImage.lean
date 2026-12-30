import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open WithZero

section
variable {K : Type} [Field K] (w : Valuation K ℤᵐ⁰)

theorem image_mul_uniformizerPowBall {g : K} {og : ℤ} (hg : w g = exp (-og)) (N : ℤ) :
    (fun x => g * x) '' UniformizerPowBall w N = UniformizerPowBall w (N + og) := by
  have hg0 : g ≠ 0 := fun h => by rw [h, map_zero] at hg; exact exp_ne_zero hg.symm
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : g ∈ UniformizerPowBall w og := by show w g ≤ _; rw [hg]
    have := mul_mem_uniformizerPowBall_add w h1 hx
    rwa [add_comm] at this
  · intro hu
    refine ⟨u / g, ?_, by field_simp⟩
    have h1 : g⁻¹ ∈ UniformizerPowBall w (-og) := by show w _ ≤ _; rw [map_inv₀, hg, ← exp_neg]
    have := mul_mem_uniformizerPowBall_add w hu h1
    rwa [add_neg_cancel_right, ← div_eq_mul_inv] at this

theorem image_psi_iterate_uniformizerPowBall {ψ : K → K} {q : ℕ} {o : ℤ}
    (hψ : ∀ N, ψ '' UniformizerPowBall w N = UniformizerPowBall w (CeilSubDiv q o N)) (n : ℕ) (N : ℤ) :
    ψ^[n] '' UniformizerPowBall w N = UniformizerPowBall w ((CeilSubDiv q o)^[n] N) := by
  induction n generalizing N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, Set.image_comp, hψ, ih, ← Function.iterate_succ_apply]

end

theorem theta_image_valuation_ball {K : Type} [Field K] (w : Valuation K ℤᵐ⁰) {t : K} (ht : w t = exp (-1))
    {ψ : K → K} {q : ℕ} (hq : 0 < q) {o : ℤ}
    (hψ : ∀ N, ψ '' UniformizerPowBall w N = UniformizerPowBall w (CeilSubDiv q o N)) (n : ℕ)
    {g : K} {og : ℤ} (hg : w g = exp (-og)) :
    ∃ O : ℤ, (∀ N, (fun x => ψ^[n] (g * x)) '' UniformizerPowBall w N = UniformizerPowBall w (CeilSubDiv (q ^ n) O N)) ∧
      (((q : ℤ) ^ n - 1 ∣ O) → (q : ℤ) ^ n - 1 ∣ ((q : ℤ) - 1) * og) := by
  set O1 : ℤ := o * ∑ i ∈ Finset.range n, (q : ℤ) ^ i with hO1
  refine ⟨O1 - og, fun N => ?_, fun h => ?_⟩
  · have e : (fun x => ψ^[n] (g * x)) = ψ^[n] ∘ (fun x => g * x) := rfl
    rw [e, Set.image_comp, image_mul_uniformizerPowBall w hg, image_psi_iterate_uniformizerPowBall w hψ, ceilSubDiv_iterate q hq]
    unfold CeilSubDiv
    congr 3
    rw [hO1]; push_cast; ring
  · have hg := int_sub_one_mul_geom_sum q n
    have h2 : (q : ℤ) ^ n - 1 ∣ ((q : ℤ) - 1) * (O1 - og) := Dvd.dvd.mul_left h _
    have e : ((q : ℤ) - 1) * og = o * ((q : ℤ) ^ n - 1) - ((q : ℤ) - 1) * (O1 - og) := by
      rw [← hg]; ring
    rw [e]
    exact dvd_sub (Dvd.intro_left _ rfl) h2

theorem iterate_psi_pow_mul {K : Type} [Field K] {q : ℕ} {ψ : K → K}
    (hψ : ∀ a x : K, ψ (a ^ q * x) = a * ψ x) (n : ℕ) (a x : K) :
    ψ^[n] (a ^ (q ^ n) * x) = a * ψ^[n] x := by
  induction n generalizing a x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ, pow_mul, hψ, ih, Function.iterate_succ_apply]

end Hzk
end G
end PadicSections
