import Gln.AnabelianGeometry.Foundations.Algebra.SemilinearDescent.Pivot
import Gln.AnabelianGeometry.Foundations.Algebra.SemilinearDescent.RankOne

namespace PadicSections
namespace G
namespace Hzk

theorem HzkBfvKey_step {A C : Type} [CommRing A] [CommRing C] [Algebra A C] [Module.Flat A C]
    (t : A) (κ R : ℕ) (htk : t ^ κ = 0)
    (hA : ∀ e < κ, ∀ b : A, t ^ e * b = 0 → b ∈ Ideal.span {t})
    (hM : (Ideal.span {algebraMap A C t}).IsMaximal)
    (hfix : ∀ x : C, x ^ R - x ∈ Ideal.span {algebraMap A C t} →
      ∃ a : A, x - algebraMap A C a ∈ Ideal.span {algebraMap A C t})
    (si0 : C →ₐ[A] C) (hsi : ∀ x, si0 x - x ^ R ∈ Ideal.span {algebraMap A C t})
    {n : ℕ} (g : Fin n → Cˣ) (hg : ∀ i j, g i = g j ∨ ∀ z : C,
      ((g i : C) * ((g j)⁻¹ : Cˣ) - z ^ (R - 1)) ∉ Ideal.span {algebraMap A C t})
    (Bt : Submodule C (Fin n → C)) (k : Fin n)
    (key : ∀ i : Fin n, ∀ ξ ∈ InitialCoordSubmodule C n k.val,
      (fun l => (g l : C) * si0 (ξ l)) - (g i : C) • ξ ∈ Bt →
      ∃ η : Fin n → A, (∀ l : Fin n, k.val ≤ l.val → η l = 0) ∧ (∀ l, η l ≠ 0 → g l = g i) ∧
        ξ - (fun l => algebraMap A C (η l)) ∈ Bt)
    (m : ℕ) (v : Fin n → A) (hvP : ∀ l : Fin n, k.val + 1 ≤ l.val → v l = 0)
    (hvk : v k = t ^ m) (hvc : ∀ l, v l ≠ 0 → g l = g k)
    (hvB : (fun l => algebraMap A C (v l)) ∈ Bt)
    (hI : ∀ y ∈ Bt ⊓ InitialCoordSubmodule C n (k.val + 1), y k ∈ Ideal.span {algebraMap A C t ^ m}) :
    ∀ i : Fin n, ∀ ξ ∈ InitialCoordSubmodule C n (k.val + 1),
      (fun l => (g l : C) * si0 (ξ l)) - (g i : C) • ξ ∈ Bt →
      ∃ η : Fin n → A, (∀ l : Fin n, k.val + 1 ≤ l.val → η l = 0) ∧ (∀ l, η l ≠ 0 → g l = g i) ∧
        ξ - (fun l => algebraMap A C (η l)) ∈ Bt := by
  classical
  intro i ξ hξP hξB
  have hPhi : (fun l => (g l : C) * si0 (ξ l)) - (g i : C) • ξ ∈ InitialCoordSubmodule C n (k.val + 1) := by
    intro l hl
    simp [hξP l hl]
  have hk := hI _ (Submodule.mem_inf.mpr ⟨hξB, hPhi⟩)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk
  obtain ⟨a, ha, hac⟩ := mem_ideal_pow_of_semilinear_eq t κ R htk hA hM hfix si0 hsi (g k) (g i) (hg i k)
    (ξ k) m hk
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
  set ξ' : Fin n → C := ξ - (fun l => algebraMap A C (Function.update (0 : Fin n → A) k a l)) -
    c • (fun l => algebraMap A C (v l)) with hξ'
  have hξ'P : ξ' ∈ InitialCoordSubmodule C n k.val := by
    intro l hl
    rcases eq_or_ne l k with rfl | hlk
    · simp only [hξ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, hvk,
        map_pow]
      rw [← hc]; ring
    · have hl' : k.val + 1 ≤ l.val := by
        have : l.val ≠ k.val := fun h => hlk (Fin.ext h); omega
      simp [hξ', Function.update_of_ne hlk, hξP l hl', hvP l hl']
  have hcl : ∀ l, (g l : C) * si0 (c * algebraMap A C (v l)) =
      (g k : C) * si0 c * algebraMap A C (v l) := by
    intro l
    by_cases h0 : v l = 0
    · simp [h0]
    · rw [map_mul, si0.commutes, hvc l h0]; ring
  have hal : ∀ l, ((g l : C) - g i) * algebraMap A C (Function.update (0 : Fin n → A) k a l) = 0 := by
    intro l
    rcases eq_or_ne l k with rfl | hlk
    · by_cases h0 : a = 0
      · simp [h0]
      · rw [Function.update_self, hac h0, sub_self, zero_mul]
    · simp [Function.update_of_ne hlk]
  have hE : (fun l => (g l : C) * si0 (ξ' l)) - (g i : C) • ξ' =
      ((fun l => (g l : C) * si0 (ξ l)) - (g i : C) • ξ) -
        ((g k : C) * si0 c - g i * c) • (fun l => algebraMap A C (v l)) := by
    funext l
    have h1 := hcl l
    have h2 := hal l
    simp only [hξ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, si0.commutes] at h1 ⊢
    linear_combination (-1 : C) * h1 - h2
  have hB' : (fun l => (g l : C) * si0 (ξ' l)) - (g i : C) • ξ' ∈ Bt := by
    rw [hE]; exact Bt.sub_mem hξB (Bt.smul_mem _ hvB)
  obtain ⟨η', hη'P, hη'c, hη'B⟩ := key i ξ' hξ'P hB'
  refine ⟨Function.update η' k a, ?_, ?_, ?_⟩
  · intro l hl
    have hlk : l ≠ k := fun h => by rw [h] at hl; omega
    rw [Function.update_of_ne hlk]
    exact hη'P l (by omega)
  · intro l hl
    rcases eq_or_ne l k with rfl | hlk
    · rw [Function.update_self] at hl
      exact (hac hl)
    · rw [Function.update_of_ne hlk] at hl
      exact hη'c l hl
  · have he : ξ - (fun l => algebraMap A C (Function.update η' k a l)) =
        (ξ' - fun l => algebraMap A C (η' l)) + c • (fun l => algebraMap A C (v l)) := by
      funext l
      rcases eq_or_ne l k with rfl | hlk
      · simp [hξ', hη'P l le_rfl]
      · simp [hξ', Function.update_of_ne hlk]; ring
    rw [he]
    exact Bt.add_mem hη'B (Bt.smul_mem _ hvB)

end Hzk
end G
end PadicSections
