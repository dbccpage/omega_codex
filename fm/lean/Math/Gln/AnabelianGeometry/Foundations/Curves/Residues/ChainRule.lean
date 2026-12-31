import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.GeneratorOverPowers

noncomputable section
namespace PadicSections.G.DerivationPairingChainRule
open Polynomial
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem one (s : K →ₗ[ka] K →ₗ[ka] ka) (L : ∀ f g h, s f (g * h) = s (f * h) g + s (f * g) h) (f : K) :
    s f 1 = 0 := by
  have := L f 1 1
  simpa using this

theorem zero (s : K →ₗ[ka] K →ₗ[ka] ka) (L : ∀ f g h, s f (g * h) = s (f * h) g + s (f * g) h) (t : K)
    (hs : Algebra.IsSeparable (IntermediateField.adjoin ka {t}) K) (ht : ∀ f, s f t = 0) (f g : K) :
    s f g = 0 := by
  have h1 : ∀ z ∈ IntermediateField.adjoin ka {t}, ∀ f, s f z = 0 := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact ht
    | algebraMap c => intro f; rw [Algebra.algebraMap_eq_smul_one, map_smul, one s L, smul_zero]
    | add x y _ _ hx hy => intro f; rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => intro f; rw [L, hx, hy, add_zero]
    | inv x _ hx =>
      intro f
      by_cases h0 : x = 0
      · simp [h0]
      have := L (f * x⁻¹) x x⁻¹
      rwa [mul_inv_cancel₀ h0, one s L, hx, zero_add, inv_mul_cancel_right₀ h0, eq_comm] at this
  have h2 : ∀ P : (IntermediateField.adjoin ka {t})[X], ∀ f,
      s f (aeval g P) = s (f * aeval g (derivative P)) g := by
    intro P
    induction P using Polynomial.induction_on with
    | C a => intro f; simpa using h1 a a.2 f
    | add P Q hP hQ => intro f; simp only [map_add, hP, hQ, mul_add, LinearMap.add_apply]
    | monomial n a h =>
      intro f
      rw [pow_succ, ← mul_assoc, derivative_mul, map_mul, L, h, map_add, mul_add, map_add, LinearMap.add_apply]
      simp only [aeval_X, derivative_X, map_mul, map_one, mul_one]
      congr 3; ring
  have h3 := (Algebra.IsSeparable.isSeparable (IntermediateField.adjoin ka {t}) g).aeval_derivative_ne_zero
    (minpoly.aeval _ g)
  have := h2 (minpoly _ g) (f / aeval g (derivative (minpoly (IntermediateField.adjoin ka {t}) g)))
  rwa [minpoly.aeval, map_zero, div_mul_cancel₀ _ h3, eq_comm] at this

theorem chain [Finite ka] (p : ℕ) [Fact p.Prime] [CharP ka p] (hK : B.IsFunField ka K)
    (s : K →ₗ[ka] K →ₗ[ka] ka) (L : ∀ f g h, s f (g * h) = s (f * h) g + s (f * g) h)
    (δ : Derivation ka K K) (t : K) (ht : δ t = 1) (f g : K) : s f g = s (f * δ g) t := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hs := KummerReductionSourceData.isSeparable_adjoin_of_not_pth_power p hK t
    (fun h => by obtain ⟨c, rfl⟩ := hK.2.2 t h; simp at ht)
    (by rintro ⟨w, rfl⟩; simp [Derivation.leibniz_pow] at ht)
  let s' : K →ₗ[ka] K →ₗ[ka] ka := LinearMap.mk₂ ka (fun f g => s f g - s (f * δ g) t)
    (fun a b c => by simp [add_mul]; ring) (fun a b c => by simp; ring)
    (fun a b c => by simp [mul_add]; ring) (fun a b c => by simp; ring)
  have := zero s' (fun f g h => by
    simp only [s', LinearMap.mk₂_apply, L, Derivation.leibniz, smul_eq_mul, mul_add, map_add,
      LinearMap.add_apply, mul_assoc]
    ring) t hs (fun f => by simp [s', ht]) f g
  exact sub_eq_zero.1 this
end PadicSections.G.DerivationPairingChainRule
