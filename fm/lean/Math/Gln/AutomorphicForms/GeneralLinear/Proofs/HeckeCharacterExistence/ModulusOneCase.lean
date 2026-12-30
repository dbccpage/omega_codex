import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.RationalLogarithmCase

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem Complex
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter

variable {K : Type} [Field K] [NumberField K]

lemma mprod (ι0 : K →+* ℂ) (M : ℤ) (x : K) :
    ∏ ι : K →+* ℂ, (ι x / conj (ι x)) ^ (if ι = ι0 then M else 0) = (ι0 x / conj (ι0 x)) ^ M := by
  rw [Finset.prod_eq_single ι0]
  · simp
  · intro ι _ h
    simp [h]
  · simp

lemma tors_pow (ζ : (𝓞 K)ˣ) (hζ : ζ ∈ torsion K) : ((ζ : 𝓞 K) : K) ^ torsionOrder K = 1 := by
  have h1 : (⟨ζ, hζ⟩ : torsion K) ^ torsionOrder K = 1 := pow_card_eq_one'
  have h2 : ζ ^ torsionOrder K = 1 := by simpa using congrArg Subtype.val h1
  have h3 := congrArg (fun v : (𝓞 K)ˣ => ((v : 𝓞 K) : K)) h2
  simpa using h3

lemma flat_char (β : K) (hβ : β ≠ 0) (hnu : ∀ n : ℕ, 0 < n → ∀ u : (𝓞 K)ˣ, β ^ n ≠ ((u : 𝓞 K) : K))
    (N : ℕ) (u : (𝓞 K)ˣ) (hN : 0 < N) (hG0 : G (β ^ N * ((u : 𝓞 K) : K)⁻¹) = 0)
    (hn1 : ∀ ι : K →+* ℂ, ‖ι (β ^ N * ((u : 𝓞 K) : K)⁻¹)‖ = 1) :
    ∃ m t, (∀ u : (𝓞 K)ˣ, GeneralLinearForms.Hk.ac m t ((u : 𝓞 K) : K) = 1) ∧ ¬ IsOfFinOrder (GeneralLinearForms.Hk.ac m t β) := by
  set ι0 : K →+* ℂ := (w₀ : InfinitePlace K).embedding
  set M : ℕ := torsionOrder K
  set m : (K →+* ℂ) → ℤ := fun ι => if ι = ι0 then (M : ℤ) else 0 with hm
  set l : logSpace K →ₗ[ℝ] ℝ := (B : Module.Basis _ ℝ (logSpace K)).constr ℝ
    (fun i => -(2 * (M : ℝ) * arg (ι0 ((fundSystem K i : 𝓞 K) : K))))
  set t : (K →+* ℂ) → ℝ := fun ι => aL l (mk ι) with ht
  set φ : (𝓞 K)ˣ →* ℂ := (acH m t).comp (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K))
  have hφa : ∀ v, φ v = GeneralLinearForms.Hk.ac m t ((v : 𝓞 K) : K) := fun v => rfl
  have hζ : ∀ ζ ∈ torsion K, φ ζ = 1 := by
    intro ζ hz
    rw [hφa, ht, character_eq_prod_mul_exp, hm, mprod, lam, G_unit, (logEmbedding_eq_zero_iff).2 hz, map_zero, zpow_natCast, div_pow,
      ← map_pow (starRingEnd ℂ), ← map_pow ι0, tors_pow ζ hz]
    simp
  have hf : ∀ i, φ (fundSystem K i) = 1 := by
    intro i
    rw [hφa, ht, character_eq_prod_mul_exp, hm, mprod, lam, ← B_apply, Module.Basis.constr_basis,
      ratio _ ((map_ne_zero ι0).2 (unit_ne _)), ← Complex.exp_int_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  have hφ : ∀ v, φ v = 1 := by
    intro v
    obtain ⟨⟨ζ, e⟩, he, -⟩ := exist_unique_eq_mul_prod K v
    simp only at he
    rw [he, map_mul, map_prod, hζ _ ζ.2, one_mul]
    exact Finset.prod_eq_one fun i _ => by rw [map_zpow, hf, one_zpow]
  refine ⟨m, t, fun v => hφ v, fun hfo => ?_⟩
  set βu : Kˣ := Units.mk0 β hβ
  set uK : Kˣ := Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u
  have hfo' : IsOfFinOrder (acH m t (βu ^ N * uK⁻¹)) := by
    rw [map_mul, map_pow, map_inv, show acH m t uK = 1 from hφ u, inv_one, mul_one]
    exact hfo.pow
  have hc : ((βu ^ N * uK⁻¹ : Kˣ) : K) = β ^ N * ((u : 𝓞 K) : K)⁻¹ := by
    simp [βu, uK]
  rw [archimedeanCharacterHom_apply, hc, ht, character_eq_prod_mul_exp, hm, mprod, lam, hG0, map_zero] at hfo'
  have hz : ι0 (β ^ N * ((u : 𝓞 K) : K)⁻¹) / conj (ι0 (β ^ N * ((u : 𝓞 K) : K)⁻¹)) =
      ι0 (β ^ N * ((u : 𝓞 K) : K)⁻¹) ^ 2 := by
    rw [← Complex.inv_eq_conj (hn1 ι0), div_inv_eq_mul, sq]
  rw [hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, zpow_natCast, ← pow_mul, ← map_pow] at hfo'
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfo'
  rw [← map_pow, ← pow_mul, ← map_one ι0] at hpow
  have hj := ι0.injective hpow
  have hM : 0 < M := torsionOrder_pos K
  have hu0 := unit_ne u
  rw [mul_pow, inv_pow, ← pow_mul, mul_inv_eq_one₀ (pow_ne_zero _ hu0)] at hj
  apply hnu (N * (2 * M * k)) (by positivity) (u ^ (2 * M * k))
  rw [hj]
  simp

end GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter
