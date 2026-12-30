import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.ModulusOneCase

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem Complex
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter

variable {K : Type} [Field K] [NumberField K]

theorem FundamentalUnitFamily.flat : ∃ m t, (∀ u : (𝓞 K)ˣ, Hk.ac m t ((u : 𝓞 K) : K) = 1) ∧ ∀ β : K, β ≠ 0 → (∀ n : ℕ, 0 < n → ∀ u : (𝓞 K)ˣ, β ^ n ≠ ((u : 𝓞 K) : K)) →
    ∀ (N : ℕ) (u : (𝓞 K)ˣ), 0 < N → Proofs₂.InfiniteOrderArchimedeanCharacter.G (β ^ N * ((u : 𝓞 K) : K)⁻¹) = 0 → (∀ ι : K →+* ℂ, ‖ι (β ^ N * ((u : 𝓞 K) : K)⁻¹)‖ = 1) →
    ¬ IsOfFinOrder (Hk.ac m t β) := by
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
  refine ⟨m, t, fun v => hφ v, fun β hβ hnu N u hN hG0 hn1 hfo => ?_⟩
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

theorem FundamentalUnitFamily.coord (i : Fin (rank K)) : ∃ t, (∀ u : (𝓞 K)ˣ, Hk.ac 0 t ((u : 𝓞 K) : K) = 1) ∧
    ∀ β : K, Irrational ((B : Module.Basis _ ℝ (logSpace K)).repr (Proofs₂.InfiniteOrderArchimedeanCharacter.G β) i) → ¬ IsOfFinOrder (Hk.ac 0 t β) := by
  set l : logSpace K →ₗ[ℝ] ℝ := (2 * Real.pi) • (B : Module.Basis _ ℝ (logSpace K)).coord i
  refine ⟨fun ι => aL l (mk ι), fun u => ?_, fun β hi => ?_⟩
  · rw [ac0, lam]
    obtain ⟨z, hz⟩ := B_int u i
    have : l (Proofs₂.InfiniteOrderArchimedeanCharacter.G ((u : 𝓞 K) : K)) = 2 * Real.pi * z := by
      simp only [l, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
      rw [hz]
    rw [this]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * (z : ℂ) * I = z * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I z
  · rw [ac0, lam]
    simp only [l, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    exact not_fin_irr _ hi

theorem s_fg : St_fg := by
  intro K _ _
  obtain ⟨m, t, hu, h⟩ := FundamentalUnitFamily.flat (K := K)
  choose s su hs using FundamentalUnitFamily.coord (K := K)
  refine ⟨rank K + 1, Fin.cons m fun _ => 0, Fin.cons t s, fun i => Fin.cases hu su i, fun β hn hnu => ?_⟩
  have hβ : β ≠ 0 := by
    rintro rfl
    simp at hn
  by_cases hB : ∃ i, Irrational ((B : Module.Basis _ ℝ (logSpace K)).repr (Proofs₂.InfiniteOrderArchimedeanCharacter.G β) i)
  · obtain ⟨i, hi⟩ := hB
    exact ⟨i.succ, hs i β hi⟩
  have hA : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w β) = 0 := by
    have e := congrArg Real.log (prod_eq_abs_norm β)
    rw [hn, Rat.cast_one, Real.log_one, Real.log_prod fun w _ => pow_ne_zero _ (pos_iff.2 hβ).ne'] at e
    simpa only [Real.log_pow] using e
  obtain ⟨N, u, hN, hG0, hn1⟩ := Proofs₂.InfiniteOrderArchimedeanCharacter.flat β hβ hA fun i => not_not.1 fun c => hB ⟨i, c⟩
  exact ⟨0, h β hβ hnu N u hN hG0 hn1⟩

end GeneralLinearForms.LanglandsGroupStatements
