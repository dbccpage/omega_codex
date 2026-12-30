import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.CyclicUnitKernel
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.TameInertia

open Complex
open scoped NumberField

namespace MumfordTateTateForms

theorem toZModPow_char_tame_inertia_pow_factorial_eq_one {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F] {p : ℕ} [Fact p.Prime]
    (c : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ) (hc : Cont c)
    (F₁ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₁] [NumberField F₁] (hFF₁ : F ≤ F₁)
    (h1p : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → PadicInt.toZModPow 1 (c γ : ℤ_[p]) = 1)
    (q : ℕ) [Fact q.Prime] (hqp : q ≠ p) (ι : Qb →+* PadicAlgCl q)
    (γ : ℂ ≃ₐ[F] ℂ) (hγ : ∀ z ∈ F₁, γ z = z) (hin : Inert ι γ.toRingEquiv) (ν : ℕ) :
    PadicInt.toZModPow ν ((c γ : ℤ_[p]) ^ (q ^ Module.finrank ℚ F₁).factorial) = 1 := by
  classical
  let e₁ : (ℂ ≃ₐ[F] ℂ) →* (ZMod (p ^ ν))ˣ :=
    (Units.map (PadicInt.toZModPow ν : ℤ_[p] →+* ZMod (p ^ ν)).toMonoidHom).comp c
  have he₁ : ∀ γ, ((e₁ γ : (ZMod (p ^ ν))ˣ) : ZMod (p ^ ν)) = PadicInt.toZModPow ν (c γ : ℤ_[p]) :=
    fun γ => rfl
  obtain ⟨Fν, hFν, hcν⟩ := hc ν
  have he₁open : ∃ F₂ : IntermediateField ℚ ℂ, FiniteDimensional ℚ F₂ ∧
      ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₂, γ z = z) → e₁ γ = 1 :=
    ⟨Fν, hFν, fun γ hγ => Units.ext (by rw [he₁]; exact hcν γ hγ)⟩
  obtain ⟨L₁, hL₁, hL₁fin, mem₁, closed₁, st₁⟩ := fixedField_kernel_fixes_and_stable hFF₁ e₁ he₁open
  haveI := hL₁fin
  haveI : Fact (F₁ ≤ L₁) := ⟨hL₁⟩
  haveI : NumberField L₁ := ⟨⟩
  haveI : IsGalois F₁ L₁ := isGalois_of_forall_exists_restrict hFF₁ (exists_algEquiv_restrict_of_stable st₁)
  obtain ⟨φ₁, hφ₁inj, hφ₁⟩ := exists_injective_hom_galois_eq_on_restrict hFF₁ e₁ mem₁ closed₁
  have ab₁ : ∀ σ τ : L₁ ≃ₐ[F₁] L₁, σ * τ = τ * σ := fun σ τ =>
    hφ₁inj (by rw [map_mul, map_mul, mul_comm])
  have hle : L₁ ≤ Qb := fun x hx => (mem_algebraicClosure_iff').2
    ((IsIntegral.of_finite ℚ (⟨x, hx⟩ : L₁)).map L₁.val)
  obtain ⟨τ₁, hτ₁⟩ := exists_algEquiv_restrict_of_stable st₁ γ hγ
  let incl : L₁ →+* Qb := (IntermediateField.inclusion hle).toRingHom
  let jO : 𝓞 L₁ →+* PadicAlgCl q := (ι.comp incl).comp (algebraMap (𝓞 L₁) L₁)
  have hjint : ∀ x : 𝓞 L₁, ‖jO x‖ ≤ 1 := fun x => padicAlgCl_norm_le_one_of_isIntegral
    ((NumberField.RingOfIntegers.isIntegral_coe x).map (ι.comp incl).toIntAlgHom)
  have hjq : ‖jO (q : 𝓞 L₁)‖ = (q : ℝ)⁻¹ := by
    rw [map_natCast, padicAlgCl_norm_natCast₂, Padic.norm_p]
  have hq1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  let P₁ : Ideal (𝓞 L₁) :=
    { carrier := {x | ‖jO x‖ < 1}
      add_mem' := fun {a b} ha hb => by
        show ‖jO (a + b)‖ < 1
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show ‖jO 0‖ < 1
        rw [map_zero, norm_zero]
        exact one_pos
      smul_mem' := fun c x hx => by
        show ‖jO (c • x)‖ < 1
        rw [smul_eq_mul, map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hjint c)).trans_lt hx }
  have hP₁mem : ∀ x, x ∈ P₁ ↔ ‖jO x‖ < 1 := fun x => Iff.rfl
  have hqP : (q : 𝓞 L₁) ∈ P₁ := by rw [hP₁mem, hjq]; exact hq1
  have hprime : P₁.IsPrime := by
    refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
    · have h1 : (1 : 𝓞 L₁) ∈ P₁ := htop ▸ Submodule.mem_top
      rw [hP₁mem, map_one, norm_one] at h1
      exact lt_irrefl _ h1
    · rw [hP₁mem, map_mul, norm_mul] at hxy
      by_contra hcon
      push_neg at hcon
      rw [hP₁mem, hP₁mem, not_lt, not_lt] at hcon
      nlinarith [hcon.1, hcon.2]
  have hne : P₁ ≠ ⊥ := by
    intro hb
    have h1 : (q : 𝓞 L₁) ∈ (⊥ : Ideal (𝓞 L₁)) := hb ▸ hqP
    rw [Ideal.mem_bot] at h1
    have h2 := hjq
    rw [h1, map_zero, norm_zero] at h2
    have : (0 : ℝ) < (q : ℝ)⁻¹ := by
      have : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
      positivity
    exact this.ne h2
  haveI hmax : P₁.IsMaximal := hprime.isMaximal hne
  have hinert : ∀ x y : 𝓞 L₁, (y : L₁) = τ₁ x → y - x ∈ P₁ := by
    intro x y hxy
    rw [hP₁mem, map_sub]
    refine hin (incl (x : L₁)) (incl (y : L₁)) ?_ (hjint x)
    show ((y : L₁) : ℂ) = γ ((x : L₁) : ℂ)
    rw [hxy]
    exact hτ₁ x
  have hord : orderOf τ₁ ∣ p ^ ν := by
    apply orderOf_dvd_of_pow_eq_one
    apply hφ₁inj
    rw [map_pow, hφ₁ γ hγ τ₁ hτ₁, map_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, he₁, ← map_pow, Units.val_one]
    exact toZModPow_pow_prime_pow_eq_one (norm_sub_one_lt_one_of_toZModPow_one _ (h1p γ hγ)) ν
  obtain ⟨i, _, hieq⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hord
  have ho : ((orderOf τ₁ : ℕ) : 𝓞 L₁) ∉ P₁ := by
    rw [hieq, hP₁mem, map_natCast, padicAlgCl_norm_natCast₂, Nat.cast_pow, norm_pow]
    have : ‖(p : ℚ_[q])‖ = 1 := Padic.norm_natCast_eq_one_iff.2
      ((Nat.coprime_primes (Fact.out) (Fact.out)).2 hqp)
    rw [this, one_pow]
    exact lt_irrefl 1
  have hpow := inertia_pow_eq_one ab₁ P₁ τ₁ hinert ho
  set N := Ideal.absNorm (P₁.under (𝓞 F₁)) with hN
  have hqU : (q : 𝓞 F₁) ∈ P₁.under (𝓞 F₁) := by
    rw [Ideal.mem_under, map_natCast]
    exact hqP
  have hNdvd : N ∣ q ^ Module.finrank ℚ F₁ := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hqU)
    rw [Ideal.absNorm_span_singleton] at h1
    have h2 : Algebra.norm ℤ (q : 𝓞 F₁) = (q : ℤ) ^ Module.finrank ℚ F₁ := by
      have := Algebra.norm_algebraMap (S := 𝓞 F₁) (q : ℤ)
      rw [NumberField.RingOfIntegers.rank, map_natCast] at this
      exact this
    rw [h2, Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact h1
  have hN0 : N ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at hNdvd
    exact pow_ne_zero _ (Fact.out : q.Prime).ne_zero hNdvd
  have hN1 : N ≠ 1 := by
    intro h1
    rw [hN, Ideal.absNorm_eq_one_iff] at h1
    have h2 : (1 : 𝓞 F₁) ∈ P₁.under (𝓞 F₁) := h1 ▸ Submodule.mem_top
    rw [Ideal.mem_under, map_one] at h2
    exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 h2)

  have hNle : N ≤ q ^ Module.finrank ℚ F₁ :=
    Nat.le_of_dvd (pow_pos (Fact.out : q.Prime).pos _) hNdvd
  have hdvd : N - 1 ∣ (q ^ Module.finrank ℚ F₁).factorial :=
    Nat.dvd_factorial (by omega) (by omega)
  have hτM : τ₁ ^ (q ^ Module.finrank ℚ F₁).factorial = 1 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, pow_mul, hpow, one_pow]
  have hfin : e₁ γ ^ (q ^ Module.finrank ℚ F₁).factorial = 1 := by
    rw [← hφ₁ γ hγ τ₁ hτ₁, ← map_pow, hτM, map_one]
  have := congrArg (fun u : (ZMod (p ^ ν))ˣ => (u : ZMod (p ^ ν))) hfin
  simp only [Units.val_pow_eq_pow_val, Units.val_one, he₁] at this
  rw [map_pow]
  exact this

end MumfordTateTateForms
