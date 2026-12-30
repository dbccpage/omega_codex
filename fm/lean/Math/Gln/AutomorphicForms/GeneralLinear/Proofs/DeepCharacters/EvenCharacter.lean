import Gln.AutomorphicForms.GeneralLinear.Proofs.DeepCharacters.CharacterSumVanishing

open Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepCharacterExistence

theorem zeta_pow (M : ℕ) (hM : 0 < M) : exp (2 * Real.pi * I / M) ^ M = 1 := by
  rw [← exp_nat_mul]
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
  exact exp_two_pi_mul_I

theorem exists_even_dirichletCharacter_eq_exp {q M N : ℕ} [NeZero N] (hN : N = q * M) (hq : 2 < q) (hM : 0 < M)
    (hQ : (q : ZMod N) * (q : ZMod N) = 0) :
    ∃ χ₀ : DirichletCharacter ℂ N, χ₀ (-1) = 1 ∧
      χ₀ ((E (q : ZMod N) hQ 1 : (ZMod N)ˣ) : ZMod N) = exp (2 * Real.pi * I / M) := by
  set g := E (q : ZMod N) hQ 1 with hgdef
  set ζ : ℂˣ := Units.mk0 (exp (2 * Real.pi * I / M)) (exp_ne_zero _) with hζ
  have hζM : ζ ^ M = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    exact zeta_pow M hM
  have hgM : M ∣ orderOf g := by
    have h1 : g ^ (orderOf g : ℤ) = 1 := by rw [zpow_natCast]; exact pow_orderOf_eq_one g
    rw [hgdef, ← E_zpow, E_eq_one_iff hN (by omega) hQ] at h1
    exact_mod_cast h1
  have hdiv : orderOf ζ ∣ orderOf (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) := by
    rw [← Subgroup.orderOf_coe]
    exact (orderOf_dvd_of_pow_eq_one hζM).trans hgM
  have hgen : ∀ x : Subgroup.zpowers g,
      x ∈ Subgroup.zpowers (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) := by
    rintro ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simp)⟩
  obtain ⟨χ₁, hχ₁⟩ := MonoidHom.domRestrict_surjective (G := (ZMod N)ˣ) (M := ℂ)
    (Subgroup.zpowers g) (monoidHomOfForallMemZpowers hgen hdiv)
  have hχ₁g : χ₁ g = ζ := by
    have h := DFunLike.congr_fun hχ₁ ⟨g, Subgroup.mem_zpowers g⟩
    rw [monoidHomOfForallMemZpowers_apply_gen] at h
    exact h
  have hn1 : (-1 : (ZMod N)ˣ) ∉ Subgroup.zpowers g := by
    intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [hgdef, ← E_zpow] at hk
    exact E_ne_neg_one hN hq hQ k hk
  obtain ⟨ψ, hψZ, hψ1⟩ : ∃ ψ : (ZMod N)ˣ →* ℂˣ, (∀ y ∈ Subgroup.zpowers g, ψ y = 1) ∧ ψ (-1) ≠ 1 := by
    by_contra hc
    push Not at hc
    exact hn1 ((CommGroup.forall_monoidHom_apply_eq_one_iff (M := ℂ) (Subgroup.zpowers g) (-1)).mp hc)
  have hsq : ∀ f : (ZMod N)ˣ →* ℂˣ, (f (-1) : ℂ) = 1 ∨ (f (-1) : ℂ) = -1 := by
    intro f
    apply mul_self_eq_one_iff.mp
    rw [← Units.val_mul, ← map_mul, neg_one_mul, neg_neg, map_one, Units.val_one]
  have hm1 : (-1 : ZMod N) = ((-1 : (ZMod N)ˣ) : ZMod N) := by simp
  by_cases h1 : (χ₁ (-1) : ℂ) = 1
  · refine ⟨MulChar.ofUnitHom χ₁, ?_, ?_⟩
    · rw [hm1, MulChar.ofUnitHom_coe]
      exact h1
    · rw [MulChar.ofUnitHom_coe, hχ₁g, hζ, Units.val_mk0]
  · have h1' : (χ₁ (-1) : ℂ) = -1 := (hsq χ₁).resolve_left h1
    have h2' : (ψ (-1) : ℂ) = -1 := (hsq ψ).resolve_left (by rwa [Units.val_eq_one])
    refine ⟨MulChar.ofUnitHom (χ₁ * ψ), ?_, ?_⟩
    · rw [hm1, MulChar.ofUnitHom_coe, MonoidHom.mul_apply, Units.val_mul, h1', h2']
      norm_num
    · rw [MulChar.ofUnitHom_coe, MonoidHom.mul_apply, hψZ g (Subgroup.mem_zpowers g), mul_one,
        hχ₁g, hζ, Units.val_mk0]

end GeneralLinearForms.Proofs₂.DeepCharacterExistence
