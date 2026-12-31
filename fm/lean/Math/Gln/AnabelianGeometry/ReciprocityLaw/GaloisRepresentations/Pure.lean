import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.CuspForms
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Monodromy

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open NumberField Filter Topology Matrix Polynomial

namespace Pure
variable {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]

variable (K ℓ) in
theorem eventually_norm_absNorm :
    ∀ᶠ v : Place K in cofinite, ‖(v.asIdeal.absNorm : PadicAlgCl ℓ)‖ = 1 := by
  have hℓ : ℓ.Prime := Fact.out
  filter_upwards [(Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 K)})
    (by simp [hℓ.ne_zero])).eventually_cofinite_notMem] with v hv
  rw [← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff,
    hℓ.coprime_iff_not_dvd]
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  refine fun h => not_isUnit_prime_of_dvd_card h (Ne.isUnit fun h₀ => hv ?_)
  exact Ideal.dvd_span_singleton.2 (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h₀))

theorem eventually_pure {t : AbelianCuspForms.Rep K ℓ N} (h : AbelianCuspForms.WeilOfWeightOne t) :
    ∀ᶠ v : Place K in cofinite, (∀ σ, IsInertia v σ → t σ = 1) ∧
      ∀ σ, IsFrobenius v σ → ∀ α ∈ (t σ).val.charpoly.roots,
        IsIntegral ℤ α ∧ ∀ ι : PadicAlgCl ℓ →+* ℂ, ‖ι α‖ = √(v.asIdeal.absNorm : ℝ) := by
  obtain ⟨M, _, _, ψ, P, hP⟩ := h
  filter_upwards [hP] with v ⟨hv, hw⟩
  refine ⟨fun σ ⟨𝔓, h₁, h₂, h₃⟩ => (hv 𝔓 h₁ h₂ σ).1 h₃, fun σ ⟨𝔓, h₁, h₂, h₃⟩ α hα => ?_⟩
  have he := (hv 𝔓 h₁ h₂ σ).2 h₃
  have hm : (P v).Monic := monic_of_injective (f := ψ.comp (algebraMap (𝓞 M) M))
    (ψ.injective.comp RingOfIntegers.coe_injective) (he ▸ charpoly_monic _)
  have hr := he ▸ isRoot_of_mem_roots hα
  refine ⟨?_, fun ι => hw (ι.comp ψ) _ ((mem_roots (hm.map _).ne_zero).2 ?_)⟩
  · let := (ψ.comp (algebraMap (𝓞 M) M)).toAlgebra
    exact isIntegral_trans (A := 𝓞 M) α ⟨P v, hm, (eval_map _ _).symm.trans hr⟩
  · rw [RingHom.comp_assoc, ← Polynomial.map_map]
    exact hr.map

theorem eq_one_of_isInertia (h : TameRelation) (t : AbelianCuspForms.Rep K ℓ N) {v : Place K}
    (hv : ‖(v.asIdeal.absNorm : PadicAlgCl ℓ)‖ = 1)
    (hI : ∀ σ, IsInertia v σ → IsNilpotent ((t σ).val - 1)) (ι : PadicAlgCl ℓ →+* ℂ)
    (hF : ∀ σ, IsFrobenius v σ → ∀ α ∈ (t σ).val.charpoly.roots,
      ‖ι α‖ = √(v.asIdeal.absNorm : ℝ)) {τ : GaloisGroup K} (hτ : IsInertia v τ) :
    (t τ).val = 1 := by
  obtain ⟨φ, hφ, hw, hlim⟩ := h K v τ hτ
  have hq : 1 < v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have wild := Monodromy.eq_one_of_tendsto_pow (hI _ hw) (m := (v.asIdeal.absNorm ^ ·))
    (by simp [hv]) (by
      simpa only [Function.comp_def, map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one]
        using ((Units.continuous_val.comp (map_continuous t)).tendsto 1).comp hlim)
  simp only [Units.val_eq_one, map_mul, map_inv, map_pow, mul_inv_eq_iff_eq_mul, one_mul] at wild
  exact Monodromy.eq_one_of_pure (hI τ hτ) hq (congrArg Units.val wild) ι (by positivity) (hF φ hφ)

end Pure

theorem abelianPure (h : AbelianIffWeil) (h' : TameRelation) : Step.AbelianPure := by
  intro K _ _ ℓ N _ ρ hρ
  obtain ⟨t, -, he, ht⟩ := (h K ℓ N (extend ρ)).1.1 hρ
  obtain ⟨ι⟩ := nonempty_ringEquiv_complex ℓ
  filter_upwards [Pure.eventually_pure ht, Pure.eventually_norm_absNorm K ℓ] with v ⟨hI, hF⟩ hv
  simp only [he] at hF
  refine ⟨fun τ hτ => ?_, hF⟩
  have h₁ := Pure.eq_one_of_isInertia h' (extend ρ) hv
    (fun σ hσ => Monodromy.isNilpotent_sub_one (by rw [← he, hI σ hσ, Units.val_one])) ι
    (fun σ hσ α hα => (hF σ hσ α hα).2 _) hτ
  exact Units.ext (Matrix.map_injective (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective
    (h₁.trans (by simp)))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
