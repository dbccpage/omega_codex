import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.Periods

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 AbsoluteGrothendieck.SenDataFromTilt.Stmt Polynomial IntermediateField
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem padicIntToComplexPadic_eq_algebraMap_coe (z : ℤ_[p]) :
    AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p z = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) := rfl

theorem galois_fixes_of_mem_adjoin_simple {ζ : PadicAlgCl p} (σ : padicAbsGaloisGroup p) (hσ : σ ζ = ζ) {c : PadicAlgCl p}
    (hc : c ∈ ℚ_[p]⟮ζ⟯) : σ c = c := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx, hσ]
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem lubinTatePeriods_of_periodsPointwise (h : ∀ k : ℕ, periodsPointwise p k) : LubinTatePeriods p := by
  classical
  intro n ζ hn hζ
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Ω, hΩ, hc⟩ := h k ζ hζ
  choose! c0 hcE hcg using hc
  let χ : padicInertiaSubgroup p → ℂ_[p] := fun σ => AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)
  have hu : ∀ σ : padicInertiaSubgroup p,
      AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * χ σ = 1 := fun σ => by
    show _ * AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p _ = 1
    rw [← map_mul, Units.inv_mul, map_one]
  have hχn : ∀ σ : padicInertiaSubgroup p, ‖χ σ‖ = 1 := fun σ => by
    show ‖AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p _‖ = 1
    rw [padicIntToComplexPadic_eq_algebraMap_coe, padicComplex_norm_algebraMap, ← PadicInt.norm_def]
    exact PadicInt.norm_units _
  have hχm : ∀ σ τ : padicInertiaSubgroup p, χ (σ * τ) = χ σ * χ τ := fun σ τ => by
    show AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic p ((inertiaCyclotomicChar p (σ * τ) : ℤ_[p]ˣ) : ℤ_[p]) = _
    rw [map_mul, Units.val_mul]
    exact map_mul (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι _ _
  have hχf : ∀ σ τ : padicInertiaSubgroup p, σ • χ τ = χ τ := fun σ τ =>
    padicAbsGalois_smul_algebraMap (σ : padicAbsGaloisGroup p) _
  have hχc : Continuous χ := by
    have : χ = fun σ => algebraMap ℚ_[p] ℂ_[p] ((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]) := rfl
    rw [this]
    exact (continuous_algebraMap ℚ_[p] ℂ_[p]).comp
      (continuous_subtype_val.comp inertiaCyclotomicChar_cont)
  have key : ∀ σ : padicInertiaSubgroup p, (σ : padicAbsGaloisGroup p) ζ = ζ →
      algebraMap (PadicAlgCl p) ℂ_[p] (c0 σ) * Ω 1 = χ σ * σ • Ω 1 := fun σ hσ => by
    have e := hcg σ hσ 1
    rw [if_pos (AlgEquiv.one_apply ζ), AlgEquiv.one_apply] at e
    rw [e]
    linear_combination (-(algebraMap (PadicAlgCl p) ℂ_[p] (c0 σ) * Ω 1)) * hu σ
  have hnorm : ∀ a : PadicAlgCl p, ‖algebraMap (PadicAlgCl p) ℂ_[p] a‖ = ‖a‖ := fun a => by
    rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]
  have hiso : Isometry (algebraMap (PadicAlgCl p) ℂ_[p]) :=
    AddMonoidHomClass.isometry_of_norm _ hnorm
  refine ⟨fun σ => if (σ : padicAbsGaloisGroup p) ζ = ζ then c0 σ else 1, ?_, ?_, ?_, ?_⟩
  · rw [hiso.isEmbedding.isInducing.continuousOn_iff]
    have hcont : Continuous fun σ : padicInertiaSubgroup p => χ σ * σ • Ω 1 / Ω 1 :=
      (hχc.mul ((continuous_padicAbsGalois_orbit (Ω 1)).comp continuous_subtype_val)).div_const _
    refine hcont.continuousOn.congr fun σ hσ => ?_
    have hσ' : (σ : padicAbsGaloisGroup p) ζ = ζ := hσ
    show algebraMap (PadicAlgCl p) ℂ_[p] (if (σ : padicAbsGaloisGroup p) ζ = ζ then c0 σ else 1) = _
    rw [if_pos hσ', eq_div_iff (hΩ 1), key σ hσ']
  · intro σ
    by_cases hσ : (σ : padicAbsGaloisGroup p) ζ = ζ
    · simp only [if_pos hσ]
      refine ⟨hcE σ hσ, ?_⟩
      have e := congrArg norm (key σ hσ)
      have e2 : ‖σ • Ω 1‖ = ‖Ω 1‖ := norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) _
      rw [norm_mul, norm_mul, hnorm, hχn, e2] at e
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (hΩ 1)) e
    · simp only [if_neg hσ]
      exact ⟨one_mem _, norm_one⟩
  · intro σ τ hσ hτ
    have hστ : ((σ * τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ζ = ζ := by
      rw [Subgroup.coe_mul, AlgEquiv.mul_apply, hτ, hσ]
    simp only [if_pos hσ, if_pos hτ, if_pos hστ]
    apply (algebraMap (PadicAlgCl p) ℂ_[p]).injective
    apply mul_right_cancel₀ (hΩ 1)
    have hm : ∀ x y : ℂ_[p], σ • (x * y) = σ • x * σ • y := fun x y =>
      map_mul (galoisRingEquivCp p σ) x y
    have e : σ • (algebraMap (PadicAlgCl p) ℂ_[p] (c0 τ) * Ω 1) = σ • (χ τ * τ • Ω 1) := by
      rw [key τ hτ]
    rw [hm, hm] at e
    rw [inertia_smul_algebraMap_padicAlgCl, galois_fixes_of_mem_adjoin_simple _ hσ (hcE τ hτ), hχf] at e
    have hms : (σ * τ) • Ω 1 = σ • τ • Ω 1 := mul_smul (σ : padicAbsGaloisGroup p) (τ : padicAbsGaloisGroup p) (Ω 1)
    rw [key _ hστ, hχm, map_mul, hms]
    linear_combination (-χ σ) * e - algebraMap (PadicAlgCl p) ℂ_[p] (c0 τ) * key σ hσ
  · intro g
    refine ⟨Ω g, hΩ g, fun σ hσ => ?_⟩
    simp only [if_pos hσ]
    exact hcg σ hσ g

theorem exists_isPrimitiveRoot_prime_pow_padicAlgCl (n : ℕ) : ∃ ζ : PadicAlgCl p, IsPrimitiveRoot ζ (p ^ n) :=
  HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ n)

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
