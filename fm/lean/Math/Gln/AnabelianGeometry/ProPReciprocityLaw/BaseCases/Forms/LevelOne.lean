import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Basic

set_option autoImplicit false

open scoped MatrixGroups ModularForm Manifold Topology
open UpperHalfPlane hiding I
open Function.Periodic (qParam)
open ModularForm (E₄ E₆ discriminant)
open PowerSeries

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Forms

variable {R : Subring ℂ} {k : ℤ} {f : ℍ → ℂ}

theorem modularForm_slash (F : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) : ⇑F ∣[k] γ = F :=
  F.slash_action_eq' _ ⟨γ, rfl⟩

theorem discriminant_slash (γ : SL(2, ℤ)) : discriminant ∣[(12 : ℤ)] γ = discriminant :=
  CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩

def toModularForm (hf : HasFourierSeriesOver R f) (h : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ h γ
  holo' := hf.mdifferentiable
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ =>
    (h γ).symm ▸ hf.isBoundedAtImInfty

theorem isFormOver_eisenstein {k : ℕ} (hk : 3 ≤ k) (he : Even k) (h : (2 * k / bernoulli k : ℂ) ∈ R) :
    IsFormOver R k (ModularForm.E hk) := by
  refine ((hasQSeries_qExpansion _).hasFourierSeriesOver fun n => ?_).isFormOver (modularForm_slash _)
  rw [EisensteinSeries.E_qExpansion_coeff hk he]
  split_ifs
  exacts [one_mem _, mul_mem (neg_mem h) (natCast_mem _ _)]

theorem isFormOver_E₄ (R : Subring ℂ) : IsFormOver R 4 E₄ :=
  isFormOver_eisenstein (k := 4) _ ⟨2, rfl⟩ <| by
    norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

theorem isFormOver_E₆ (R : Subring ℂ) : IsFormOver R 6 E₆ :=
  isFormOver_eisenstein (k := 6) _ ⟨3, rfl⟩ <| by
    norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]

theorem inv_twelve_mem (hR : IsCoefficientRing R) : (12 : ℂ)⁻¹ ∈ R := by
  convert mul_mem (ofNat_mem R 3) (pow_mem hR.six 2) using 1
  norm_num

theorem discriminant_eq : discriminant = (12 : ℂ)⁻¹ ^ 3 • (⇑E₄ ^ 3 - ⇑E₆ ^ 2) := by
  ext τ
  simp only [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, Pi.smul_apply, Pi.sub_apply, Pi.pow_apply,
    smul_eq_mul]
  ring

theorem isFormOver_discriminant (hR : IsCoefficientRing R) : IsFormOver R 12 discriminant := by
  rw [discriminant_eq]
  exact (((isFormOver_E₄ R).pow 3).sub ((isFormOver_E₆ R).pow 2)).smul (pow_mem (inv_twelve_mem hR) 3)

theorem hasQSeries_discriminant : HasQSeries 1 (qExpansion 1 discriminant) discriminant :=
  hasQSeries_qExpansion (CuspForm.toModularFormₗ CuspForm.discriminant)

theorem coeff_zero_qExpansion_discriminant : coeff 0 (qExpansion 1 discriminant) = 0 :=
  CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

theorem HasQSeries.inv {p : ℂ⟦X⟧} (hf : HasQSeries 1 p f) (hp : p ∈ seriesOver R) (h1 : coeff 0 p = 1)
    (h0 : ∀ τ, f τ ≠ 0) : HasFourierSeriesOver R f⁻¹ := by
  have hper : Function.Periodic (f⁻¹ ∘ ofComplex) (1 : ℝ) := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ => congrArg Inv.inv ((hf _).unique ?_)
    simpa [qParam, mul_add, Complex.exp_add] using hf τ
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f⁻¹ := hf.mdifferentiable.inv h0
  have hi : HasQSeries 1 (qExpansion 1 f⁻¹) f⁻¹ := fun τ => by
    simpa using hasSum_qExpansion one_pos hper hd
      (((hf.tendsto one_ne_zero).inv₀ (h1 ▸ one_ne_zero)).isBigO_one ℝ) τ
  have hm : qExpansion 1 f⁻¹ * p = 1 := (hi.mul hf).unique
    (by convert hasQSeries_one 1; ext τ; simp [h0]) one_ne_zero
  obtain ⟨u, hu⟩ : ∃ u, p.toSubring R hp * u = 1 := ⟨_, mul_invOfUnit _ 1 <| by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact Subtype.ext ((coeff_toSubring p R hp).trans h1)⟩
  have hu' : p * PowerSeries.map R.subtype u = 1 := by
    rw [← map_one (PowerSeries.map R.subtype), ← hu, map_mul]
    congr 1
    ext n
    rw [coeff_map]
    exact (coeff_toSubring p R hp).symm
  refine hi.hasFourierSeriesOver fun n => ?_
  simp [left_inv_eq_right_inv hm hu']

theorem hasFourierSeriesOver_qParam_div_discriminant (hR : IsCoefficientRing R) :
    HasFourierSeriesOver R fun τ => qParam 1 τ / discriminant τ := by
  have h := hasQSeries_discriminant.shift
  simp only [coeff_zero_qExpansion_discriminant, sub_zero, Nat.cast_one] at h
  have hp := (isFormOver_discriminant hR).hasFourierSeriesOver.mem_seriesOver hasQSeries_discriminant
    one_ne_zero
  simpa [Pi.inv_def] using h.inv (R := R) (fun n => by simpa using hp (n + 1))
    (by simpa using ModularForm.discriminant_qExpansion_coeff_one)
    fun τ => div_ne_zero (ModularForm.discriminant_ne_zero τ) (Function.Periodic.qParam_ne_zero _)

abbrev isobaric (R : Subring ℂ) (k : ℤ) : Submodule R (ℍ → ℂ) :=
  Submodule.span R {h : ℍ → ℂ | ∃ a b : ℕ, 4 * (a : ℤ) + 6 * b = k ∧ h = ⇑E₄ ^ a * ⇑E₆ ^ b}

theorem monomial_mem_isobaric (a b : ℕ) (h : 4 * (a : ℤ) + 6 * b = k) :
    ⇑E₄ ^ a * ⇑E₆ ^ b ∈ isobaric R k := Submodule.subset_span ⟨a, b, h, rfl⟩

theorem isFormOver_of_mem_isobaric (hf : f ∈ isobaric R k) : IsFormOver R k f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, b, rfl, rfl⟩ := hf
    exact ((isFormOver_E₄ R).pow a).mul ((isFormOver_E₆ R).pow b)
  | zero => exact .zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.smul c.2

theorem discriminant_mul_mem_isobaric (hR : IsCoefficientRing R) (hf : f ∈ isobaric R (k - 12)) :
    discriminant * f ∈ isobaric R k := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, b, h, rfl⟩ := hf
    rw [discriminant_eq, smul_mul_assoc]
    refine (isobaric R k).smul_mem ⟨_, pow_mem (inv_twelve_mem hR) 3⟩ ?_
    convert (isobaric R k).sub_mem (monomial_mem_isobaric (a + 3) b (by omega))
      (monomial_mem_isobaric a (b + 2) (by omega)) using 1
    ring
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact add_mem hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hf

theorem pow_slash (f : ℍ → ℂ) (k : ℤ) (n : ℕ) (γ : SL(2, ℤ)) : (f ^ n) ∣[k * n] γ = (f ∣[k] γ) ^ n := by
  ext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply, mul_pow, ← neg_mul, zpow_mul, zpow_natCast]

theorem sub_slash (f g : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) : (f - g) ∣[k] γ = f ∣[k] γ - g ∣[k] γ := by
  simp only [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash]

theorem mem_isobaric (hR : IsCoefficientRing R) (hf : HasFourierSeriesOver R f)
    (h : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : f ∈ isobaric R k := by
  induction hn : (k + 1).toNat using Nat.strong_induction_on generalizing k f with | _ n ih => ?_
  by_cases hk : k < 0 ∨ k % 2 = 1 ∨ k = 2
  · have h0 : Module.rank ℂ (ModularForm 𝒮ℒ k) = 0 := by
      rcases hk with hk | hk | rfl
      exacts [ModularForm.levelOne_neg_weight_rank_zero hk,
        ModularForm.levelOne_odd_weight_rank_zero (Int.odd_iff.mpr hk),
        ModularForm.levelOne_weight_two_rank_zero]
    obtain rfl : f = 0 := congrArg DFunLike.coe (rank_zero_iff_forall_zero.mp h0 (toModularForm hf h))
    exact zero_mem _
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, 4 * (a : ℤ) + 6 * b = k := by
    by_cases h4 : k % 4 = 0
    exacts [⟨(k / 4).toNat, 0, by omega⟩, ⟨((k - 6) / 4).toNat, 1, by omega⟩]
  have hq : HasQSeries 1 (qExpansion 1 f) f := hasQSeries_qExpansion (toModularForm hf h)
  have hc := hf.mem_seriesOver hq one_ne_zero 0
  set c := coeff 0 (qExpansion 1 f) with hcdef
  have hm : c • (⇑E₄ ^ a * ⇑E₆ ^ b) ∈ isobaric R k :=
    (isobaric R k).smul_mem ⟨c, hc⟩ (monomial_mem_isobaric a b hab)
  obtain ⟨p, hp, hp0⟩ : ∃ p, HasQSeries 1 p (f - c • (⇑E₄ ^ a * ⇑E₆ ^ b)) ∧ coeff 0 p = 0 := by
    refine ⟨_, hq.sub ((((hasQSeries_qExpansion E₄).pow a).mul
      ((hasQSeries_qExpansion E₆).pow b)).smul c), ?_⟩
    have h4 : coeff 0 (qExpansion 1 E₄) = 1 := EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩
    have h6 : coeff 0 (qExpansion 1 E₆) = 1 := EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩
    rw [coeff_zero_eq_constantCoeff_apply] at h4 h6
    simp [h4, h6, hcdef]
  have hpR := (hf.sub (isFormOver_of_mem_isobaric hm).hasFourierSeriesOver).mem_seriesOver hp one_ne_zero
  have hg : (f - c • (⇑E₄ ^ a * ⇑E₆ ^ b)) / discriminant ∈ isobaric R (k - 12) := by
    refine ih _ (by omega) ?_ (fun γ => ?_) rfl
    · convert (hp.shift.hasFourierSeriesOver fun n => by simpa using hpR (n + 1)).mul
        (hasFourierSeriesOver_qParam_div_discriminant hR) using 1
      ext τ
      simp only [hp0, sub_zero, Nat.cast_one, Pi.mul_apply, Pi.div_apply,
        div_mul_div_cancel₀ (Function.Periodic.qParam_ne_zero _)]
    · rw [ModularForm.div_slash_SL2, discriminant_slash, sub_slash, h, ModularForm.SL_smul_slash, ← hab,
        ModularForm.mul_slash_SL2, pow_slash, pow_slash, modularForm_slash, modularForm_slash]
  convert add_mem (discriminant_mul_mem_isobaric hR hg) hm using 1
  ext τ
  simp [mul_div_cancel₀ _ (ModularForm.discriminant_ne_zero τ)]

end MainClauses.AnabelianReciprocity.ProP.Seeds.Forms
