import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.EtaLinear

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFieldEmbeddings

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem θ_norm1 {g : ℕ} (G : GaussField₂ p g) (k : Fin g) : ‖G.θ k‖ = 1 := by
  classical
  have h := G.gauss (MvPolynomial.X k)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  unfold mvPolynomialGaussNorm
  rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X]
  simp

variable (hE : GaussFieldAbelConverse.ExtensionStatement) (hD : GaussFieldAbelConverse.IntegralGeneratorDifferentBound) (hEta : GaussFieldAbelConverse.EtaFormProperties)
include hE hD hEta

theorem etaBoundByIndex_of_finite_extensions : EtaBoundByIndex p := by
  refine ⟨fun g G W hW => exists_genOver_fixer_eq_natDegree_eq_index G hE hD W hW, ?_⟩
  intro g h G W P k hW hP hadd hdiv i l
  obtain ⟨-, L, x, F, hL, hdeg, hfix⟩ := exists_genOver_fixer_eq_natDegree_eq_index G hE hD W hW
  have hFL := FF_le_of_genOver G hL
  have hinW : ∀ σ : isometricAutFixing L, isometricAutFixingInclusion G hFL σ ∈ W := fun σ => (hfix _).1 fun a ha => σ.2.2 a ha
  have hmul : ∀ σ τ : isometricAutFixing L, isometricAutFixingInclusion G hFL (σ * τ) = isometricAutFixingInclusion G hFL σ * isometricAutFixingInclusion G hFL τ :=
    fun σ τ => Subtype.ext rfl
  have hPL : ∀ i, GaussFieldAbelConverse.Hom L fun σ => P (isometricAutFixingInclusion G hFL σ) i := fun i => by
    refine ⟨fun σ τ => ?_, fun k' => ?_⟩
    · show P (isometricAutFixingInclusion G hFL (σ * τ)) i = P (isometricAutFixingInclusion G hFL σ) i + P (isometricAutFixingInclusion G hFL τ) i
      rw [hmul, hadd _ (hinW σ) _ (hinW τ)]; rfl
    · obtain ⟨T', -, hT', hcont⟩ := hP
      obtain ⟨Tk, hTk, hk⟩ := hcont k'
      refine ⟨Tk, fun s hs => GaussFieldAbelConverse.ArithmeticForms₂.ho_Alg_mono hFL (hTk s hs), fun σ τ hστ => ?_⟩
      have e1 : σ = τ * (τ⁻¹ * σ) := by group
      have hfixk : ∀ s ∈ Tk, (isometricAutFixingInclusion G hFL (τ⁻¹ * σ)).1 s = s := fun s hs => by
        show τ.1.symm (σ.1 s) = s
        rw [hστ s hs]; exact τ.1.symm_apply_apply s
      have e2 : P (isometricAutFixingInclusion G hFL σ) i = P (isometricAutFixingInclusion G hFL τ) i + P (isometricAutFixingInclusion G hFL (τ⁻¹ * σ)) i := by
        conv_lhs => rw [e1]
        rw [hmul, hadd _ (hinW τ) _ (hinW _)]; rfl
      have e3 := (toZModPow_eq_zero_iff_pow_dvd k' _).2 (hk _ hfixk i)
      change PadicInt.toZModPow k' (P (isometricAutFixingInclusion G hFL σ) i) =
        PadicInt.toZModPow k' (P (isometricAutFixingInclusion G hFL τ) i)
      rw [e2, map_add, e3, add_zero]
  obtain ⟨D, hDD⟩ := AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.logDerivationsExist_thm p G.CC (G.ext hL)
  have hxT : finsetAlgebraicOver G.FF {x} := fun s hs => by
    rw [Finset.mem_singleton.1 hs]; exact isAlgebraicOverSubfield_FF_of_genOver G hL
  have e := hy_eq_of_isEtaFormOf G hE hD hEta P _ (isEtaFormOf_eta_div_theta G hEta hL {x} hxT
    (fun σ hσ => fixes_genOver_of_fixes_generator G hL σ (hσ x (Finset.mem_singleton_self x))) P (isometricAutFixingInclusion G hFL)
    (fun σ => rfl) hPL D hDD)
  have hB := ((hEta p G.CC (G.ext hL) _ G.rt _ D (isKummerData_ext_of_genOver G hL) hDD).1 _ (hPL i)).2.2.2.2.2 k
    (fun σ => (toZModPow_eq_zero_iff_pow_dvd k _).2 (hdiv _ (hinW σ) i)) l
  rw [e, norm_div, θ_norm1, div_one]
  have hdeg' : ((G.ext hL).F.natDegree : ℝ) = (W.index : ℝ) := by
    change ((F.natDegree : ℕ) : ℝ) = _; rw [hdeg]
  rw [hdeg'] at hB
  exact hB

end AbsoluteGrothendieck.W71.GaussFieldEmbeddings
