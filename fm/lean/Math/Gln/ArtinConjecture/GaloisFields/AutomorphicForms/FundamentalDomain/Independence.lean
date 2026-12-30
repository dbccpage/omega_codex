import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z ArtinGaloisProofs.z6quo
open scoped ComplexOrder Classical

namespace ArtinGaloisProofs.PosDefFormDomain
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {D D' : Set X.Z}

theorem lint_piece {A B : Set X.Z} (hA : X.IsStrictFundamentalDomain A) (hB : X.IsStrictFundamentalDomain B)
    (G : X.Z → ENNReal) :
    ∫⁻ z in A, G z ∂X.μ = ∑' g : GL (Fin N) K, ∫⁻ z in A ∩ T X g ⁻¹' B, G z ∂X.μ := by
  have hu : (⋃ g : GL (Fin N) K, A ∩ T X g ⁻¹' B) = A := by
    rw [← Set.inter_iUnion, pre_union X hB]; exact Set.inter_eq_left.2 fun z hz => hA.2.1 z hz
  have := lintegral_iUnion (μ := X.μ) (fun g => hA.1.inter (pre_meas X hB g))
    (fun a b hab => (pre_disj X hB hab).mono Set.inter_subset_right Set.inter_subset_right) G
  rwa [hu] at this

theorem lint_indep (hD : X.IsStrictFundamentalDomain D) (hD' : X.IsStrictFundamentalDomain D') (G : X.Z → ENNReal)
    (hinv : ∀ g, ∀ z ∈ coneCylinder X, ENNReal.ofReal (cc g) * G (T X g z) = G z) :
    ∫⁻ z in D', G z ∂X.μ = ∫⁻ z in D, G z ∂X.μ := by
  rw [lint_piece X hD hD' G, lint_piece X hD' hD G]
  refine ((Equiv.inv (GL (Fin N) K)).tsum_eq _).symm.trans (tsum_congr fun g => ?_)
  show ∫⁻ z in D' ∩ T X g⁻¹ ⁻¹' D, G z ∂X.μ = _
  have e : T X g ⁻¹' (D' ∩ T X g⁻¹ ⁻¹' D) = D ∩ T X g ⁻¹' D' := by
    ext z; simp only [Set.mem_preimage, Set.mem_inter_iff, T_inv, and_comm]
  have := setLInt_T X g (D' ∩ T X g⁻¹ ⁻¹' D) G
  rw [e, cc_inv] at this
  have e2 : ∫⁻ z in D ∩ T X g ⁻¹' D', G z ∂X.μ =
      ∫⁻ z in D ∩ T X g ⁻¹' D', ENNReal.ofReal (cc g) * G (T X g z) ∂X.μ :=
    setLIntegral_congr_fun (hD.1.inter (pre_meas X hD' g)) fun z hz => (hinv g z (hD.2.1 z hz.1)).symm
  rw [e2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, this, ← mul_assoc, ← ENNReal.ofReal_mul (cc_pos g).le,
    mul_inv_cancel₀ (cc_pos g).ne', ENNReal.ofReal_one, one_mul]

theorem cc_cast (g : GL (Fin N) K) :
    ((|(Algebra.norm ℚ g.val.det : ℚ)| ^ N : ℚ) : ℂ) = ((cc g : ℝ) : ℂ) := by
  rw [cc, Complex.ofReal_pow, Complex.ofReal_ratCast, Rat.cast_pow]

theorem part2 (hD : X.IsStrictFundamentalDomain D) (hD' : X.IsStrictFundamentalDomain D') (F : X.Z → ℂ)
    (hF : AEStronglyMeasurable F (X.μ.restrict {z | z.1 ∈ X.cone}))
    (hinv : ∀ g, ∀ z : X.Z, z.1 ∈ X.cone →
      ((|(Algebra.norm ℚ g.val.det : ℚ)| ^ N : ℚ) : ℂ) * F (X.act g z.1, iK K N g • z.2) = F z) :
    (IntegrableOn F D X.μ → IntegrableOn F D' X.μ) ∧ ∫ z in D, F z ∂X.μ = ∫ z in D', F z ∂X.μ := by
  have hi : ∀ g, ∀ z ∈ coneCylinder X, (cc g : ℂ) * F (T X g z) = F z := fun g z hz => by
    rw [← cc_cast]; exact hinv g z hz
  have hG : ∀ g, ∀ z ∈ coneCylinder X, ENNReal.ofReal (cc g) * ‖F (T X g z)‖ₑ = ‖F z‖ₑ := fun g z hz => by
    rw [← hi g z hz, enorm_mul, ← ofReal_norm (cc g : ℂ), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (cc_pos g)]
  have hl := lint_indep X hD hD' (fun z => ‖F z‖ₑ) hG
  have hm : ∀ {A : Set X.Z}, X.IsStrictFundamentalDomain A → AEStronglyMeasurable F (X.μ.restrict A) := fun {A} hA =>
    hF.mono_measure (Measure.restrict_mono (fun z hz => hA.2.1 z hz) le_rfl)
  have tr1 : IntegrableOn F D X.μ → IntegrableOn F D' X.μ := fun h =>
    ⟨hm hD', by unfold HasFiniteIntegral; rw [hl]; exact h.2⟩
  have tr2 : IntegrableOn F D' X.μ → IntegrableOn F D X.μ := fun h =>
    ⟨hm hD, by unfold HasFiniteIntegral; rw [← hl]; exact h.2⟩
  refine ⟨tr1, ?_⟩
  by_cases h : IntegrableOn F D X.μ
  · exact (indep X hD hD' h (tr1 h) hi).symm
  · rw [integral_undef h, integral_undef (fun h' => h (tr2 h'))]

end ArtinGaloisProofs.PosDefFormDomain
