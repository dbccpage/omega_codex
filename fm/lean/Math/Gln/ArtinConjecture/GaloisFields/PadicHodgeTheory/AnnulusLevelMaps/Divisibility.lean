import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AnnulusLevelMaps.PowerBounds
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open PadicHodge ArtinGalois.AinfAnnulus ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lvl178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section QRd
variable (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]

theorem map_eq_annulusBaseChangeX : ArtinGaloisProofs.beta178.toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O}) (AnnulusTensorVariable p O) = AnnulusBaseChangeX p O := by
  rw [AnnulusBaseChangeX, ArtinGaloisProofs.beta178.ιQ_eq, AnnulusTensorVariable, baseChangeInclusion_apply_eq_tmul_one]

omit [Fact p.Prime] in
theorem dense_gen {R : Type} [CommRing R] (x : R) (M : ℕ) (y : AdicCompletion (Ideal.span {x}) R) :
    ∃ (f : R) (z : AdicCompletion (Ideal.span {x}) R),
      y - ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ f = ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ x ^ M * z := by
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {x}) R M y)
  have h1 : y - AdicCompletion.of _ _ f ∈ (Ideal.span {x} ^ M • ⊤ : Submodule R (AdicCompletion (Ideal.span {x}) R)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, ← hf, Submodule.mkQ_apply, sub_self]
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at h1
  obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h1
  refine ⟨f, z, ?_⟩
  change y - AdicCompletion.of _ _ f = _
  rw [← hz, Algebra.smul_def, map_pow]
  rfl

omit [Fact p.Prime] in
theorem of_dvd_gen {R : Type} [CommRing R] (x : R) (M : ℕ) (f : R) (z : AdicCompletion (Ideal.span {x}) R)
    (h : ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ f = ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ x ^ M * z) : ∃ f', f = x ^ M * f' := by
  have h1 : AdicCompletion.of _ _ f ∈ (Ideal.span {x} ^ M • ⊤ : Submodule R (AdicCompletion (Ideal.span {x}) R)) := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨z, trivial, ?_⟩
    rw [Algebra.smul_def, map_pow]
    exact h.symm
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
    AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul] at h1
  obtain ⟨f', -, hf'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h1
  exact ⟨f', by rw [← hf', smul_eq_mul]⟩

theorem dense (M : ℕ) (y : AnnulusBaseChange p O) :
    ∃ (f : AnnulusTensor p O) (z : AnnulusBaseChange p O), y - ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ f = AnnulusBaseChangeX p O ^ M * z := by
  have := dense_gen (AnnulusTensorVariable p O) M y
  rwa [map_eq_annulusBaseChangeX] at this

theorem of_dvd (M : ℕ) (f : AnnulusTensor p O) (z : AnnulusBaseChange p O) (h : ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ f = AnnulusBaseChangeX p O ^ M * z) :
    ∃ f', f = AnnulusTensorVariable p O ^ M * f' := by
  rw [← map_eq_annulusBaseChangeX] at h
  exact of_dvd_gen (AnnulusTensorVariable p O) M f z h

variable (N0 : ℕ) (cO h0 : O) (hc : PolynomialVariableImage p O ^ N0 = (p : O) * cO) (hh : (p : O) = PolynomialVariableImage p O * h0)

include hc in
theorem p_dense (N : ℕ) (y : AnnulusBaseChange p O) :
    ∃ (f : AnnulusTensor p O) (z : AnnulusBaseChange p O), y - ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ f = (p : AnnulusBaseChange p O) ^ N * z := by
  obtain ⟨f, z, hz⟩ := dense O (N0 * N) y
  refine ⟨f, ιQ p O cO ^ N * z, ?_⟩
  rw [hz, pow_mul, AnnulusBaseChangeX, ← map_pow, hc, map_mul, map_natCast, mul_pow, mul_assoc]

include hc hh in
theorem p_div (N : ℕ) (f : AnnulusTensor p O) (z : AnnulusBaseChange p O) (h : ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ f = (p : AnnulusBaseChange p O) ^ N * z) :
    ∃ F, f = (p : AnnulusTensor p O) ^ N * F := by
  obtain ⟨f1, z2, hz2⟩ := p_dense O N0 cO hc (N0 * N) z
  have e : ArtinGaloisProofs.beta178.toAdicCompletionRingHom _ (f - (p : AnnulusTensor p O) ^ N * f1) = AnnulusBaseChangeX p O ^ (N0 * N) * ((p : AnnulusBaseChange p O) ^ N * ιQ p O h0 ^ (N0 * N) * z2) := by
    have hofp : ArtinGaloisProofs.beta178.toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O}) (p : AnnulusTensor p O) = (p : AnnulusBaseChange p O) := by
      convert map_natCast (ArtinGaloisProofs.beta178.toAdicCompletionRingHom (Ideal.span {AnnulusTensorVariable p O})) p
    have hp : (p : AnnulusBaseChange p O) = AnnulusBaseChangeX p O * ιQ p O h0 := by rw [AnnulusBaseChangeX, ← map_mul, ← hh, map_natCast]
    have hpow : (p : AnnulusBaseChange p O) ^ (N0 * N) = AnnulusBaseChangeX p O ^ (N0 * N) * ιQ p O h0 ^ (N0 * N) := by rw [hp, mul_pow]
    rw [map_sub, h, map_mul, map_pow, hofp]
    linear_combination (p : AnnulusBaseChange p O) ^ N * hz2 + ((p : AnnulusBaseChange p O) ^ N * z2) * hpow
  obtain ⟨f', hf'⟩ := of_dvd O (N0 * N) _ _ e
  have hX : AnnulusTensorVariable p O ^ N0 = (p : AnnulusTensor p O) * iR p O cO := by rw [AnnulusTensorVariable, ← map_pow, hc, map_mul, map_natCast]
  refine ⟨f1 + iR p O cO ^ N * f', ?_⟩
  rw [pow_mul, hX] at hf'
  linear_combination hf'
end QRd

end
end ArtinGaloisProofs.lvl178
