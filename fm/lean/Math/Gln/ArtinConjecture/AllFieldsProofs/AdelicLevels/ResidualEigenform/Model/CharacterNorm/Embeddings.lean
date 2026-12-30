import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CharacterNorm.GlobalUniformiser
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong
open NumberField IsDedekindDomain HeightOneSpectrum
open AdelicSymplecticBasics (Pl Fv)

variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime]

theorem norm_prime_padicAlgClosure₂ : ‖(p : AutomorphyLiftingStatement.Ql p)‖ = (p : ℝ)⁻¹ := by
  rw [show (p : AutomorphyLiftingStatement.Ql p) = algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (p : ℚ_[p]) from (map_natCast _ _).symm,
    PadicAlgCl.norm_extends, Padic.norm_p]

theorem p_mem (τ : k →+* AutomorphyLiftingStatement.Ql p) : (p : 𝓞 k) ∈ (DefiniteUnitaryGroup.placeOfEmbedding₄ τ).asIdeal := by
  rw [← intValuation_lt_one_iff_mem, ← valuation_of_algebraMap (K := k)]
  by_contra h
  push_neg at h
  have h1 : valuation k (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) ((p : k)⁻¹) ≤ 1 := by
    rw [map_inv₀]
    have h' : 1 ≤ valuation k (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) (p : k) := by simpa using h
    exact inv_le_one_of_one_le₀ h'
  have h2 := (DefiniteUnitaryGroup.placeOfEmbedding_valuation_le_one_iff τ _).1 h1
  rw [map_inv₀, map_natCast, norm_inv, norm_prime_padicAlgClosure₂, inv_inv] at h2
  exact absurd h2 (not_le.2 (by exact_mod_cast hp.out.one_lt))

theorem norm_eq_one {τ : k →+* AutomorphyLiftingStatement.Ql p} {x : 𝓞 k} (hx : x ∉ (DefiniteUnitaryGroup.placeOfEmbedding₄ τ).asIdeal) : ‖τ (x : k)‖ = 1 := by
  have hv : valuation k (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) (x : k) = 1 := by
    rw [valuation_of_algebraMap]; exact intValuation_eq_one_iff.2 hx
  have hx0 : (x : k) ≠ 0 := by
    intro h; rw [h, map_zero] at hv; exact zero_ne_one hv
  have h1 := (DefiniteUnitaryGroup.placeOfEmbedding_valuation_le_one_iff τ _).1 hv.le
  have h2 := (DefiniteUnitaryGroup.placeOfEmbedding_valuation_le_one_iff τ ((x : k)⁻¹)).1 (by rw [map_inv₀, hv, inv_one])
  rw [map_inv₀, norm_inv] at h2
  have hpos : 0 < ‖τ (x : k)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 hx0)
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)

theorem norm_lt_one_iff_mem (τ : k →+* AutomorphyLiftingStatement.Ql p) (x : 𝓞 k) :
    x ∈ (DefiniteUnitaryGroup.placeOfEmbedding₄ τ).asIdeal ↔ ‖τ (x : k)‖ < 1 := by
  constructor
  · intro hx
    have hv : valuation k (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) (x : k) < 1 := by
      rw [valuation_of_algebraMap]; exact (intValuation_lt_one_iff_mem _ _).2 hx
    exact (DefiniteUnitaryGroup.norm_le_one_of_plOf_valuation_le_one τ hv.le).2 hv
  · intro h
    by_contra hx
    rw [norm_eq_one hx] at h
    exact lt_irrefl _ h

theorem val_unif {w : Pl k} {y : 𝓞 k} (hy1 : y ∈ w.asIdeal) (hy2 : y ∉ w.asIdeal ^ 2) :
    valuation k w (y : k) = WithZero.exp (-1) := by
  rw [valuation_of_algebraMap]
  have hy0 : y ≠ 0 := by rintro rfl; exact hy2 (Ideal.zero_mem _)
  have hne : w.intValuation y ≠ 0 := intValuation_ne_zero w y hy0
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 hne
  have e : w.intValuation y = WithZero.exp (Multiplicative.toAdd a) := by rw [← ha]; rfl
  have h1 := (intValuation_le_pow_iff_mem w y 1).2 (by rwa [pow_one])
  have h2 : ¬ w.intValuation y ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := fun h => hy2 ((intValuation_le_pow_iff_mem w y 2).1 h)
  rw [e, WithZero.exp_le_exp] at h1 h2
  rw [e]
  congr 1
  push_cast at h1 h2
  omega

theorem prod_emb (y : k) :
    ∏ τ : k →+* AutomorphyLiftingStatement.Ql p, ‖τ y‖ = ‖algebraMap ℚ (AutomorphyLiftingStatement.Ql p) (Algebra.norm ℚ y)‖ := by
  rw [Algebra.norm_eq_prod_embeddings ℚ (AutomorphyLiftingStatement.Ql p) y, norm_prod]
  exact Fintype.prod_equiv (RingHom.equivRatAlgHom k (AutomorphyLiftingStatement.Ql p)) _ _ (fun τ => rfl)

end ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong
