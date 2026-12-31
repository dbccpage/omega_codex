import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CharacterDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong
open NumberField IsDedekindDomain HeightOneSpectrum
open AdelicSymplecticBasics (Pl Fv)

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]

theorem val_exp {v : Pl k} {y : Fv k v} (hy : y ≠ 0) : ∃ m : ℤ, Valued.v y = WithZero.exp m := by
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 ((Valued.v : Valuation (Fv k v) _).ne_zero_iff.2 hy)
  exact ⟨Multiplicative.toAdd a, by rw [← ha]; rfl⟩

theorem v_alg (v : Pl k) (x : k) : Valued.v (algebraMap k (Fv k v) x) = valuation k v x :=
  valuedAdicCompletion_eq_valuation' v x

theorem norm_modelCompletionExtension_of_valued_eq_one (σ : k →+* AutomorphyLiftingStatement.Ql p) {u : Fv k (DefiniteUnitaryGroup.placeOfEmbedding₄ σ)} (hu : Valued.v u = 1) :
    ‖ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelCompletionExtension σ u‖ = 1 := by
  have hu0 : u ≠ 0 := by intro h; rw [h, map_zero] at hu; exact zero_ne_one hu
  have h1 := (ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.valued_le_one_iff_norm_modelCompletionExtension_le_one σ u).1 hu.le
  have h2 := (ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.valued_le_one_iff_norm_modelCompletionExtension_le_one σ u⁻¹).1 (by rw [map_inv₀, hu, inv_one])
  rw [map_inv₀, norm_inv] at h2
  have hpos : 0 < ‖ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelCompletionExtension σ u‖ := norm_pos_iff.2 ((map_ne_zero _).2 hu0)
  exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)

theorem norm_modelCompletionExtension_eq_zpow (σ : k →+* AutomorphyLiftingStatement.Ql p) {x : k} (hx : valuation k (DefiniteUnitaryGroup.placeOfEmbedding₄ σ) x = WithZero.exp (-1))
    {y : Fv k (DefiniteUnitaryGroup.placeOfEmbedding₄ σ)} {m : ℤ} (hm : Valued.v y = WithZero.exp m) :
    ‖ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelCompletionExtension σ y‖ = ‖σ x‖ ^ (-m) := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, map_zero] at hx; exact (WithZero.exp_ne_zero hx.symm).elim
  set u := y * algebraMap k (Fv k (DefiniteUnitaryGroup.placeOfEmbedding₄ σ)) x ^ m with hu
  have hv : Valued.v u = 1 := by
    rw [hu, map_mul, map_zpow₀, v_alg, hx, hm, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have h := norm_modelCompletionExtension_of_valued_eq_one σ hv
  rw [hu, map_mul, map_zpow₀, ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem.modelCompletionExtension_algebraMap, norm_mul, norm_zpow] at h
  have hs : ‖σ x‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero σ).2 hx0)
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left h

end ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong
