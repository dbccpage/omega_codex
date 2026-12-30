import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.RationalInvariance
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.Relations
import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.Minors.MatrixMultiplicationMap
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.WhittakerCoefficientInjective
open ArtinGalois.GlobalWhittakerIntegral ArtinGalois.F3G ArtinGaloisProofs.ColumnIntegralInduction ArtinGalois.AdelicMeasuresSpectralDensities

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem chi_inv_cont (Z : Fix K n) : Continuous fun u : RamanujanSelberg.G K n => (Z.χ u)⁻¹ := by
  have hs : Continuous fun u : RamanujanSelberg.G K n => ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by
      split_ifs
      · exact Units.continuous_val.matrix_elem i j
      · exact continuous_const
  have : (fun u : RamanujanSelberg.G K n => (Z.χ u)⁻¹) =
      fun u => (((Z.ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0))⁻¹ : Circle) : ℂ) := by
    funext u; rw [Circle.coe_inv]; rfl
  rw [this]
  exact continuous_subtype_val.comp ((Z.cont.comp hs).inv)

theorem sd_one : sd (1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad K)) = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · exact Matrix.one_apply_ne (fun e => by rw [e] at h; omega)
  · rfl

theorem character_columnMatrix_inv (Z : Fix K n) (j : Fin n) (h0 : 0 < j.val) (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) :
    (Z.χ (columnUnipotent j x))⁻¹ = chC Z.ψ j x := by
  rw [chC_eq_character_neg_last Z.ψ j h0 x]
  show ((Z.ψ (sd (columnUnipotent j x).val) : ℂ))⁻¹ = _
  rw [colM_val, sd_add, sd_one, zero_add, sd_colX j h0, ← Circle.coe_inv, ← AddChar.map_neg_eq_inv]

theorem columnMatrix_mem_adelicUnipotent (j : Fin n) (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) : columnUnipotent j x ∈ AdelicUpperUnipotent K n := by
  rw [ArtinGaloisProofs.SpectralMeasureRelations.adelicUnipotent_eq_upperUnitriangular]
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have hab' : b < a := hab
    rw [colM_val, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hab'), colX_apply_eq_zero j x, zero_add]
    rintro ⟨ha, rfl⟩
    exact lt_asymm ha hab'
  · rw [colM_val, Matrix.add_apply, Matrix.one_apply_eq, colX_apply_eq_zero j x (fun h => lt_irrefl _ (h.2 ▸ h.1)), add_zero]

theorem exists_norm_Wc_le {Ψ : AddChar (RamanujanSelberg.Ad K) Circle} {φ : RamanujanSelberg.G K n → ℂ} (hb : ∃ C, ∀ g, ‖φ g‖ ≤ C) (m : ℕ) :
    ∃ C, ∀ g, ‖PartialWhittakerIntegral Ψ φ m g‖ ≤ C := by
  induction m with
  | zero => exact hb
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    by_cases h : m + 1 < n
    · refine ⟨C * (ArtinGaloisProofs.AdelicIntegralLinearInvariance.μ K {i : Fin n // i < cj n m h}).real (AdelicFundamentalBox K _), fun g => ?_⟩
      rw [ArtinGaloisProofs.WhittakerNonvanishing.partialWhittaker_succ Ψ φ m h g]
      refine norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 ArtinGaloisProofs.AdelicIntegralLinearInvariance.vol_ne_top) fun x _ => ?_
      rw [norm_mul]
      have : ‖chC Ψ (cj n m h) x‖ = 1 := by
        unfold chC; split_ifs
        · exact Circle.norm_coe _
        · simp
      rw [this, mul_one]; exact hC _
    · exact ⟨C, fun g => by rw [ArtinGaloisProofs.WhittakerNonvanishing.Wc_succ_of_not_lt₂ Ψ φ m h g]; exact hC g⟩

theorem int_right (Z : Fix K n) (F : AdelicUpperUnipotent K n → ℂ)
    (hF : ∀ (γ : (RationalGeneralLinear K n).subgroupOf (AdelicUpperUnipotent K n)) (x : AdelicUpperUnipotent K n), F (γ • x) = F x) (c : AdelicUpperUnipotent K n) :
    ∫ u in Z.DU, F (u * c) ∂Z.μU = ∫ u in Z.DU, F u ∂Z.μU := by
  have := Z.hU
  have := ArtinGaloisProofs.a12_unimod.u_right Z
  have := ArtinGaloisProofs.a12_unimod.countable_rational_unitriangular (k := K) (r := n)
  have hmp : MeasurePreserving (· * c) Z.μU Z.μU := measurePreserving_mul_right Z.μU c
  have hme : MeasurableEmbedding (· * c) := (MeasurableEquiv.mulRight c).measurableEmbedding
  have e1 := hmp.setIntegral_preimage_emb hme F ((· * c⁻¹) ⁻¹' Z.DU)
  have hpre : (· * c) ⁻¹' ((· * c⁻¹) ⁻¹' Z.DU) = Z.DU := by ext u; simp
  rw [hpre] at e1
  rw [e1]
  have hfd : IsFundamentalDomain ((RationalGeneralLinear K n).subgroupOf (AdelicUpperUnipotent K n)) ((· * c⁻¹) ⁻¹' Z.DU) Z.μU :=
    Z.fdU.preimage_of_equiv (measurePreserving_mul_right Z.μU c⁻¹).quasiMeasurePreserving
      (e := id) Function.bijective_id (fun γ x => by simp [Subgroup.smul_def, mul_assoc])
  have : SMulInvariantMeasure ((RationalGeneralLinear K n).subgroupOf (AdelicUpperUnipotent K n)) (AdelicUpperUnipotent K n) Z.μU :=
    ⟨fun c t _ => measure_preimage_mul Z.μU c.1 t⟩
  exact hfd.setIntegral_eq Z.fdU hF

end ArtinGaloisProofs.WhittakerCoefficientInjective
