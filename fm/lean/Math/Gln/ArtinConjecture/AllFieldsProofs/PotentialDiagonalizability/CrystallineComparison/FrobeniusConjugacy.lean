import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CrystallineComparison.InvariantBasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped TensorProduct Matrix Classical
noncomputable section
namespace ArtinAllFieldsProofs.InvariantBasisComparison
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem iter_map_mul {R : Type} [CommRing R] {n : ℕ} (φ : R →+* R) (f : ℕ) (M N : Matrix (Fin n) (Fin n) R) :
    (M * N).map (⇑φ)^[f] = M.map (⇑φ)^[f] * N.map (⇑φ)^[f] := by
  rw [← RingHom.coe_pow]
  exact Matrix.map_mul

theorem cmpConj {n : ℕ} (H : Subgroup (Γ p)) (ρ : LRep p n) (f : ℕ) (A : Matrix (Fin n) (Fin n) (Qp p))
    (W : GL (Fin n) (EichlerShimuraIwahori.BQ p)) (hWσ : ∀ g ∈ H, act σB ρ g W.val = W.val)
    (hWφ : W.val.map (⇑(coeffTensorMap (Qp p) φB))^[f] =
      W.val * A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)))
    (P' Pi : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p)) (hPu : IsUnit P') (hPσ : ∀ g ∈ H, act σB ρ g P' = P')
    (hPφ : P'.map (⇑(coeffTensorMap (Qp p) φB))^[f] = P' * Pi)
    (hfix : ∀ y : EichlerShimuraIwahori.BQ p, (∀ g ∈ H, algClosureTensorMap (σB g) y = y) → (⇑(coeffTensorMap (Qp p) φB))^[f] y = y) :
    (A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))).charpoly = Pi.charpoly := by
  set Y : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p) := (W⁻¹).val * P' with hYdef
  have hWY : W.val * Y = P' := by
    rw [hYdef, ← mul_assoc, Units.mul_inv, one_mul]
  have hYu : IsUnit Y := (Units.isUnit W⁻¹).mul hPu
  clear_value Y
  have hYσ : ∀ g ∈ H, Y.map (algClosureTensorMap (σB g)) = Y := by
    intro g hg
    have h1 := hWσ g hg
    have h2 := hPσ g hg
    unfold act at h1 h2
    set R : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p) := (ρ g).val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) with hR
    have hRu : IsUnit R := by
      refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
      rw [hR, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit (ρ g))).map _
    have hWu : IsUnit (W.val.map (algClosureTensorMap (σB g))) := by
      refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
      rw [show (W.val.map (algClosureTensorMap (σB g))) =
        (algClosureTensorMap (σB g)).toRingHom.mapMatrix ↑W from rfl, ← RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit W)).map _
    have key : R * (W.val.map (algClosureTensorMap (σB g)) * Y.map (algClosureTensorMap (σB g))) =
        R * (W.val.map (algClosureTensorMap (σB g)) * Y) := by
      have m : W.val.map (algClosureTensorMap (σB g)) * Y.map (algClosureTensorMap (σB g)) =
          P'.map (algClosureTensorMap (σB g)) := by
        rw [← hWY]
        exact (Matrix.map_mul (f := (algClosureTensorMap (σB g)).toRingHom)).symm
      rw [m, h2, ← mul_assoc, h1, hWY]
    have k2 := hRu.mul_left_cancel key
    exact hWu.mul_left_cancel k2
  have hYφ : Y.map (⇑(coeffTensorMap (Qp p) φB))^[f] = Y := by
    ext i j
    exact hfix _ fun g hg => congrFun (congrFun (hYσ g hg) i) j
  have hAY : A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * Y = Y * Pi := by
    have e1 : (W.val * Y).map (⇑(coeffTensorMap (Qp p) φB))^[f] =
        W.val * A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * Y := by
      have this : (W.val * Y).map (⇑(coeffTensorMap (Qp p) φB))^[f] =
          W.val.map (⇑(coeffTensorMap (Qp p) φB))^[f] * Y.map (⇑(coeffTensorMap (Qp p) φB))^[f] :=
        iter_map_mul (coeffTensorMap (Qp p) φB).toRingHom f W.val Y
      rw [this, hWφ, hYφ]
    have e2 : W.val * (Y * Pi) = W.val * (A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * Y) := by
      rw [← mul_assoc, hWY, ← hPφ, ← hWY, e1, mul_assoc]
    exact ((Units.isUnit W).mul_left_cancel e2).symm
  have hconj : A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) = (hYu.unit : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p)) * Pi *
      (hYu.unit : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p))⁻¹ := by
    rw [IsUnit.unit_spec, ← hAY, mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hYu),
      mul_one]
  rw [hconj]
  exact Matrix.charpoly_units_conj hYu.unit Pi

theorem algebraMap_tensor_bcris_injective : Function.Injective (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) := by
  have := (PadicHodge.V.nontrivial_tens (p := p)).1
  exact (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)).injective
end ArtinAllFieldsProofs.InvariantBasisComparison
