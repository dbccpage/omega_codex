import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem minpoly_eq_X_pow_sub_C_of_finrank_eq {F F' : Type} [Field F] [Field F'] [Algebra F F'] {l : ℕ} (hl : 0 < l)
    {f : F} {y : F'} (hy : y ^ l = algebraMap F F' f)
    (hgen : IntermediateField.adjoin F ({y} : Set F') = ⊤) (hdeg : Module.finrank F F' = l) :
    minpoly F y = X ^ l - C f := by
  have hint : IsIntegral F y := ⟨X ^ l - C f, monic_X_pow_sub_C f hl.ne', by simp [hy]⟩
  have h1 : Module.finrank F (IntermediateField.adjoin F ({y} : Set F')) = (minpoly F y).natDegree :=
    IntermediateField.adjoin.finrank hint
  rw [hgen, IntermediateField.finrank_top', hdeg] at h1
  have hdvd : minpoly F y ∣ X ^ l - C f := minpoly.dvd F y (by simp [hy])
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_X_pow_sub_C f hl.ne')
    hdvd ?_).symm
  rw [natDegree_X_pow_sub_C, ← h1]

def PowerBasisOfAdjoinEqTop {F F' : Type} [Field F] [Field F'] [Algebra F F'] {y : F'} (hint : IsIntegral F y)
    (hgen : IntermediateField.adjoin F ({y} : Set F') = ⊤) : PowerBasis F F' :=
  (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)

theorem powerBasisOfAdjoinEqTop_gen {F F' : Type} [Field F] [Field F'] [Algebra F F'] {y : F'}
    (hint : IsIntegral F y) (hgen : IntermediateField.adjoin F ({y} : Set F') = ⊤) :
    (PowerBasisOfAdjoinEqTop hint hgen).gen = y := by
  simp [PowerBasisOfAdjoinEqTop, PowerBasis.map_gen, IntermediateField.adjoin.powerBasis_gen]

theorem exists_algEquiv_root_eq_rootOfUnity_mul {F F' : Type} [Field F] [Field F'] [Algebra F F'] {l : ℕ} (hl : 0 < l)
    {f : F} {y : F'} (hy : y ^ l = algebraMap F F' f)
    (hgen : IntermediateField.adjoin F ({y} : Set F') = ⊤) (hdeg : Module.finrank F F' = l)
    {ξ : F} (hξ : ξ ^ l = 1) : ∃ σ : F' ≃ₐ[F] F', σ y = algebraMap F F' ξ * y := by
  have hint : IsIntegral F y := ⟨X ^ l - C f, monic_X_pow_sub_C f hl.ne', by simp [hy]⟩
  set pb := PowerBasisOfAdjoinEqTop hint hgen
  have hg : pb.gen = y := powerBasisOfAdjoinEqTop_gen hint hgen
  have hmp : minpoly F pb.gen = X ^ l - C f := by rw [hg]; exact minpoly_eq_X_pow_sub_C_of_finrank_eq hl hy hgen hdeg
  have hξ0 : ξ ≠ 0 := by
    rintro rfl; rw [zero_pow hl.ne'] at hξ; exact zero_ne_one hξ
  have hroot : ∀ η : F, η ^ l = 1 → aeval (algebraMap F F' η * y) (minpoly F pb.gen) = 0 := by
    intro η hη
    rw [hmp]
    rw [map_sub, map_pow, aeval_X, aeval_C, mul_pow, ← map_pow, hη, map_one, one_mul, hy, sub_self]
  let σ := pb.lift _ (hroot ξ hξ)
  let τ := pb.lift _ (hroot ξ⁻¹ (by rw [inv_pow, hξ, inv_one]))
  have hσ : σ y = algebraMap F F' ξ * y := by
    calc σ y = σ pb.gen := by rw [hg]
      _ = _ := pb.lift_gen _ _
  have hτ : τ y = algebraMap F F' ξ⁻¹ * y := by
    calc τ y = τ pb.gen := by rw [hg]
      _ = _ := pb.lift_gen _ _
  have h1 : σ.comp τ = AlgHom.id F F' := by
    apply pb.algHom_ext
    rw [hg, AlgHom.comp_apply, hτ, map_mul, AlgHom.commutes, hσ, AlgHom.id_apply, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ hξ0, map_one, one_mul]
  have h2 : τ.comp σ = AlgHom.id F F' := by
    apply pb.algHom_ext
    rw [hg, AlgHom.comp_apply, hσ, map_mul, AlgHom.commutes, hτ, AlgHom.id_apply, ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ hξ0, map_one, one_mul]
  exact ⟨AlgEquiv.ofAlgHom σ τ h1 h2, hσ⟩

end G
end PadicSections
