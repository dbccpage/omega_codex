import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.Statements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.IsotypicPart.Idempotent
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.LowCoefficients
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem cardDivCharacterIsUnit_holds : CardDivCharacterIsUnit := by
  intro l p _ hp hlp ka K _ _ _ _ et hker g
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have hfin : Finite (HE.GK K ⧸ et.ker) := Subgroup.quotient_finite_of_isOpen _ hker
  have hn : ∃ n : ℕ, 0 < n ∧ ∀ x, et x ^ n = 1 := by
    refine ⟨Nat.card (HE.GK K ⧸ et.ker), Nat.card_pos, fun x => ?_⟩
    have h1 : ((x : HE.GK K ⧸ et.ker) ^ Nat.card (HE.GK K ⧸ et.ker)) = 1 := pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker] at h1
    rw [← map_pow]; exact h1
  rw [norm_mul, norm_natCard_eq_one_of_ne_char hp hlp ka, one_mul, ← map_inv, norm_character_eq_one_of_finite_order et hn]

theorem characterIdempotentNormalized_holds : CharacterIdempotentNormalized := by
  intro F _ r Γ _ _ τ e T σ hcard hσ he
  let τm : Γ →* Matrix (Fin r) (Fin r) F := (Units.coeHom _).comp τ
  let θ : Γ → F := fun γ => ((e γ)⁻¹ : Fˣ)
  have hθ : ∀ h k, θ (h * k) = θ h * θ k := by
    intro h k; simp only [θ, map_mul, mul_inv, Units.val_mul]
  have hθσ : ∀ γ, θ (σ γ) = θ γ := fun γ => by simp only [θ, he]
  have hTτ : ∀ γ, (T : Matrix (Fin r) (Fin r) F) * τm γ = τm (σ γ) * T := by
    intro γ
    have h := congrArg (fun u : Matrix.GeneralLinearGroup (Fin r) F => (u : Matrix (Fin r) (Fin r) F) * T) (hσ γ)
    simp only [Units.val_mul, mul_assoc, Units.inv_mul, mul_one] at h
    simpa [τm] using h
  refine ⟨(Fintype.card Γ : F)⁻¹ • ∑ h, θ h • τm h, character_average_mul_self τm θ hθ hcard, ?_, ?_⟩
  · have hS : (∑ h, θ h • τm h) * T = (T : Matrix (Fin r) (Fin r) F) * ∑ h, θ h • τm h := by
      rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [Matrix.mul_smul, hTτ, Matrix.smul_mul]
      rw [← Equiv.sum_comp σ.toEquiv (fun h => θ h • (τm h * (T : Matrix (Fin r) (Fin r) F)))]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp [hθσ]
    rw [Matrix.smul_mul, Matrix.mul_smul, hS]
  · intro M
    rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul,
      div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
