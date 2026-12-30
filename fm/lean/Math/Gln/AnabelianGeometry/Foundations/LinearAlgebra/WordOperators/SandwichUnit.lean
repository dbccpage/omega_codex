import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.TargetDigitWords
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.LevelReduction
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.UnitBallNorms

noncomputable section

namespace PadicSections
namespace G
namespace LambdaUnit

open KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem lam_unit (hW : WRing X om W0) (Mv : Model W0 (p : W0) (SiV X)) (hAx : Mv.IsNonemptyWordModel)
    (hTg : TgtV Mv) (k : ℕ) (f1w : List (SiV X)) (hwordNeNil : f1w ≠ [])
    (hf1S : ∀ a ∈ f1w, a ∈ BackgroundLetterSet X)
    (hF : ∀ κ, 1 ≤ κ → κ ≤ k + 1 → ∃ v ∈ Mv.L κ,
      ∃ φ : Mv.A κ →ₗ[PowerQuotientRing W0 (p : W0) κ] PowerQuotientRing W0 (p : W0) κ,
        φ v = 1 ∧ ∀ x ∈ Mv.L κ, Mv.ModelWordOperator κ f1w x = φ x • v)
    (x' : List (SiV X)) (hx'S : ∀ a ∈ x', a ∈ BackgroundLetterSet X) :
    ∃ lam : W0, IsUnit lam ∧ ∃ v ∈ Mv.L (k + 1),
      ∃ φ : Mv.A (k + 1) →ₗ[PowerQuotientRing W0 (p : W0) (k + 1)] PowerQuotientRing W0 (p : W0) (k + 1),
        φ v = 1 ∧ (∀ x ∈ Mv.L (k + 1), Mv.ModelWordOperator (k + 1) f1w x = φ x • v) ∧
        φ (Mv.ModelWordOperator (k + 1) x' v) = Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) lam := by
  obtain ⟨-, hT, -, hsm, hps, hst⟩ := hAx
  obtain ⟨⟨Lr, hLr, -, -, -, hkill, -⟩, -⟩ := hTg
  obtain ⟨v1, hv1, φ1, hφ1, hF1⟩ := hF 1 le_rfl (by omega)
  obtain ⟨v, hv, φ, hφ, hFk⟩ := hF (k + 1) (by omega) le_rfl
  have hne : φ1 (Mv.ModelWordOperator 1 x' v1) ≠ 0 := by
    intro h0
    have hzS : ∀ a ∈ (f1w ++ x') ++ (f1w ++ x'), a ∈ BackgroundLetterSet X := by
      intro a ha
      simp only [List.mem_append] at ha
      rcases ha with (h | h) | (h | h)
      · exact hf1S a h
      · exact hx'S a h
      · exact hf1S a h
      · exact hx'S a h
    obtain ⟨y, hy, hy0⟩ := hkill ((f1w ++ x') ++ (f1w ++ x')) (by simp [hwordNeNil]) hzS
    apply hy0
    have hyL := hLr hy
    simp only [TracePowerCommute.tw_append, Module.End.mul_apply]
    rw [hF1 y hyL, map_smul, map_smul, hF1 _ (TracePowerCommute.tw_L Mv hT 1 x' v1 hv1), h0]
    simp
  have hv1s : v1 ∈ StabOn (Mv.ModelWordOperator 1 f1w) (Mv.L 1) :=
    PsiStableImage.mem_stab _ _ v1 hv1 (by rw [hF1 v1 hv1, hφ1, one_smul])
  have hs := fun κ => (hst κ f1w hwordNeNil).2.1
  obtain ⟨z, hz, hzv⟩ := PsiStableImage.psi_surj Mv f1w hs k hv1s
  obtain ⟨y, hy, hyz⟩ := PsiStableImage.stab_img _ _ z hz
  rw [hFk y hy] at hyz
  obtain ⟨lam, hlam⟩ := Ideal.Quotient.mk_surjective (φ (Mv.ModelWordOperator (k + 1) x' v))
  have key : Mv.ModelWordOperator (k + 1) (x' ++ f1w) z =
      (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ (k + 1)}) lam : PowerQuotientRing W0 (p : W0) (k + 1)) • z := by
    rw [← hyz, TracePowerCommute.tw_append, Module.End.mul_apply, map_smul, map_smul,
      hFk _ (TracePowerCommute.tw_L Mv hT (k + 1) x' v hv), hlam, smul_smul, smul_smul, mul_comm]
  have hpz := congrArg (PsiStableImage.psi Mv k) key
  rw [PsiStableImage.psi_Tw Mv hps, hzv, PsiStableImage.psi_smul Mv hsm, hzv, TracePowerCommute.tw_append,
    Module.End.mul_apply, hF1 _ (TracePowerCommute.tw_L Mv hT 1 x' v1 hv1)] at hpz
  have h2 := congrArg φ1 hpz
  rw [map_smul, map_smul, hφ1, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
  refine ⟨lam, PadicUnitBallNorm.isUnit_of_mk_span_pow_one_ne_zero hW lam (by rw [← h2]; exact hne), v, hv, φ, hφ, hFk, hlam.symm⟩

end LambdaUnit
end G
end PadicSections
