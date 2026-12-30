import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.LocalFactorsIndependent
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedShift
variable {x : LF} {n : ℕ}

theorem tw_inv (V : WD x n) (c : ℂ) : (ArtinGaloisProofs.e_l1c.tw V c).inv = V.inv := by
  unfold WD.inv
  refine iInf_congr fun w => iInf_congr fun hw => ?_
  rw [ArtinGaloisProofs.e_l1c.tw_ρ]; simp [nrm, hw]

theorem twist_inertiaMonodromyInvariants (V : WD x n) (c : ℂ) : (ArtinGaloisProofs.e_l1c.tw V c).inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy := by
  unfold WD.inertiaInvariantsKerMonodromy; rw [tw_inv, ArtinGaloisProofs.e_l1c.tw_N]

theorem q_shift (V : WD x n) (c s : ℂ) {Φ : x.W} (h : deg Φ = -1) :
    (x.q : ℂ) ^ (-s) • (ArtinGaloisProofs.e_l1c.tw V c).ρ Φ = (x.q : ℂ) ^ (-(s + c)) • V.ρ Φ := by
  rw [ArtinGaloisProofs.e_l1c.tw_ρ, smul_smul, neg_add, Complex.cpow_add _ _ (ArtinGaloisProofs.e_l1c.q_ne_zero x)]
  simp [nrm, h]

theorem linv_tw_eq_linv_add (V : WD x n) (c s : ℂ) {Φ : x.W} (h : deg Φ = -1) :
    (ArtinGaloisProofs.e_l1c.tw V c).WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ (s + c) := by
  simp only [WD.WeilDeligneLFactorInv, twist_inertiaMonodromyInvariants, q_shift V c s h]

theorem eps_tw (ε : EpsilonFactorFunction) (V : WD x n) (ψ : AddChar x.K Circle) (c s : ℂ) {Φ : x.W} (h : deg Φ = -1) :
    (ArtinGaloisProofs.e_l1c.tw V c).eps ε Φ ψ s = V.eps ε Φ ψ (s + c) := by
  have e : (ArtinGaloisProofs.e_l1c.tw V c).tr * nrm s = V.tr * nrm (s + c) := by
    funext w
    simp only [Pi.mul_apply, ArtinGaloisProofs.e_l1c.tw_tr, ArtinGaloisProofs.e_l1c.nrm_add]
    ring
  simp only [WD.eps, e, tw_inv, twist_inertiaMonodromyInvariants, neg_smul, q_shift V c s h]

theorem dual_unique {V U U' : WD x n} (h : V.IsDual U) (h' : V.IsDual U') : U.Iso U' := by
  obtain ⟨B, bN, bρ⟩ := h
  obtain ⟨B', bN', bρ'⟩ := h'
  have k : ∀ (C : GL (Fin n) ℂ) (A : WD x n), (∀ w, (V.ρ w)ᵀ * C.val * A.ρ w = C.val) →
      ∀ w, C.val * A.ρ w = (V.ρ w⁻¹)ᵀ * C.val := fun C A hA w => by
    conv_rhs => rw [← hA w]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one, one_mul]
  refine ⟨B'⁻¹ * B, ?_, fun w => ?_⟩
  · refine B'.isUnit.mul_left_cancel ?_
    have e : B'.val * U'.N = -(V.Nᵀ * B'.val) := by rw [bN', neg_neg]
    rw [Units.val_mul, ← mul_assoc B'.val U'.N, e, neg_mul, mul_assoc V.Nᵀ, Units.mul_inv_cancel_left, bN, neg_neg,
      mul_assoc B'⁻¹.val, Units.mul_inv_cancel_left]
  · refine B'.isUnit.mul_left_cancel ?_
    rw [Units.val_mul, ← mul_assoc, k B' U' bρ' w, mul_assoc, Units.mul_inv_cancel_left, ← k B U bρ w,
      mul_assoc, Units.mul_inv_cancel_left]

theorem dual_iso {V V' U : WD x n} (hi : V'.Iso V) (h : V.IsDual U) : V'.IsDual U := by
  obtain ⟨X, xN, xρ⟩ := hi
  obtain ⟨B, bN, bρ⟩ := h
  let XT : GL (Fin n) ℂ := ⟨X.valᵀ, (X⁻¹).valᵀ, by rw [← transpose_mul, Units.inv_mul, transpose_one],
    by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩
  refine ⟨XT * B, ?_, fun w => ?_⟩
  · show V'.Nᵀ * (X.valᵀ * B.val) = -(X.valᵀ * B.val * U.N)
    rw [← mul_assoc, ← transpose_mul, ← xN, transpose_mul, mul_assoc, bN, mul_neg, mul_assoc]
  · show (V'.ρ w)ᵀ * (X.valᵀ * B.val) * U.ρ w = X.valᵀ * B.val
    rw [← mul_assoc, ← transpose_mul, ← xρ, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc _ B.val, bρ]

theorem shift {V V' U W : WD x n} {c : ℂ} (hi : (ArtinGaloisProofs.e_l1c.tw V' c).Iso V) (hU : V.IsDual U) (hW : V'.IsDual W)
    {Φ : x.W} (h : deg Φ = -1) (ε : EpsilonFactorFunction) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = V'.WeilDeligneLFactorInv Φ (s + c) ∧ V.eps ε Φ ψ s = V'.eps ε Φ ψ (s + c) ∧ U.WeilDeligneLFactorInv Φ (1 - s) = W.WeilDeligneLFactorInv Φ (1 - (s + c)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← (ArtinGaloisProofs.LEpsilonFactorComparison₂.iso_facts hi Φ).1 s, linv_tw_eq_linv_add V' c s h]
  · rw [← (ArtinGaloisProofs.LEpsilonFactorComparison₂.iso_facts hi Φ).2, eps_tw ε V' ψ c s h]
  · have i := dual_unique (ArtinGaloisProofs.e_l1c.tw_dual hW c) (dual_iso hi hU)
    rw [← (ArtinGaloisProofs.LEpsilonFactorComparison₂.iso_facts i Φ).1, linv_tw_eq_linv_add W (-c) (1 - s) h]
    ring_nf

theorem dual_ex (V : WD x n) : ∃ U, V.IsDual U := ArtinGaloisProofs.LocalParameterResInd.dual_ex V

end ArtinGaloisProofs.WeilDeligneUnramifiedShift
