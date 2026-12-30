import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.RowVectorFields
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinTransform.ReciprocalGamma
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.ConjugateCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EntireQuotient

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}
open GeneralLinearForms.Proofs₂.MellinContinuation

def pq (p : Multiset ℂ) (w : ℂ) : ℂ := (p.map (w + ·)).prod

theorem differentiable_multisetFunction (p : Multiset ℂ) : Differentiable ℂ (pq p) := by
  unfold pq
  induction p using Multiset.induction_on with
  | empty => simp
  | cons a p ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (differentiable_id.add_const a).mul ih

def pa (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (p : Multiset ℂ) (i : ℤ) (s : ℂ) : ℂ := pq p (rA 𝕜 (i, s) + (l : ℂ) / 2)
def pb (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (p p' : Multiset ℂ) (i : ℤ) (s : ℂ) : ℂ :=
  if dd 𝕜 = 1 then pq p (rA 𝕜 (i, s) + (l : ℂ) / 2) else pq p' (rB 𝕜 (i, s) + (l : ℂ) / 2)

theorem differentiable_firstShiftFactor (l : ℕ) (p : Multiset ℂ) (i : ℤ) : Differentiable ℂ (pa 𝕜 l p i) := by
  unfold pa rA
  exact (differentiable_multisetFunction p).comp (f := fun s : ℂ => s + ((dd 𝕜 : ℂ) - 1) * (i : ℂ) / 2 + (l : ℂ) / 2) (by fun_prop)

theorem differentiable_secondShiftFactor (l : ℕ) (p p' : Multiset ℂ) (i : ℤ) : Differentiable ℂ (pb 𝕜 l p p' i) := by
  unfold pb rA rB
  split_ifs
  · exact (differentiable_multisetFunction p).comp (f := fun s : ℂ => s + ((dd 𝕜 : ℂ) - 1) * (i : ℂ) / 2 + (l : ℂ) / 2) (by fun_prop)
  · exact (differentiable_multisetFunction p').comp (f := fun s : ℂ => s - ((dd 𝕜 : ℂ) - 1) * (i : ℂ) / 2 + (l : ℂ) / 2) (by fun_prop)

theorem Gf_eq_pa_mul_Gf (l : ℕ) (p p' : Multiset ℂ) (i : ℤ) (s : ℂ) :
    ReciprocalGammaProduct 𝕜 l p p' (i, s) = pa 𝕜 l p i s * ReciprocalGammaProduct 𝕜 l p p' (i + 1, s + 1 / (dd 𝕜 : ℂ)) := Gf_eq_prod_mul_Gf_add_e1 𝕜 l p p' (i, s)

theorem Gf_eq_pb_mul_Gf (l : ℕ) (p p' : Multiset ℂ) (i : ℤ) (s : ℂ) :
    ReciprocalGammaProduct 𝕜 l p p' (i, s) = pb 𝕜 l p p' i s * ReciprocalGammaProduct 𝕜 l p p' (i - 1, s + 1 / (dd 𝕜 : ℂ)) := by
  rw [reciprocalGammaFactor_eq, reciprocalGammaFactor_eq, pb]
  rcases realDim_eq_one_or_two 𝕜 with h | h
  · have ea : rA 𝕜 (i - 1, s + 1 / (dd 𝕜 : ℂ)) = rA 𝕜 (i, s) + 1 := by simp [rA, h]
    simp only [if_pos h, mul_one]
    rw [gp_eq_prod_mul_gp_add_one, ea, add_right_comm _ 1]
    rfl
  · have ea : rA 𝕜 (i - 1, s + 1 / (dd 𝕜 : ℂ)) = rA 𝕜 (i, s) := by simp [rA, h]; ring
    have eb : rB 𝕜 (i - 1, s + 1 / (dd 𝕜 : ℂ)) = rB 𝕜 (i, s) + 1 := by simp [rB, h]; ring
    have h1 : ¬ dd 𝕜 = 1 := by omega
    simp only [h1, if_false]
    rw [ea, eb, gp_eq_prod_mul_gp_add_one p', add_right_comm _ 1]
    unfold pq
    ring

theorem re_I (t : 𝕜) : (RCLike.re (t * RCLike.I) : ℝ) = - RCLike.im t := by
  rw [RCLike.mul_re, RCLike.I_re, mul_zero, zero_sub, RCLike.I_im]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [MeasurableSpace 𝕜] (μ : Measure 𝕜)

theorem Me_eq_Me_add_of_eq_ch_mul (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (v w : X) (e ξ : CharacterEntry)
    (h : ∀ t : 𝕜ˣ, ℓ (R (a1 t) w) = ch e t * ℓ (R (a1 t) v)) : DiagonalMellinTransform μ R ℓ z w ξ = DiagonalMellinTransform μ R ℓ z v (ξ + e) := by
  unfold DiagonalMellinTransform
  congr 1
  funext t
  rw [(hch 𝕜).2.2.2.2.1 ξ e t]
  unfold TwistedWhittakerCoefficient
  rw [h t]
  ring

theorem H_shift (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ)
    (p p' : Multiset ℂ) (σ₀ : ℝ) (H : ℤ → 𝒱 →ₗ[ℂ] (ℂ → ℂ)) (hH : IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H) (i k : ℤ) (P : ℂ → ℂ) (hP : Differentiable ℂ P)
    (hG : ∀ s, ReciprocalGammaProduct 𝕜 l p p' (i, s) = P s * ReciprocalGammaProduct 𝕜 l p p' (i + k, s + 1 / (dd 𝕜 : ℂ))) (v w : 𝒱)
    (h : ∀ t : 𝕜ˣ, ℓ (R (a1 t) w.val) = ch (k, 1 / (dd 𝕜 : ℂ)) t * ℓ (R (a1 t) v.val)) (s : ℂ) :
    H i w s = P s * H (i + k) v (s + 1 / (dd 𝕜 : ℂ)) := by
  have hd : (0 : ℝ) < 1 / (dd 𝕜 : ℝ) := by
    have : 0 < dd 𝕜 := by rcases realDim_eq_one_or_two 𝕜 with h | h <;> omega
    positivity
  have key := ParameterGodementJacquet.id_right (f := H i w) (g := fun s => P s * H (i + k) v (s + 1 / (dd 𝕜 : ℂ))) (hH.en i w)
    (hP.mul ((hH.en (i + k) v).comp (differentiable_id.add_const _))) σ₀ (fun s hs => by
      have hs' : σ₀ < (s + 1 / (dd 𝕜 : ℂ)).re := by
        have : (1 / (dd 𝕜 : ℂ)).re = 1 / (dd 𝕜 : ℝ) := by
          rw [show (1 / (dd 𝕜 : ℂ)) = ((1 / (dd 𝕜 : ℝ) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
        rw [add_re, this]; linarith
      show _ = P s * H (i + k) v (s + 1 / (dd 𝕜 : ℂ))
      rw [(hH.eq i w s hs).2, (hH.eq (i + k) v _ hs').2, Me_eq_Me_add_of_eq_ch_mul μ hch R ℓ z v.val w.val _ _ h, hG s]
      show DiagonalMellinTransform μ R ℓ z v.val (i + k, s + 1 / (dd 𝕜 : ℂ)) * _ = _
      ring)
  exact congrFun key s

end GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance
