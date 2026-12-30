import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.FormalWords

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformRecursion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop} (hR : SmoothVectorSpace R 𝒱 𝔑)

include hR in
theorem derivedWord_mem {v : X} (hv : v ∈ 𝒱) (w : List (WordLetter n)) : vectorWordDerivative R w v ∈ 𝒱 := by
  induction w with
  | nil => exact hv
  | cons p w ih => exact hR.fl _ ih p

include hR in
theorem ev_mem {v : X} (hv : v ∈ 𝒱) (a : FormalWordCombination n) : EvalFormalCombination (fun w => vectorWordDerivative R w v) a ∈ 𝒱 := by
  induction a with
  | nil => exact 𝒱.zero_mem
  | cons x a ih => rw [ev_cons]; exact 𝒱.add_mem (𝒱.smul_mem _ (derivedWord_mem hR hv _)) ih

theorem derivedAction_zero (p : WordLetter n) : vectorDerivative R p (0 : X) = 0 := by simp [vectorDerivative]

include hR in
theorem dR_Ev_eq_Ev_cons {v : X} (hv : v ∈ 𝒱) (p : WordLetter n) (a : FormalWordCombination n) : vectorDerivative R p (EvalFormalCombination (fun w => vectorWordDerivative R w v) a) = EvalFormalCombination (fun w => vectorWordDerivative R (p :: w) v) a := by
  induction a with
  | nil => exact derivedAction_zero p
  | cons x a ih => rw [ev_cons, ev_cons, hR.dl _ (derivedWord_mem hR hv _) _ (ev_mem hR hv a), ih]; rfl

theorem whittakerFunction_smul_add_apply (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (a : ℂ) (v v' : X) (g : GL (Fin n) 𝕜) :
    TwistedWhittakerCoefficient R ℓ z (a • v + v') g = a * TwistedWhittakerCoefficient R ℓ z v g + TwistedWhittakerCoefficient R ℓ z v' g := by
  simp only [TwistedWhittakerCoefficient, map_add, map_smul, smul_eq_mul]; ring

theorem Wv_zero_vector (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (g : GL (Fin n) 𝕜) : TwistedWhittakerCoefficient R ℓ z 0 g = 0 := by simp [TwistedWhittakerCoefficient]

theorem Wv_sum_smul {ι : Type} (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (S : Finset ι) (q : ι → ℂ) (v : ι → X) (g : GL (Fin n) 𝕜) :
    TwistedWhittakerCoefficient R ℓ z (∑ w ∈ S, q w • v w) g = ∑ w ∈ S, q w * TwistedWhittakerCoefficient R ℓ z (v w) g := by
  induction S using Finset.induction_on with
  | empty => simp [Wv_zero_vector]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, whittakerFunction_smul_add_apply, ih]

variable {ℓ : X →ₗ[ℂ] ℂ} {z : ℂ}
  (hf : ∀ v ∈ 𝒱, ∀ p g, fld p (TwistedWhittakerCoefficient R ℓ z v) g = TwistedWhittakerCoefficient R ℓ z (vectorDerivative R p v) g + (if p.1 = p.2.1 ∧ p.2.2 = false then z * dd 𝕜 else 0) * TwistedWhittakerCoefficient R ℓ z v g)

include hR hf in
theorem wdk_Wv_eq_Wv_Ev_ex {v : X} (hv : v ∈ 𝒱) (w : List (WordLetter n)) : wordDerivative w (TwistedWhittakerCoefficient R ℓ z v) = TwistedWhittakerCoefficient R ℓ z (EvalFormalCombination (fun w => vectorWordDerivative R w v) (ex (dd 𝕜) z w)) := by
  induction w with
  | nil =>
    have : EvalFormalCombination (fun w => vectorWordDerivative R w v) (ex (dd 𝕜) z ([] : List (WordLetter n))) = v := by simp [ex, EvalFormalCombination, vectorWordDerivative]
    rw [this]; rfl
  | cons p w ih =>
    have e : wordDerivative (p :: w) (TwistedWhittakerCoefficient R ℓ z v) = fld p (wordDerivative w (TwistedWhittakerCoefficient R ℓ z v)) := rfl
    rw [e, ih]
    funext g
    rw [hf _ (ev_mem hR hv _) p g]
    have e2 : EvalFormalCombination (fun w => vectorWordDerivative R w v) (ex (dd 𝕜) z (p :: w)) =
        cz (dd 𝕜) z p • EvalFormalCombination (fun w => vectorWordDerivative R w v) (ex (dd 𝕜) z w) + vectorDerivative R p (EvalFormalCombination (fun w => vectorWordDerivative R w v) (ex (dd 𝕜) z w)) := by
      show EvalFormalCombination _ (pre p _ ++ sc _ _) = _
      rw [ev_app, ev_sc, ev_pre, dR_Ev_eq_Ev_cons hR hv, add_comm]
    rw [e2, whittakerFunction_smul_add_apply, add_comm]
    rfl

include hR hf in
theorem sum_wordDeriv_whittaker_eq_combination {v : X} (hv : v ∈ 𝒱) (S : Finset (List (WordLetter n))) (q : List (WordLetter n) → ℂ) (g : GL (Fin n) 𝕜) :
    ∑ w ∈ S, q w * wordDerivative w (TwistedWhittakerCoefficient R ℓ z v) g = TwistedWhittakerCoefficient R ℓ z (EvalFormalCombination (fun w => vectorWordDerivative R w v) (wordCombination₂ (dd 𝕜) z S q)) g := by
  rw [eval_wordCombination, Wv_sum_smul]
  exact Finset.sum_congr rfl fun w _ => by rw [wdk_Wv_eq_Wv_Ev_ex hR hf hv]

theorem wordCombinationVector_eq_eval (v : X) (a : FormalWordCombination n) (S : Finset (List (WordLetter n))) (h : wordSupport a ⊆ S) : Wcv R S (cf a) v = EvalFormalCombination (fun w => vectorWordDerivative R w v) a :=
  (ev_fin _ a S h).symm

end GeneralLinearForms.Proofs₂.MellinTransformRecursion
