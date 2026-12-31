import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.ExponentLoweringOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.LieDerivativeTranslation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIteratedShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem smooth_smul_of_smooth {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (c : ℂ) : Sm (c • f) := by
  have := smooth_smul_add₃ hf smooth_zero_function₂ c
  rwa [add_zero] at this

theorem holomorphicDeriv_eq_lieDeriv_single (a b : Fin n) (f : GL (Fin n) 𝕜 → ℂ) :
    dH a b f = ((Module.finrank ℝ 𝕜 : ℂ))⁻¹ • ((-I) • li (single a b RCLike.I) f + li (single a b 1) f) := by
  funext g
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  show (li (single a b 1) f g - I * li (single a b RCLike.I) f g) / (Module.finrank ℝ 𝕜 : ℂ) = _
  rw [div_eq_inv_mul]; ring

theorem smooth_holomorphicDeriv_of_smooth {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (a b : Fin n) : Sm (dH a b f) := by
  rw [holomorphicDeriv_eq_lieDeriv_single]; exact smooth_smul_of_smooth (smooth_smul_add₃ (Sm_li_of_Sm hf _) (Sm_li_of_Sm hf _) _) _

theorem dH_smul_add {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (c : ℂ) (a b : Fin n) : dH a b (c • f + f') = c • dH a b f + dH a b f' := by
  rw [holomorphicDeriv_eq_lieDeriv_single, holomorphicDeriv_eq_lieDeriv_single, holomorphicDeriv_eq_lieDeriv_single, lieDeriv_smul_add hf hf', lieDeriv_smul_add hf hf']
  funext g
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem holomorphicFieldWord_cons (q : Fin n × Fin n) (w : List (Fin n × Fin n)) (f : GL (Fin n) 𝕜 → ℂ) : holomorphicFieldWord (q :: w) f = dH q.1 q.2 (holomorphicFieldWord w f) := rfl

theorem Sm_wdh_of_Sm {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (w : List (Fin n × Fin n)) : Sm (holomorphicFieldWord w f) := by
  induction w with
  | nil => exact hf
  | cons q w ih => exact smooth_holomorphicDeriv_of_smooth ih _ _

theorem holomorphicFieldWord_smul_add {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (c : ℂ) (w : List (Fin n × Fin n)) : holomorphicFieldWord w (c • f + f') = c • holomorphicFieldWord w f + holomorphicFieldWord w f' := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rw [holomorphicFieldWord_cons, ih, holomorphicFieldWord_cons, holomorphicFieldWord_cons]
    exact dH_smul_add (Sm_wdh_of_Sm hf w) (Sm_wdh_of_Sm hf' w) c _ _

variable {ι : Type} [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ)

theorem Sm_ub_mul_of_Sm (vE : PartitionOfUnityLeibnizRule) {f : GL (Fin (n + 1)) 𝕜 → ℂ} (hf : Sm f) (j : Fin (n + 1)) : Sm (fun g => ub j g * f g) :=
  smooth_mul_of_smooth ((vE 𝕜 n f hf).1 j).2 hf

theorem shiftOperator_smul_add (vE : PartitionOfUnityLeibnizRule) {f f' : GL (Fin (n + 1)) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') (a κ : ℂ) :
    PolynomialDifferentialOperatorSum w k p κ (a • f + f') = a • PolynomialDifferentialOperatorSum w k p κ f + PolynomialDifferentialOperatorSum w k p κ f' := by
  unfold PolynomialDifferentialOperatorSum
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun g => ub (k i) g * (a • f + f') g) = a • (fun g => ub (k i) g * f g) + fun g => ub (k i) g * f' g := by
    funext g; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [e, holomorphicFieldWord_smul_add (Sm_ub_mul_of_Sm vE hf _) (Sm_ub_mul_of_Sm vE hf' _), smul_add, smul_comm]

theorem Sit_succ (L : List CharacterEntry) (A : ℕ) (f : GL (Fin (n + 1)) 𝕜 → ℂ) :
    LoweringIterate w k p L (A + 1) f = PolynomialDifferentialOperatorSum w k p (kap 𝕜 n (sh1 L n (-((A + 1 : ℕ) : ℤ) • tau 𝕜))) (LoweringIterate w k p L A f) := rfl

theorem mem (lst : ExponentListShiftRules) {γ : ℂ} (hS : IsExponentLoweringOperator γ w k p 𝕜) (L : List CharacterEntry) (A : ℕ) {f : GL (Fin (n + 1)) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) :
    LoweringIterate w k p L A f ∈ NormalisedPrincipalSeries (sh1 L n (-(A : ℤ) • tau 𝕜)) := by
  induction A with
  | zero =>
    have l1 := lst n L 0 0 (-((0 : ℕ) : ℤ) • tau 𝕜) 0
    rw [(lst (n + 1) L 0 0 0 0).2.2.2.2.2.2 𝕜 (sh1 L n (-((0 : ℕ) : ℤ) • tau 𝕜)) fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact l1.2.2.2.2.1 i h
      · rw [l1.2.2.2.1]; simp]
    exact hf
  | succ A ih =>
    have h := (hS (sh1 L n (-(A : ℤ) • tau 𝕜)) 0 0 (fun _ _ => rfl) (fun _ _ _ _ _ => by simp) _ ih).1
    have e : sh1 (sh1 L n (-(A : ℤ) • tau 𝕜)) n (-tau 𝕜) = sh1 L n (-((A + 1 : ℕ) : ℤ) • tau 𝕜) := by
      rw [(lst n L 0 0 (-(A : ℤ) • tau 𝕜) (-tau 𝕜)).2.2.2.2.2.1]
      congr 1
      push_cast
      rw [neg_add, add_smul, neg_smul, neg_smul, one_smul]
    rw [e] at h
    exact h

theorem lin (vE : PartitionOfUnityLeibnizRule) (lst : ExponentListShiftRules) {γ : ℂ} (hS : IsExponentLoweringOperator γ w k p 𝕜) (L : List CharacterEntry) (A : ℕ) {f f' : GL (Fin (n + 1)) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries L) (hf' : f' ∈ NormalisedPrincipalSeries L) (a : ℂ) :
    LoweringIterate w k p L A (a • f + f') = a • LoweringIterate w k p L A f + LoweringIterate w k p L A f' := by
  induction A with
  | zero => rfl
  | succ A ih =>
    rw [Sit_succ, ih, Sit_succ, Sit_succ]
    exact shiftOperator_smul_add w k p vE (mem w k p lst hS L A hf).1 (mem w k p lst hS L A hf').1 a _

end GeneralLinearForms.Proofs₂.JacquetIteratedShift
