import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.EqualRankContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairIntegralEqualRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.L_c69

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def Lop (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k n) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n :=
  (ContinuousLinearMap.mul ℂ (AdelicBoundedContinuous k n) (φ' * boundedCharacterDet n χ hχ)).comp T

theorem Lop_apply (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k n) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) (w : AdelicBoundedContinuous k n) (g : G k n) :
    Lop T φ' χ hχ w g = T w g * (φ' g * χ (GeneralLinearGroup.det g)) := by
  show (φ' g * χ (GeneralLinearGroup.det g)) * T w g = _
  ring

theorem Lop_norm (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k n) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) (hT : ‖T‖ ≤ 1) :
    ‖Lop T φ' χ hχ‖ ≤ ‖φ'‖ := by
  calc ‖Lop T φ' χ hχ‖ ≤ ‖ContinuousLinearMap.mul ℂ (AdelicBoundedContinuous k n) (φ' * boundedCharacterDet n χ hχ)‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖φ' * boundedCharacterDet n χ hχ‖ * 1 := mul_le_mul (ContinuousLinearMap.opNorm_mul_apply_le _ _ _) hT (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖φ'‖ * ‖boundedCharacterDet n χ hχ‖ * 1 := by gcongr; exact norm_mul_le _ _
    _ ≤ ‖φ'‖ * 1 * 1 := by gcongr; exact norm_boundedCharacterDet_le_one χ hχ
    _ = _ := by ring

theorem Lop_inv (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k n) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) (w : AdelicBoundedContinuous k n) (hw : IsInvariantRationalUnipotentFromRow n (T w))
    (hφ' : IsInvariantRationalUnipotentFromRow n φ') : IsInvariantRationalUnipotentFromRow n (Lop T φ' χ hχ w) := by
  intro γ g hγ
  rw [Lop_apply, Lop_apply, hw γ g hγ, hφ' γ g hγ, chi_rat hχ]

theorem Lop_cen (hm : St_mat) (T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k n) (χ : (Ad k)ˣ →* ℂ) (hχ : IsChar χ) (w : AdelicBoundedContinuous k n)
    (η η' : (Ad k)ˣ →* ℂ) (hw : ∀ z g, T w (blockScalarDiagonal n z * g) = η z * T w g) (hφ' : ∀ z g, φ' (blockScalarDiagonal n z * g) = η' z * φ' g)
    (z : (Ad k)ˣ) (hz : χ z = 1) (g : G k n) : Lop T φ' χ hχ w (blockScalarDiagonal n z * g) = η z * η' z * Lop T φ' χ hχ w g := by
  rw [Lop_apply, Lop_apply, hw, hφ', character_det_scalar_mul hm, hz, one_pow, one_mul]; ring

theorem base_neg [AdeleTopologyProperties k] {D : (Ad k)ˣ} {S : Set (Pl k)} {t : Fin n → (Ad k)ˣ} (h : Base 1 D S t) : Base (-1) D S t := by
  intro i
  refine ⟨(h i).1, (h i).2.1, fun hi v hv => ?_⟩
  rw [← (h i).2.2 hi v hv]
  simp

theorem in_mono [AdeleTopologyProperties k] {η : (Ad k)ˣ →* ℂ} {S S' : Set (Pl k)} {a : Sys k} {φ : G k n → ℂ} (h : In η S a φ) (hS : S ⊆ S') : In η S' a φ :=
  ⟨h.1, h.2.1, fun v hv => h.2.2 v fun hv' => hv (hS hv')⟩

theorem norm_localPart_le_of_fit {X : Dat k k} {D M₁ M : (Ad k)ˣ} {r : ℕ} {S : Finset (Pl k)} (h : Fit X D M₁ r S M) (v : Pl k) :
    ‖pv v M.val‖ ≤ ‖pv v M₁.val‖ := by
  have h1 := h.le v
  have e : M.val = (M * M₁⁻¹).val * M₁.val := by rw [← Units.val_mul]; simp
  rw [e, map_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

end GeneralLinearForms.Proofs₂.PairIntegralEqualRank
