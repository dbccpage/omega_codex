import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.PolynomialBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.OneParameterSubgroups
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.UnipotentCoordinates.RowDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.InnerIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetRestrictionProperties
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

variable {m : ℕ}

def r0 (G : GL (Fin (m + 1)) 𝕜 → ℂ) (h : GL (Fin m) 𝕜) : ℂ := G ((sg (m + 1))⁻¹ * up (Nat.le_succ m) h) * mp h.val.det (1 / 2)

theorem rsp_eq_r0_comp_mul_uc (F : GL (Fin (m + 1)) 𝕜 → ℂ) (x : Fin m → 𝕜) : lastColumnRestriction F x = r0 fun g => F (g * uc x) := by
  funext h
  simp only [lastColumnRestriction, r0, dlo]
  congr 2
  group

def em (x : Fin m → Fin m → 𝕜) : Fin (m + 1) → Fin (m + 1) → 𝕜 := fun a b =>
  Fin.lastCases (motive := fun _ => 𝕜) (Fin.lastCases (motive := fun _ => 𝕜) 1 (fun _ => 0) b) (fun a' => Fin.lastCases (motive := fun _ => 𝕜) 0 (fun b' => x a' b') b) a

theorem em_up (h : GL (Fin m) 𝕜) : (up (Nat.le_succ m) h).val = of (em h.val) := by
  ext a b
  induction a using Fin.lastCases with
  | last => induction b using Fin.lastCases with
    | last => simp [em, LastRowIntegrationFormula.upper_left_embedding_last_last]
    | cast b => simp [em, LastRowIntegrationFormula.up_lc]
  | cast a => induction b using Fin.lastCases with
    | last => simp [em, LastRowIntegrationFormula.up_cl]
    | cast b => simp [em, LastRowIntegrationFormula.up_cc]

theorem contDiff_blockEmbedding₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (em : (Fin m → Fin m → 𝕜) → _) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  induction a using Fin.lastCases with
  | last => simp only [em, Fin.lastCases_last]; exact contDiff_const
  | cast a => induction b using Fin.lastCases with
    | last => simp only [em, Fin.lastCases_last, Fin.lastCases_castSucc]; exact contDiff_const
    | cast b => simp only [em, Fin.lastCases_castSucc]; exact contDiff_apply_apply ℝ 𝕜 a b

theorem em_det (x : Fin m → Fin m → 𝕜) (hx : (of x).det ≠ 0) : (of (em x)).det ≠ 0 := by
  have hu : IsUnit (of x) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx)
  have := em_up hu.unit
  rw [IsUnit.unit_spec] at this
  have e : of (em x) = of (em (of x)) := rfl
  rw [e, ← this]
  exact CellBlockCoordinates.det_val_ne_zero₂ _

theorem smooth_comp_mul_upperBlock {G : GL (Fin (m + 1)) 𝕜 → ℂ} (hG : Sm G) (g₀ : GL (Fin (m + 1)) 𝕜) : Sm fun h : GL (Fin m) 𝕜 => G (g₀ * up (Nat.le_succ m) h) := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := hG (g₀ * up (Nat.le_succ m) g)
  refine ⟨fun x => Φ (em x), h1.comp contDiff_blockEmbedding₂.contDiffOn (fun x hx => em_det x hx), fun h => ?_⟩
  simp only [MonoidHom.id_apply] at h2 ⊢
  rw [map_mul, ← mul_assoc, h2, em_up]
  rfl

theorem smooth_modulusPow_det₂ (s : ℂ) : Sm fun h : GL (Fin m) 𝕜 => mp h.val.det s := by
  intro g
  obtain ⟨c1, -⟩ := JacquetCharacterSmoothness.main 𝕜 0 s
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin m → Fin m → 𝕜 => g.val.det * (of x).det :=
    contDiff_const.mul (contDiff_iff_contDiffAt.2 fun p => CellBlockDeterminant.contDiffAt_det_of_entries (fun q : Fin m → Fin m → 𝕜 => of q) p fun a b => (contDiff_apply_apply ℝ 𝕜 a b).contDiffAt)
  refine ⟨fun x => mp (g.val.det * (of x).det) s, ?_, fun h => ?_⟩
  · refine (c1.comp hd.contDiffOn (fun x hx => mul_ne_zero (CellBlockCoordinates.det_val_ne_zero₂ g) hx)).congr fun x hx => ?_
    have : g.val.det * (of x).det ≠ 0 := mul_ne_zero (CellBlockCoordinates.det_val_ne_zero₂ g) hx
    simp only [Function.comp, dif_neg this]
    simp [ArchimedeanWhittaker.ch]
  · simp only [MonoidHom.id_apply, Units.val_mul, Matrix.det_mul]
    rfl

theorem Sm_r0_of_Sm (k1 : St_k1) {G : GL (Fin (m + 1)) 𝕜 → ℂ} (hG : Sm G) : Sm (r0 G) :=
  (k1 𝕜 m _ _ (smooth_comp_mul_upperBlock hG _) (smooth_modulusPow_det₂ (1 / 2))).2.2.2.1

def lf (p : Fin m × Fin m × Bool) : Fin (m + 1) × Fin (m + 1) × Bool := (p.1.castSucc, p.2.1.castSucc, p.2.2)
def kp (𝕜 : Type) [RCLike 𝕜] (p : Fin m × Fin m × Bool) : ℂ := 1 / 2 * ((dd 𝕜 * RCLike.re (single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)).trace : ℝ) : ℂ)

theorem fld_r0 {G : GL (Fin (m + 1)) 𝕜 → ℂ} (hG : Sm G) (p : Fin m × Fin m × Bool) : fld p (r0 G) = r0 (kp 𝕜 p • G + fld (lf p) G) := by
  funext h
  set X : Matrix (Fin m) (Fin m) 𝕜 := single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1) with hX
  set Z : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := single p.1.castSucc p.2.1.castSucc (if p.2.2 then (RCLike.I : 𝕜) else 1) with hZ
  have hA : HasDerivAt (fun t : ℝ => G ((sg (m + 1))⁻¹ * up (Nat.le_succ m) (h * SmoothFunctionsOnGL.oneParameterExp X t))) (li Z G ((sg (m + 1))⁻¹ * up (Nat.le_succ m) h)) 0 := by
    have := CellWordDerivatives.curve SmoothOneParameterSubgroups.main hG ((sg (m + 1))⁻¹ * up (Nat.le_succ m) h) 1 (fun t => up (Nat.le_succ m) (SmoothFunctionsOnGL.oneParameterExp X t)) Z (by simp [SmoothFunctionsOnGL.oneParameterCurve_zero]) ?_
    · simpa [mul_assoc] using this
    · intro a b
      induction a using Fin.lastCases with
      | last =>
        have z : Z (Fin.last m) b = 0 := by rw [hZ, single_apply, if_neg]; rintro ⟨h1, -⟩; exact (Fin.castSucc_lt_last _).ne h1
        rw [z]
        induction b using Fin.lastCases with
        | last => simp only [LastRowIntegrationFormula.upper_left_embedding_last_last]; exact hasDerivAt_const _ _
        | cast b => simp only [LastRowIntegrationFormula.up_lc]; exact hasDerivAt_const _ _
      | cast a => induction b using Fin.lastCases with
        | last =>
          have z : Z a.castSucc (Fin.last m) = 0 := by rw [hZ, single_apply, if_neg]; rintro ⟨-, h1⟩; exact (Fin.castSucc_lt_last _).ne h1
          rw [z]; simp only [LastRowIntegrationFormula.up_cl]; exact hasDerivAt_const _ _
        | cast b =>
          have z : Z a.castSucc b.castSucc = X a b := by simp only [hZ, hX, single_apply, Fin.castSucc_inj]
          rw [z]; simp only [LastRowIntegrationFormula.up_cc]; exact SmoothFunctionsOnGL.exp_entry X a b
  have hB : HasDerivAt (fun t : ℝ => mp (h * SmoothFunctionsOnGL.oneParameterExp X t).val.det (1 / 2)) (mp h.val.det (1 / 2) * kp 𝕜 p) 0 := by
    have d := CellWordDerivatives.det_d (E := fun t : ℝ => (SmoothFunctionsOnGL.oneParameterExp X t).val) (A := X) (by simp [SmoothFunctionsOnGL.oneParameterCurve_zero]) (fun a b => SmoothFunctionsOnGL.exp_entry X a b)
    have := CellWordDerivatives.mp_d d (by simp [SmoothFunctionsOnGL.oneParameterCurve_zero]) (CellBlockCoordinates.det_val_ne_zero₂ h) (1 / 2)
    simp only [Units.val_mul, Matrix.det_mul]
    exact this
  have := (hA.mul hB).deriv
  show deriv (fun t : ℝ => r0 G (h * SmoothFunctionsOnGL.oneParameterExp X t)) 0 = _
  simp only [r0]
  rw [show (fun t : ℝ => G ((sg (m + 1))⁻¹ * up (Nat.le_succ m) (h * SmoothFunctionsOnGL.oneParameterExp X t)) * mp (h * SmoothFunctionsOnGL.oneParameterExp X t).val.det (1 / 2)) =
    (fun t : ℝ => G ((sg (m + 1))⁻¹ * up (Nat.le_succ m) (h * SmoothFunctionsOnGL.oneParameterExp X t))) * (fun t : ℝ => mp (h * SmoothFunctionsOnGL.oneParameterExp X t).val.det (1 / 2)) from rfl, this]
  simp only [SmoothFunctionsOnGL.oneParameterCurve_zero, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have : fld (lf p) G = li Z G := rfl
  rw [this]
  ring

end GeneralLinearForms.Proofs₂.JacquetRestrictionProperties
