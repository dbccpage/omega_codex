import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.SuperdiagonalContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.TateIntegrals.AdditiveKernel

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.CellParametrisation GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.Proofs₂.CellBlockCoordinates GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

abbrev MM (𝕜 : Type) (m : ℕ) := Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜

def kap (x : Fin m → 𝕜) : Fin (m + 1) → 𝕜 := fun i => Fin.lastCases (motive := fun _ => 𝕜) 1 (fun j => -x j) i

lemma low_eq (M : MM 𝕜 m) (v : Fin (m + 1) → 𝕜) (a : Fin m) :
    (M.mulVec v) a.succ = ((LowerLeftBlock₅ M).mulVec (fun j => v j.castSucc)) a + ck M a * v (Fin.last m) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]; rfl

lemma K1 (M : MM 𝕜 m) (h : (LowerLeftBlock₅ M).det ≠ 0) (a : Fin m) : (M.mulVec (kap (xk M))) a.succ = 0 := by
  rw [low_eq]
  have e : (fun j : Fin m => kap (xk M) j.castSucc) = -xk M := by funext j; simp [kap]
  rw [e, Matrix.mulVec_neg, Bk_mulVec_xk_eq_ck M h]
  simp [kap]

lemma K3 (M : MM 𝕜 m) (h : (LowerLeftBlock₅ M).det ≠ 0) (v : Fin (m + 1) → 𝕜) (hv : ∀ a : Fin m, (M.mulVec v) a.succ = 0) :
    (fun j : Fin m => v j.castSucc) = (-v (Fin.last m)) • xk M := by
  have e : (LowerLeftBlock₅ M).mulVec (fun j => v j.castSucc) = (-v (Fin.last m)) • ck M := by
    funext a
    have := hv a
    rw [low_eq] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination this
  have hu : IsUnit (LowerLeftBlock₅ M).det := isUnit_iff_ne_zero.2 h
  have e2 := congrArg ((LowerLeftBlock₅ M)⁻¹).mulVec e
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.mulVec_smul] at e2
  exact e2

lemma K2 (g : GL (Fin (m + 1)) 𝕜) (v : Fin (m + 1) → 𝕜) (hv : ∀ a : Fin m, (g.val.mulVec v) a.succ = 0) (hl : v (Fin.last m) ≠ 0) :
    (LowerLeftBlock₅ g.val).det ≠ 0 := by
  have ginj : ∀ u : Fin (m + 1) → 𝕜, g.val.mulVec u = 0 → u = 0 := fun u hu => by
    have := congrArg (g⁻¹.val).mulVec hu
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  have hinj : Function.Injective (LowerLeftBlock₅ g.val).mulVec := by
    intro w1 w2 hw
    have hw0 : (LowerLeftBlock₅ g.val).mulVec (w1 - w2) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hw
    set w := w1 - w2 with hwd
    set w' : Fin (m + 1) → 𝕜 := fun i => Fin.lastCases (motive := fun _ => 𝕜) 0 w i with hw'
    have l1 : ∀ a : Fin m, (g.val.mulVec w') a.succ = 0 := fun a => by
      rw [low_eq]
      have e : (fun j : Fin m => w' j.castSucc) = w := by funext j; simp [hw']
      rw [e, hw0]; simp [hw']
    have hu := ginj ((g.val.mulVec v) 0 • w' - (g.val.mulVec w') 0 • v) (by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
      funext i
      refine Fin.cases ?_ (fun a => ?_) i
      · simp; ring
      · simp [l1 a, hv a])
    have h1 := congrFun hu (Fin.last m)
    have h2 : (g.val.mulVec w') 0 = 0 := by
      simp [hw'] at h1
      exact h1.resolve_right hl
    have h3 := ginj w' (by
      funext i
      refine Fin.cases ?_ (fun a => ?_) i
      · simpa using h2
      · simpa using l1 a)
    have h4 : w = 0 := by
      funext j
      have := congrFun h3 j.castSucc
      simpa [hw'] using this
    exact sub_eq_zero.1 h4
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)).ne_zero

lemma kap_ne (x : Fin m → 𝕜) : kap x ≠ 0 := fun e => by
  have := congrFun e (Fin.last m)
  simp [kap] at this

lemma T (a b γ : GL (Fin (m + 1)) 𝕜) (ha : (LowerLeftBlock₅ a.val).det ≠ 0) (hb : (LowerLeftBlock₅ b.val).det ≠ 0) (hx : xk a.val = xk b.val)
    (hbg : (LowerLeftBlock₅ (b * γ).val).det ≠ 0) : (LowerLeftBlock₅ (a * γ).val).det ≠ 0 ∧ xk (a * γ).val = xk (b * γ).val := by
  set v := γ⁻¹.val.mulVec (kap (xk a.val)) with hv
  have e : ∀ c : GL (Fin (m + 1)) 𝕜, (c * γ).val.mulVec v = c.val.mulVec (kap (xk a.val)) := fun c => by
    rw [hv, Matrix.mulVec_mulVec, ← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one]
  have va : ∀ i : Fin m, ((a * γ).val.mulVec v) i.succ = 0 := fun i => by rw [e]; exact K1 _ ha i
  have vb : ∀ i : Fin m, ((b * γ).val.mulVec v) i.succ = 0 := fun i => by rw [e, hx]; exact K1 _ hb i
  have k3 := K3 _ hbg v vb
  have v0 : v ≠ 0 := fun h0 => kap_ne (xk a.val) (by
    have := congrArg γ.val.mulVec h0
    rwa [hv, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
  have hl : v (Fin.last m) ≠ 0 := fun h0 => v0 (by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h0
    · have := congrFun k3 j
      simpa [h0] using this)
  have d := K2 (a * γ) v va hl
  refine ⟨d, ?_⟩
  have k3' := K3 _ d v va
  rw [k3] at k3'
  funext j
  have := congrFun k3' j
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact (mul_left_cancel₀ (neg_ne_zero.2 hl) this).symm

end GeneralLinearForms.Proofs₂.JacquetShalikaTransform
