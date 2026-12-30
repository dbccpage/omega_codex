import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.ClosedSupport

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenCellBlockCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.CellBlockDeterminant

variable {i l : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def BigCellFunction (Φ₁ : Mx i ℝ → ℂ) (Φ₂ : Mx l ℝ → ℂ) (A₁ A₂ : ℝ → ℂ) (ρ : (Fin l → Fin i → ℝ) → ℂ) (M : Mx (i + l) ℝ) : ℂ :=
  if (bD M).det = 0 then 0 else Φ₁ (sk M) * Φ₂ (bD M) * A₁ (sk M).det * A₂ (bD M).det * ρ (invBlockDMulBlockC M)

lemma theta (Φ₁ : Mx i ℝ → ℂ) (Φ₂ : Mx l ℝ → ℂ) (A₁ A₂ : ℝ → ℂ) (ρ : (Fin l → Fin i → ℝ) → ℂ) (hΦ₁ : ContDiffOn ℝ ω' Φ₁ {x | (of x).det ≠ 0})
    (hΦ₂ : ContDiffOn ℝ ω' Φ₂ {x | (of x).det ≠ 0})
    (h1 : ContDiffOn ℝ ω' A₁ {v | v ≠ 0}) (h2 : ContDiffOn ℝ ω' A₂ {v | v ≠ 0}) (hρ : ContDiff ℝ ω' ρ) (hc : HasCompactSupport ρ) :
    ContDiffOn ℝ ω' (BigCellFunction Φ₁ Φ₂ A₁ A₂ ρ) {M | (of M).det ≠ 0} := by
  intro p hp
  have hp' : (of p).det ≠ 0 := hp
  apply ContDiffAt.contDiffWithinAt
  by_cases hB : (bD p).det = 0
  · have hn : p ∉ {M : Mx (i + l) ℝ | ∃ v ∈ tsupport ρ, bC M = bD M * of v} := by
      rintro ⟨v, _, e⟩
      apply hp'
      rw [det_of p _ e, hB, mul_zero]
    have hev : BigCellFunction Φ₁ Φ₂ A₁ A₂ ρ =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(closedS _ hc).isOpen_compl.mem_nhds hn] with q hq
      unfold BigCellFunction
      by_cases hq0 : (bD q).det = 0
      · rw [if_pos hq0]
      · rw [if_neg hq0]
        have : ρ (invBlockDMulBlockC q) = 0 := by
          by_contra hne
          exact hq ⟨invBlockDMulBlockC q, subset_tsupport _ hne, bC_eq_bD_mul_vk q hq0⟩
        rw [this, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hs := sk_det p hp' hB
    have hF : ContDiffAt ℝ ω' (fun M : Mx (i + l) ℝ => Φ₁ (sk M) * Φ₂ (bD M) * A₁ (sk M).det * A₂ (bD M).det * ρ (invBlockDMulBlockC M)) p := by
      have d1 : ContDiffAt ℝ ω' (fun M : Mx (i + l) ℝ => Φ₁ (sk M)) p := by
        refine ContDiffAt.comp (g := Φ₁) (f := fun M : Mx (i + l) ℝ => ((fun a b => sk M a b) : Mx i ℝ)) p (hΦ₁.contDiffAt ((open_det' i).mem_nhds hs)) ?_
        exact contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => contDiffAt_sk_apply p hB a b
      have d2 : ContDiffAt ℝ ω' (fun M : Mx (i + l) ℝ => Φ₂ (bD M)) p := by
        refine ContDiffAt.comp (g := Φ₂) (f := fun M : Mx (i + l) ℝ => ((fun a b => bD M a b) : Mx l ℝ)) p (hΦ₂.contDiffAt ((open_det' l).mem_nhds hB)) ?_
        exact contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => (ent (i + l) _ _).contDiffAt
      have d3 : ContDiffAt ℝ ω' (fun M : Mx (i + l) ℝ => A₁ (sk M).det) p :=
        ContDiffAt.comp p (h1.contDiffAt (isOpen_ne.mem_nhds hs)) (contDiffAt_det_of_entries _ p (contDiffAt_sk_apply p hB))
      have d4 : ContDiffAt ℝ ω' (fun M : Mx (i + l) ℝ => A₂ (bD M).det) p :=
        ContDiffAt.comp p (h2.contDiffAt (isOpen_ne.mem_nhds hB)) (contDiffAt_det_bD p)
      have d5 : ContDiffAt ℝ ω' (fun M : Mx (i + l) ℝ => ρ (invBlockDMulBlockC M)) p := by
        refine ContDiffAt.comp (g := ρ) (f := fun M : Mx (i + l) ℝ => ((fun a b => invBlockDMulBlockC M a b) : Fin l → Fin i → ℝ)) p hρ.contDiffAt ?_
        exact contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => contDiffAt_vk_apply p hB a b
      exact (((d1.mul d2).mul d3).mul d4).mul d5
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun continuous_det_bottomRightBlock continuous_const).mem_nhds hB] with q hq
    have hq' : (bD q).det ≠ 0 := hq
    unfold BigCellFunction
    rw [if_neg hq']

lemma contDiffOn_mp_ne_zero (s : ℂ) : ContDiffOn ℝ ω' (fun x : ℝ => mp x s) {v | v ≠ 0} := by
  intro x hx
  have hx' : x ≠ 0 := hx
  apply ContDiffAt.contDiffWithinAt
  have e : (fun x : ℝ => mp x s) = fun x : ℝ => exp (s * ((Real.log x : ℝ) : ℂ)) := by
    funext y
    have d1 : dd ℝ = 1 := Module.finrank_self ℝ
    simp [mp, md, d1]
  rw [e]
  exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_log.mpr hx'))).cexp

section mul
variable (X Y : Matrix (Fin (i + l)) (Fin (i + l)) ℝ)
lemma bA_matrix_mul : bA (X * Y) = bA X * bA Y + bB X * bC Y := by
  ext a b; simp [bA, bB, bC, Matrix.mul_apply, Fin.sum_univ_add]
lemma topRightBlock_mul : bB (X * Y) = bA X * bB Y + bB X * bD Y := by
  ext a b; simp [bA, bB, bD, Matrix.mul_apply, Fin.sum_univ_add]
lemma bC_matrix_mul : bC (X * Y) = bC X * bA Y + bD X * bC Y := by
  ext a b; simp [bA, bD, bC, Matrix.mul_apply, Fin.sum_univ_add]
lemma bottomRightBlock_mul : bD (X * Y) = bC X * bB Y + bD X * bD Y := by
  ext a b; simp [bD, bB, bC, Matrix.mul_apply, Fin.sum_univ_add]
end mul

lemma bA_bl (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) : bA (bl a d).val = a.val := by ext x y; simp [bA, bl]
lemma bB_bl_eq_zero (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) : bB (bl a d).val = 0 := by ext x y; simp [bB, bl]
lemma bC_bl_eq_zero (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) : bC (bl a d).val = 0 := by ext x y; simp [bC, bl]
lemma bD_bl (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) : bD (bl a d).val = d.val := by ext x y; simp [bD, bl]
lemma hi_A (u : Fin i → Fin l → ℝ) : bA (hi u).val = 1 := by ext x y; simp [bA, hi]
lemma hi_C (u : Fin i → Fin l → ℝ) : bC (hi u).val = 0 := by ext x y; simp [bC, hi]
lemma hi_D (u : Fin i → Fin l → ℝ) : bD (hi u).val = 1 := by ext x y; simp [bD, hi]
lemma lo_A (v : Fin l → Fin i → ℝ) : bA (lo v).val = 1 := by ext x y; simp [bA, lo]
lemma lo_B (v : Fin l → Fin i → ℝ) : bB (lo v).val = 0 := by ext x y; simp [bB, lo]
lemma lo_C (v : Fin l → Fin i → ℝ) : bC (lo v).val = of v := by ext x y; simp [bC, lo]
lemma lo_D (v : Fin l → Fin i → ℝ) : bD (lo v).val = 1 := by ext x y; simp [bD, lo]

lemma real_gl_det_ne_zero {k : ℕ} (h : GL (Fin k) ℝ) : h.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero

lemma tr (P M : Matrix (Fin (i + l)) (Fin (i + l)) ℝ) (hC : bC P = 0) (hd : (bD P).det ≠ 0) (hD : (bD M).det ≠ 0) :
    bD (P * M) = bD P * bD M ∧ invBlockDMulBlockC (P * M) = invBlockDMulBlockC M ∧ sk (P * M) = bA P * sk M := by
  have e1 : bD (P * M) = bD P * bD M := by rw [bottomRightBlock_mul, hC, Matrix.zero_mul, zero_add]
  have e2 : invBlockDMulBlockC (P * M) = invBlockDMulBlockC M := by
    unfold invBlockDMulBlockC
    rw [e1, bC_matrix_mul, hC, Matrix.zero_mul, zero_add, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc _ (bD P), Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mul]
  refine ⟨e1, e2, ?_⟩
  unfold sk
  rw [e2, bA_matrix_mul, topRightBlock_mul, Matrix.add_mul, Matrix.mul_assoc (bB P), ← bC_eq_bD_mul_vk M hD, Matrix.mul_sub, Matrix.mul_assoc]
  abel

lemma val_cell (m₁ : GL (Fin i) ℝ) (m₂ : GL (Fin l) ℝ) (v : Fin l → Fin i → ℝ) :
    bD (bl m₁ m₂ * lo v).val = m₂.val ∧ invBlockDMulBlockC (bl m₁ m₂ * lo v).val = of v ∧ sk (bl m₁ m₂ * lo v).val = m₁.val := by
  have e1 : bD (bl m₁ m₂ * lo v).val = m₂.val := by rw [Units.val_mul, bottomRightBlock_mul, bC_bl_eq_zero, bD_bl, lo_D]; simp
  have e2 : invBlockDMulBlockC (bl m₁ m₂ * lo v).val = of v := by
    unfold invBlockDMulBlockC
    rw [e1, Units.val_mul, bC_matrix_mul, bC_bl_eq_zero, bD_bl, lo_C, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (real_gl_det_ne_zero m₂)), Matrix.one_mul]
  refine ⟨e1, e2, ?_⟩
  unfold sk
  rw [e2, Units.val_mul, bA_matrix_mul, topRightBlock_mul, bA_bl, bB_bl_eq_zero, lo_A, lo_B]; simp

end GeneralLinearForms.Proofs₂.OpenCellBlockCoordinates
