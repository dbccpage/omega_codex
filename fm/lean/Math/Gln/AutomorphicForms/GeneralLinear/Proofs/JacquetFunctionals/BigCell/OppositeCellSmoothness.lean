import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellBlockDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def LowerLeftBlock₅ (M : Mx (m + 1) 𝕜) : Matrix (Fin m) (Fin m) 𝕜 := of fun a b => M a.succ b.castSucc
def ck (M : Mx (m + 1) 𝕜) : Fin m → 𝕜 := fun a => M a.succ (Fin.last m)
def xk (M : Mx (m + 1) 𝕜) : Fin m → 𝕜 := ((LowerLeftBlock₅ M)⁻¹).mulVec (ck M)
def ak (M : Mx (m + 1) 𝕜) : 𝕜 := M 0 (Fin.last m) - ∑ b, M 0 b.castSucc * xk M b

lemma contDiffAt_det_of_entries {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} (M : P → Matrix (Fin k) (Fin k) 𝕜) (p₀ : P) (h : ∀ a b, ContDiffAt ℝ ω' (fun p => M p a b) p₀) :
    ContDiffAt ℝ ω' (fun p => (M p).det) p₀ := by
  simp only [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ => ?_
  refine ContDiffAt.const_smul _ ?_
  exact contDiffAt_prod fun i _ => h (σ i) i

lemma ent (k : ℕ) (a b : Fin k) : ContDiff ℝ ω' (fun q : Mx k 𝕜 => q a b) := contDiff_apply_apply ℝ 𝕜 a b

lemma contDiffAt_det_Bk (p : Mx (m + 1) 𝕜) : ContDiffAt ℝ ω' (fun q : Mx (m + 1) 𝕜 => (LowerLeftBlock₅ q).det) p :=
  contDiffAt_det_of_entries _ p fun a b => (ent (m + 1) a.succ b.castSucc).contDiffAt

lemma Bk_mulVec_xk_eq_ck (M : Mx (m + 1) 𝕜) (h : (LowerLeftBlock₅ M).det ≠ 0) : (LowerLeftBlock₅ M).mulVec (xk M) = ck M := by
  unfold xk
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

lemma contDiffAt_xk_of_det_ne_zero (p : Mx (m + 1) 𝕜) (h : (LowerLeftBlock₅ p).det ≠ 0) (b : Fin m) : ContDiffAt ℝ ω' (fun q : Mx (m + 1) 𝕜 => xk q b) p := by
  have e : (fun q : Mx (m + 1) 𝕜 => xk q b) = fun q => ∑ a, ((LowerLeftBlock₅ q).det)⁻¹ * ((LowerLeftBlock₅ q).updateRow a (Pi.single b 1)).det * ck q a := by
    funext q
    unfold xk
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  rw [e]
  refine ContDiffAt.sum fun a _ => ?_
  refine ((contDiffAt_det_Bk p).inv h).mul ?_ |>.mul (ent (m + 1) a.succ (Fin.last m)).contDiffAt
  refine contDiffAt_det_of_entries _ p fun i j => ?_
  simp only [Matrix.updateRow_apply]
  by_cases hi : i = a
  · simp only [hi, if_true]; exact contDiffAt_const
  · simp only [hi, if_false]; exact (ent (m + 1) i.succ j.castSucc).contDiffAt

lemma contDiffAt_ak_of_det_ne_zero (p : Mx (m + 1) 𝕜) (h : (LowerLeftBlock₅ p).det ≠ 0) : ContDiffAt ℝ ω' (fun q : Mx (m + 1) 𝕜 => ak q) p := by
  unfold ak
  exact (ent (m + 1) 0 (Fin.last m)).contDiffAt.sub (ContDiffAt.sum fun b _ => (ent (m + 1) 0 b.castSucc).contDiffAt.mul (contDiffAt_xk_of_det_ne_zero p h b))

lemma ak_ne_zero_of_det_ne_zero (M : Mx (m + 1) 𝕜) (hM : (of M).det ≠ 0) (h : (LowerLeftBlock₅ M).det ≠ 0) : ak M ≠ 0 := by
  intro h0
  apply hM
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨Fin.snoc (xk M) (-1), fun e => ?_, ?_⟩
  · have := congrFun e (Fin.last m)
    simp at this
  · funext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, of_apply, Pi.zero_apply]
    refine Fin.cases ?_ (fun a => ?_) i
    · unfold ak at h0
      linear_combination -h0
    · have := congrFun (Bk_mulVec_xk_eq_ck M h) a
      rw [Matrix.mulVec, dotProduct] at this
      simp only [LowerLeftBlock₅, ck, of_apply] at this
      rw [this]; ring

lemma open_det' (k : ℕ) : IsOpen {x : Mx k 𝕜 | (of x).det ≠ 0} := by
  have : Continuous fun x : Mx k 𝕜 => (of x).det := by
    simp only [Matrix.det_apply]
    refine continuous_finset_sum _ fun σ _ => Continuous.const_smul ?_ _
    exact continuous_finset_prod _ fun i _ => (ent k (σ i) i).continuous
  exact isOpen_ne_fun this continuous_const

lemma continuous_det_lowerLeftBlock : Continuous fun q : Mx (m + 1) 𝕜 => (LowerLeftBlock₅ q).det :=
  continuous_iff_continuousAt.mpr fun p => (contDiffAt_det_Bk p).continuousAt

lemma theta_p (Φ₀ : Mx m 𝕜 → ℂ) (A₁ A₂ : 𝕜 → ℂ) (ρ : (Fin m → 𝕜) → ℂ) (hΦ₀ : ContDiffOn ℝ ω' Φ₀ {x | (of x).det ≠ 0})
    (h1 : ContDiffOn ℝ ω' A₁ {v | v ≠ 0}) (h2 : ContDiffOn ℝ ω' A₂ {v | v ≠ 0}) (hρ : ContDiff ℝ ω' ρ) (R : ℝ) (hR : ∀ x, R < ‖x‖ → ρ x = 0) :
    ContDiffOn ℝ ω' (fun M : Mx (m + 1) 𝕜 => if (LowerLeftBlock₅ M).det = 0 then 0 else A₁ (ak M) * Φ₀ (LowerLeftBlock₅ M) * A₂ (LowerLeftBlock₅ M).det * ρ (xk M)) {M | (of M).det ≠ 0} := by
  intro p hp
  have hp' : (of p).det ≠ 0 := hp
  apply ContDiffAt.contDiffWithinAt
  by_cases hB : (LowerLeftBlock₅ p).det = 0
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hB
    have hδ0 : 0 < ‖w ⬝ᵥ ck p‖ := by
      rw [norm_pos_iff]
      intro h0
      apply hp'
      apply Matrix.exists_vecMul_eq_zero_iff.mp
      refine ⟨Fin.cons 0 w, fun e => hw0 ?_, ?_⟩
      · funext a
        have := congrFun e a.succ
        simpa using this
      · funext j
        rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, of_apply, Pi.zero_apply]
        refine Fin.lastCases ?_ (fun b => ?_) j
        · exact h0
        · have := congrFun hw b
          rw [Matrix.vecMul, dotProduct] at this
          exact this
    set δ := ‖w ⬝ᵥ ck p‖ with hδ
    set R' := max R 0 + 1 with hR'
    have c1 : Continuous fun q : Mx (m + 1) 𝕜 => ‖w ⬝ᵥ ck q‖ := by
      unfold dotProduct ck
      exact (continuous_finset_sum _ fun a _ => continuous_const.mul (ent (m + 1) a.succ (Fin.last m)).continuous).norm
    have c2 : Continuous fun q : Mx (m + 1) 𝕜 => (∑ b, ‖(w ᵥ* LowerLeftBlock₅ q) b‖) * R' := by
      refine (continuous_finset_sum _ fun b _ => ?_).mul continuous_const
      unfold Matrix.vecMul dotProduct LowerLeftBlock₅
      exact (continuous_finset_sum _ fun a _ => continuous_const.mul (ent (m + 1) a.succ b.castSucc).continuous).norm
    have hev : (fun M : Mx (m + 1) 𝕜 => if (LowerLeftBlock₅ M).det = 0 then 0 else A₁ (ak M) * Φ₀ (LowerLeftBlock₅ M) * A₂ (LowerLeftBlock₅ M).det * ρ (xk M)) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const c1).mem_nhds (show δ / 2 < ‖w ⬝ᵥ ck p‖ by rw [← hδ]; linarith),
        (isOpen_lt c2 continuous_const).mem_nhds (show (∑ b, ‖(w ᵥ* LowerLeftBlock₅ p) b‖) * R' < δ / 2 by rw [hw]; simp; exact hδ0)] with q hq1 hq2
      have hq1' : δ / 2 < ‖w ⬝ᵥ ck q‖ := hq1
      have hq2' : (∑ b, ‖(w ᵥ* LowerLeftBlock₅ q) b‖) * R' < δ / 2 := hq2
      by_cases hq : (LowerLeftBlock₅ q).det = 0
      · rw [if_pos hq]
      · rw [if_neg hq]
        have hx : R < ‖xk q‖ := by
          by_contra hcon
          have hle : ‖xk q‖ ≤ R' := by have := le_max_left R 0; linarith [not_lt.mp hcon]
          have e1 : w ⬝ᵥ ck q = (w ᵥ* LowerLeftBlock₅ q) ⬝ᵥ xk q := by rw [← Bk_mulVec_xk_eq_ck q hq, Matrix.dotProduct_mulVec]
          have e2 : ‖w ⬝ᵥ ck q‖ ≤ (∑ b, ‖(w ᵥ* LowerLeftBlock₅ q) b‖) * R' := by
            rw [e1, dotProduct, Finset.sum_mul]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ b).trans hle) (norm_nonneg _)
          linarith
        rw [hR _ hx, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hF : ContDiffAt ℝ ω' (fun M : Mx (m + 1) 𝕜 => A₁ (ak M) * Φ₀ (LowerLeftBlock₅ M) * A₂ (LowerLeftBlock₅ M).det * ρ (xk M)) p := by
      have d1 : ContDiffAt ℝ ω' (fun M : Mx (m + 1) 𝕜 => A₁ (ak M)) p :=
        ContDiffAt.comp p (h1.contDiffAt (isOpen_ne.mem_nhds (ak_ne_zero_of_det_ne_zero p hp' hB))) (contDiffAt_ak_of_det_ne_zero p hB)
      have d2 : ContDiffAt ℝ ω' (fun M : Mx (m + 1) 𝕜 => Φ₀ (LowerLeftBlock₅ M)) p := by
        show ContDiffAt ℝ ω' (fun M : Mx (m + 1) 𝕜 => Φ₀ (fun a b => M a.succ b.castSucc)) p
        refine ContDiffAt.comp (g := Φ₀) (f := fun M : Mx (m + 1) 𝕜 => ((fun a b => M a.succ b.castSucc) : Mx m 𝕜)) p (hΦ₀.contDiffAt ((open_det' m).mem_nhds hB)) ?_
        exact contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => (ent (m + 1) a.succ b.castSucc).contDiffAt
      have d3 : ContDiffAt ℝ ω' (fun M : Mx (m + 1) 𝕜 => A₂ (LowerLeftBlock₅ M).det) p :=
        ContDiffAt.comp p (h2.contDiffAt (isOpen_ne.mem_nhds hB)) (contDiffAt_det_Bk p)
      have d4 : ContDiffAt ℝ ω' (fun M : Mx (m + 1) 𝕜 => ρ (xk M)) p :=
        ContDiffAt.comp p hρ.contDiffAt (contDiffAt_pi.mpr fun b => contDiffAt_xk_of_det_ne_zero p hB b)
      exact ((d1.mul d2).mul d3).mul d4
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun continuous_det_lowerLeftBlock continuous_const).mem_nhds hB] with q hq
    have hq' : (LowerLeftBlock₅ q).det ≠ 0 := hq
    rw [if_neg hq']

end GeneralLinearForms.Proofs₂.CellBlockDeterminant
