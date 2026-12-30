import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.LocalFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.OnePlaceZetaIntegrals.ProductIntegralSplitting
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.OnePlaceZetaIntegrals.SchwartzNonvanishing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.DeepCharacters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def I1 : Mx n 𝕜 := fun a b => (1 : Matrix (Fin n) (Fin n) 𝕜) a b
theorem of_I1 : of (I1 : Mx n 𝕜) = 1 := rfl

def fa (Ψ : Mx n 𝕜 → ℂ) (w : GL (Fin n) 𝕜 → ℂ) (s : ℂ) (Y : Mx n 𝕜) : ℂ := Ψ Y * ex0 w Y * mp (of Y).det (s - ((n : ℂ) + 1) / 2)
def fR (i : ι) (Ψ : ι → Mx n 𝕜 → ℂ) (κ : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) (Y : ι → Mx n 𝕜) : ℂ :=
  (∏ j ∈ Finset.univ.erase i, Ψ j (Y j)) * (if h : ∀ j, IsUnit (of (Y j)) then κ fun j => (h j).unit else 0) * ∏ j ∈ Finset.univ.erase i, mp (of (Y j)).det (s - ((n : ℂ) + 1) / 2)
def fB (i : ι) (Ψ : ι → Mx n 𝕜 → ℂ) (κ : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) (X : ι → Mx n 𝕜) : ℂ := fR i Ψ κ s (Function.update X i I1)

theorem fB_eq_of_eq_off_index (i : ι) (Ψ : ι → Mx n 𝕜 → ℂ) (κ : (ι → GL (Fin n) 𝕜) → ℂ) (s : ℂ) (X X' : ι → Mx n 𝕜) (h : ∀ j, j ≠ i → X j = X' j) : fB i Ψ κ s X = fB i Ψ κ s X' := by
  unfold fB
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, h j hj]

theorem fac [MeasurableSpace 𝕜] (i : ι) (Ψ : ι → Mx n 𝕜 → ℂ) (κ : (ι → GL (Fin n) 𝕜) → ℂ) (w : GL (Fin n) 𝕜 → ℂ) (m : (ι → GL (Fin n) 𝕜) → ℂ)
    (hm : ∀ x, m x = κ x * w (x i)) (hκ : ∀ x x' : ι → GL (Fin n) 𝕜, (∀ j, j ≠ i → x j = x' j) → κ x = κ x') (s : ℂ) (X : ι → Mx n 𝕜) :
    ZIi Ψ m s X = fa (Ψ i) w s (X i) * fB i Ψ κ s X := by
  unfold ZIi fa fB fR
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Ψ j (X j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => mp (of (X j)).det (s - ((n : ℂ) + 1) / 2)) (Finset.mem_univ i)]
  have e1 : ∏ j ∈ Finset.univ.erase i, Ψ j (Function.update X i I1 j) = ∏ j ∈ Finset.univ.erase i, Ψ j (X j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have e2 : ∏ j ∈ Finset.univ.erase i, mp (of (Function.update X i I1 j)).det (s - ((n : ℂ) + 1) / 2) = ∏ j ∈ Finset.univ.erase i, mp (of (X j)).det (s - ((n : ℂ) + 1) / 2) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e1, e2]
  have e3 : (if h : ∀ j, IsUnit (of (X j)) then m fun j => (h j).unit else 0) = ex0 w (X i) *
      (if h : ∀ j, IsUnit (of (Function.update X i I1 j)) then κ fun j => (h j).unit else 0) := by
    by_cases h : ∀ j, IsUnit (of (X j))
    · have h' : ∀ j, IsUnit (of (Function.update X i I1 j)) := by
        intro j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self, of_I1]; exact isUnit_one
        · rw [Function.update_of_ne hj]; exact h j
      rw [dif_pos h, dif_pos h', hm, ex0, dif_pos (h i), mul_comm]
      congr 1
      apply hκ
      intro j hj
      apply Units.ext
      show of (X j) = of (Function.update X i I1 j)
      rw [Function.update_of_ne hj]
    · rw [dif_neg h]
      by_cases hi : IsUnit (of (X i))
      · rw [dif_neg, mul_zero]
        intro h'
        apply h
        intro j
        by_cases hj : j = i
        · subst hj; exact hi
        · have := h' j
          rwa [Function.update_of_ne hj] at this
      · rw [ex0, dif_neg hi, zero_mul]
  rw [e3]
  ring

theorem mpL (t : 𝕜ˣ) (s : ℂ) : mp t.val (s - ((n : ℂ) + 1) / 2) = ch (0, s) t * (md t.val ^ (((n : ℝ) - 1) / 2) : ℝ) / md t.val ^ n := by
  have hp : 0 < md t.val := by unfold md; exact pow_pos (norm_pos_iff.2 t.ne_zero) _
  unfold mp ArchimedeanWhittaker.ch
  set l := Real.log (md t.val) with hl
  have hm : md t.val = Real.exp l := (Real.exp_log hp).symm
  rw [hm, ← Real.exp_mul]
  push_cast
  rw [← Complex.exp_nat_mul]
  simp only [zpow_zero, one_mul]
  rw [← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  ring

theorem mpR (t : 𝕜ˣ) (s : ℂ) : mp t.val (s - ((n : ℂ) + 1) / 2) = 1 / ch (0, 1 - s) t * (md t.val ^ (((n : ℝ) + 1) / 2) : ℝ) / md t.val ^ n := by
  have hp : 0 < md t.val := by unfold md; exact pow_pos (norm_pos_iff.2 t.ne_zero) _
  unfold mp ArchimedeanWhittaker.ch
  set l := Real.log (md t.val) with hl
  have hm : md t.val = Real.exp l := (Real.exp_log hp).symm
  rw [hm, ← Real.exp_mul]
  push_cast
  rw [← Complex.exp_nat_mul]
  simp only [zpow_zero, one_mul]
  rw [one_div, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  ring

variable [MeasurableSpace 𝕜]

theorem zl (μ : Measure 𝕜) (Ψ : Mx n 𝕜 → ℂ) (w : GL (Fin n) 𝕜 → ℂ) (s : ℂ) (x₀ : GL (Fin n) 𝕜) :
    ∫ Y, fa Ψ (fun y => w (x₀ * y)) s Y ∂muM μ n n = GodementJacquetIntegralLeft μ (MonoidHom.id _) w Ψ (0, s) x₀ := by
  unfold GodementJacquetIntegralLeft GeneralLinearIntegral
  congr 1
  funext Y
  unfold fa ex0
  by_cases h : IsUnit (of Y)
  · rw [dif_pos h, dif_pos h]
    have := mpL (n := n) (dt h.unit) s
    have e : (dt h.unit).val = (of Y).det := rfl
    rw [e] at this
    rw [this]
    have e2 : (h.unit.val : Mx n 𝕜) = Y := rfl
    simp only [MonoidHom.id_apply, e, e2]
    ring
  · rw [dif_neg h, dif_neg h]; simp

theorem zr (μ : Measure 𝕜) (Ψ : Mx n 𝕜 → ℂ) (w : GL (Fin n) 𝕜 → ℂ) (s : ℂ) (x₀ : GL (Fin n) 𝕜) :
    ∫ Y, fa Ψ (fun y => w (x₀ * y⁻¹)) s Y ∂muM μ n n = GodementJacquetIntegralRight μ (MonoidHom.id _) w Ψ (0, 1 - s) x₀ := by
  unfold GodementJacquetIntegralRight GeneralLinearIntegral
  congr 1
  funext Y
  unfold fa ex0
  by_cases h : IsUnit (of Y)
  · rw [dif_pos h, dif_pos h]
    have := mpR (n := n) (dt h.unit) s
    have e : (dt h.unit).val = (of Y).det := rfl
    rw [e] at this
    rw [this]
    have e2 : (h.unit.val : Mx n 𝕜) = Y := rfl
    simp only [MonoidHom.id_apply, e, e2]
    ring
  · rw [dif_neg h, dif_neg h]; simp

end GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
