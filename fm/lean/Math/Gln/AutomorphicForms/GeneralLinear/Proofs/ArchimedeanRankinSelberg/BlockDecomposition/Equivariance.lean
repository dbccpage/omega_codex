import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.BlockDecomposition.SingleBlock
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.ElementaryMatrixCommutation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

def eT {m : ℕ} (g : GL (Fin r) 𝕜) : (Fin r → Fin m → 𝕜) ≃L[ℝ] (Fin r → Fin m → 𝕜) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => of.symm (g.val * of x)
    invFun := fun x => of.symm (g⁻¹.val * of x)
    map_add' := fun x y => by
      show of.symm (g.val * (of x + of y)) = _
      rw [Matrix.mul_add]; rfl
    map_smul' := fun c x => by
      show of.symm (g.val * (c • of x)) = _
      rw [Matrix.mul_smul]; rfl
    left_inv := fun x => by
      show of.symm (g⁻¹.val * (g.val * of x)) = x
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
    right_inv := fun x => by
      show of.symm (g.val * (g⁻¹.val * of x)) = x
      rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp }

theorem sums (hr : r ≤ n) (F : Fin n → 𝕜) (hF : ∀ c : Fin n, c.val < n - r → F c = 0) : ∑ c, F c = ∑ k : Fin r, F ⟨k.val + (n - r), by have := k.isLt; omega⟩ := by
  let em : Fin r ↪ Fin n := ⟨fun k => ⟨k.val + (n - r), by have := k.isLt; omega⟩, fun k k' h => by
    have := congrArg Fin.val h; simp at this; exact Fin.ext this⟩
  have e : ∑ k : Fin r, F ⟨k.val + (n - r), by have := k.isLt; omega⟩ = ∑ c ∈ Finset.univ.map em, F c := by rw [Finset.sum_map]; rfl
  rw [e]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => hF c ?_
  by_contra hlt
  exact hc (Finset.mem_map.mpr ⟨⟨c.val - (n - r), by have := c.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by show c.val - (n - r) + (n - r) = c.val; omega)⟩)

theorem cjE (hxsh : BlockMatrixCyclicConjugation) (hr : r < n) (y : GL (Fin r) 𝕜) (a b : Fin n) : (sg n ^ r * up hr.le y * (sg n ^ r)⁻¹).val a b =
    if h : n - r ≤ a.val ∧ n - r ≤ b.val then y.val ⟨a.val - (n - r), by have := a.isLt; omega⟩ ⟨b.val - (n - r), by have := b.isLt; omega⟩ else if a = b then 1 else 0 := by
  rw [← extendBlock_zero_eq_up hr.le y, hxsh 𝕜 n r hr y 0 a b]
  by_cases ha : n - r ≤ a.val
  · by_cases hb : n - r ≤ b.val
    · simp [ha, hb]
    · have hne : a ≠ b := by intro h; rw [h] at ha; exact hb ha
      simp [ha, hb, hne]
  · simp [ha]

theorem cjU (hxsh : BlockMatrixCyclicConjugation) (hr : r < n) (y : GL (Fin r) 𝕜) (hy : Uni y) : Uni (sg n ^ r * up hr.le y * (sg n ^ r)⁻¹) := by
  intro a b hba
  rw [cjE hxsh hr]
  by_cases h : n - r ≤ a.val ∧ n - r ≤ b.val
  · rw [dif_pos h, hy _ _ (by show b.val - (n - r) ≤ a.val - (n - r); have : b.val ≤ a.val := hba; omega)]
    have : ((⟨a.val - (n - r), by have := a.isLt; omega⟩ : Fin r) = ⟨b.val - (n - r), by have := b.isLt; omega⟩) ↔ a = b := by
      rw [Fin.ext_iff, Fin.ext_iff]; show a.val - (n - r) = b.val - (n - r) ↔ _; omega
    simp only [this]
  · rw [dif_neg h]

theorem cjS (hxsh : BlockMatrixCyclicConjugation) (hr : r < n) (y : GL (Fin r) 𝕜) : sup 0 (sg n ^ r * up hr.le y * (sg n ^ r)⁻¹) = sup 0 y := by
  unfold sup
  simp only [cjE hxsh hr]
  rw [sums hr.le _ (fun a ha => Finset.sum_eq_zero fun b _ => by
    by_cases hab : 0 ≤ a.val ∧ a.val + 1 = b.val
    · have hne : a ≠ b := by intro h; rw [h] at hab; omega
      rw [if_pos hab, dif_neg (by omega), if_neg hne]
    · rw [if_neg hab])]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sums hr.le _ (fun b hb => by
    rw [if_neg]
    show ¬ (0 ≤ k.val + (n - r) ∧ k.val + (n - r) + 1 = b.val)
    omega)]
  refine Finset.sum_congr rfl fun k' _ => ?_
  have hiff : (0 ≤ k.val + (n - r) ∧ k.val + (n - r) + 1 = k'.val + (n - r)) ↔ (0 ≤ k.val ∧ k.val + 1 = k'.val) := by omega
  by_cases h : 0 ≤ k.val ∧ k.val + 1 = k'.val
  · rw [if_pos h, if_pos (hiff.mpr h), dif_pos ⟨by show n - r ≤ k.val + (n - r); omega, by show n - r ≤ k'.val + (n - r); omega⟩]
    have e1 : ∀ (j : Fin r) (hj : j.val + (n - r) - (n - r) < r), (⟨j.val + (n - r) - (n - r), hj⟩ : Fin r) = j := fun j hj => Fin.ext (by show j.val + (n - r) - (n - r) = j.val; omega)
    exact congrArg₂ y.val (e1 k _) (e1 k' _)
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

theorem main : ArchimedeanRankinSelberg.St_lin → BlockMatrixCyclicConjugation → St_eqv := by
  intro hlin hxsh 𝕜 _ _ _ μ hμ n r hr W hW
  refine ⟨fun h o Y => ?_, fun y h g hy => ?_⟩
  · rw [hA hr.le (h * o), hA hr.le h, map_mul, mul_assoc]
  · have hmap : (muM μ r (n - r - 1)).map (eT (m := n - r - 1) y) = muM μ r (n - r - 1) := by
      have := (hlin 𝕜 μ hμ r (n - r - 1)).2.2.1 y
      rw [GeneralLinearForms.Proofs₂.ElementaryMatrixCommutation.det_uni y hy] at this
      have e1 : ENNReal.ofReal ((md (1 : 𝕜))⁻¹ ^ (n - r - 1)) = 1 := by simp [md]
      rw [e1, one_smul] at this
      exact this
    have hemb := (eT (m := n - r - 1) y).toHomeomorph.measurableEmbedding
    have key : ∀ Y, W (sg n ^ r * hY (y * h) (eT y Y) * g) = ek (1 * sup 0 y) * W (sg n ^ r * hY h Y * g) := by
      intro Y
      have e1 : (hY (y * h) (eT y Y) : GL (Fin n) 𝕜) = up hr.le y * hY h Y := hB hr.le y h Y
      have e2 : sg n ^ r * (up hr.le y * hY h Y) * g = (sg n ^ r * up hr.le y * (sg n ^ r)⁻¹) * (sg n ^ r * hY h Y * g) := by group
      rw [e1, e2, hW _ _ (cjU hxsh hr y hy), cjS hxsh hr]
    constructor
    · conv_lhs => rw [← hmap]
      have := hemb.integral_map (μ := muM μ r (n - r - 1)) fun Y => W (sg n ^ r * hY (y * h) Y * g)
      rw [show (∫ Y, W (sg n ^ r * hY (y * h) Y * g) ∂(muM μ r (n - r - 1)).map (eT (m := n - r - 1) y)) = _ from this, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun Y => key Y)
    · conv_lhs => rw [← hmap]
      have := hemb.lintegral_map (μ := muM μ r (n - r - 1)) fun Y => ‖W (sg n ^ r * hY (y * h) Y * g)‖ₑ
      rw [show (∫⁻ Y, ‖W (sg n ^ r * hY (y * h) Y * g)‖ₑ ∂(muM μ r (n - r - 1)).map (eT (m := n - r - 1) y)) = _ from this]
      refine lintegral_congr fun Y => ?_
      have hk := key Y
      show ‖W (sg n ^ r * hY (y * h) (eT y Y) * g)‖ₑ = _
      rw [hk, enorm_mul]
      have : ‖ek (1 * sup 0 y)‖ₑ = 1 := by
        rw [← ofReal_norm]
        have : ‖ek (1 * sup 0 y)‖ = 1 := by
          have e : ek (1 * sup 0 y) = Complex.exp (((2 * Real.pi * dd 𝕜 * RCLike.re (1 * sup 0 y) : ℝ) : ℂ) * I) := by
            simp only [ek]; congr 1; push_cast; ring
          rw [e, Complex.norm_exp_ofReal_mul_I]
        rw [this]; simp
      rw [this, one_mul]

end GeneralLinearForms.Proofs₂.BlockEquivariance
