import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowCell

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma det_blk (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (h0 : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0) :
    A.det = A (Fin.last n) (Fin.last n) * (of fun a b : Fin n => A a.castSucc b.castSucc).det := by
  rw [Matrix.det_succ_row A (Fin.last n), Fin.sum_univ_castSucc]
  have e : (A.submatrix (Fin.last n).succAbove (Fin.last n).succAbove) = of fun a b : Fin n => A a.castSucc b.castSucc := by
    ext a b; simp [Fin.succAbove_last]
  rw [e]
  simp [h0, ← two_mul]

lemma uni_unit (Y : Fin n → Fin n → 𝕜) (h : ∀ a b : Fin n, b ≤ a → Y a b = if a = b then 1 else 0) : IsUnit (of Y) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
  · simp [h]
  · intro i j hij
    have : (of Y) i j = Y i j := rfl
    have hij' : j < i := hij
    rw [this, h i j hij'.le, if_neg (ne_of_gt hij')]

theorem main : FirstRowUnipotentEntries → FirstRowCellCoordinates := by
  intro hU 𝕜 _ n g hv
  obtain ⟨hur, hmul, hinv, hs1, hs2, -, -⟩ := hU 𝕜 n
  have mul_ur : ∀ (g : GL (Fin (n + 1)) 𝕜) (x : Fin n → 𝕜) (a b : Fin (n + 1)),
      (g * ur x).val a b = g.val a b + g.val a 0 * Fin.cases (motive := fun _ => 𝕜) 0 x b := by
    intro g x a b
    rw [Units.val_mul, Matrix.mul_apply]
    simp only [hur, mul_add, Finset.sum_add_distrib]
    simp
  have hq1 : ∀ (g : GL (Fin (n + 1)) 𝕜) (x : Fin n → 𝕜) (a : Fin (n + 1)) (j : Fin n),
      (g * (ur x)⁻¹ * (sg (n + 1))⁻¹).val a j.castSucc = g.val a j.succ - x j * g.val a 0 := by
    intro g x a j
    rw [hs1, hinv, mul_ur]; simp; ring
  have hq2 : ∀ (g : GL (Fin (n + 1)) 𝕜) (x : Fin n → 𝕜) (a : Fin (n + 1)),
      (g * (ur x)⁻¹ * (sg (n + 1))⁻¹).val a (Fin.last n) = g.val a 0 := by
    intro g x a
    rw [hs2, hinv, mul_ur]; simp
  have hrow : ∀ g : GL (Fin (n + 1)) 𝕜, g.val (Fin.last n) 0 ≠ 0 → ∀ j : Fin n, (g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹).val (Fin.last n) j.castSucc = 0 := by
    intro g hv j
    rw [hq1]; unfold cx; field_simp; ring
  have hdet : ∀ g : GL (Fin (n + 1)) 𝕜, g.val (Fin.last n) 0 ≠ 0 → (g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹).val.det =
      g.val (Fin.last n) 0 * (of fun a b : Fin n => (g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹).val a.castSucc b.castSucc).det := by
    intro g hv
    rw [det_blk _ (hrow g hv), hq2]
  have hunit : ∀ g : GL (Fin (n + 1)) 𝕜, g.val (Fin.last n) 0 ≠ 0 →
      IsUnit (of fun a b : Fin n => (g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹).val a.castSucc b.castSucc) := by
    intro g hv
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have h1 := hdet g hv
    rw [h0, mul_zero] at h1
    have h2 : IsUnit (g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹).val.det := (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)
    exact h2.ne_zero h1
  have hchh : ∀ g : GL (Fin (n + 1)) 𝕜, g.val (Fin.last n) 0 ≠ 0 → (chh g).val = of fun a b : Fin n => (g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹).val a.castSucc b.castSucc := by
    intro g hv
    unfold chh gm
    rw [dif_pos (hunit g hv)]
    rfl
  have hurdet : ∀ x : Fin n → 𝕜, (ur x).val.det = 1 := by
    intro x
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      rw [hur]
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    · intro i j hij
      rw [hur]
      have h1 : i ≠ j := ne_of_gt hij
      have h2 : i ≠ 0 := fun e => by subst e; exact absurd hij (Fin.not_lt_zero _)
      simp [h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    rw [hchh g hv]
    show (g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹).val a.castSucc b.castSucc = _
    rw [hq1]
  · rw [hchh g hv, mul_comm, ← hdet g hv]
    simp only [Units.val_mul, Matrix.det_mul]
    rw [hinv, hurdet, mul_one]
  · intro y t hy
    have hb : ∀ c : Fin (n + 1), (y * dg t).val (Fin.last n) c = if c = Fin.last n then (t (Fin.last n)).val else 0 := by
      intro c
      have : (y * dg t).val (Fin.last n) c = y.val (Fin.last n) c * (t c).val := by
        rw [Units.val_mul]
        show (y.val * diagonal fun i => (t i).val) (Fin.last n) c = _
        rw [Matrix.mul_diagonal]
      rw [this, hy _ _ (Fin.le_last c)]
      by_cases hc : c = Fin.last n
      · subst hc; simp
      · simp [hc, Ne.symm hc]
    have hlast : ∀ b : Fin (n + 1), (y * dg t * g).val (Fin.last n) b = (t (Fin.last n)).val * g.val (Fin.last n) b := by
      intro b
      rw [Units.val_mul, Matrix.mul_apply]
      simp [hb]
    have hcx : cx (y * dg t * g) = cx g := by
      funext j
      unfold cx
      rw [hlast, hlast, mul_div_mul_left _ _ (t (Fin.last n)).ne_zero]
    have hv' : (y * dg t * g).val (Fin.last n) 0 ≠ 0 := by
      rw [hlast]; exact mul_ne_zero (t (Fin.last n)).ne_zero hv
    refine ⟨hlast 0, hcx, ?_⟩
    have hY : ∀ a b : Fin n, b ≤ a → y.val a.castSucc b.castSucc = if a = b then 1 else 0 := by
      intro a b hab
      rw [hy _ _ (Fin.castSucc_le_castSucc_iff.mpr hab)]
      simp [Fin.castSucc_inj]
    have hYu := uni_unit (fun a b : Fin n => y.val a.castSucc b.castSucc) hY
    refine ⟨hYu.unit, fun a b hab => hY a b hab, ?_⟩
    apply Units.ext
    rw [hchh _ hv', hcx]
    ext a b
    have e1 : y * dg t * g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹ = y * dg t * (g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹) := by group
    show (y * dg t * g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹).val a.castSucc b.castSucc = _
    rw [e1, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, hrow g hv, mul_zero, add_zero]
    conv_rhs => rw [Units.val_mul, Matrix.mul_apply, hchh g hv]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    have l1 : (y.val * (dg t).val) a.castSucc d.castSucc = y.val a.castSucc d.castSucc * (t d.castSucc).val := by
      show (y.val * diagonal fun i => (t i).val) a.castSucc d.castSucc = _
      rw [Matrix.mul_diagonal]
    have l2 : (hYu.unit * dg fun i : Fin n => t i.castSucc).val a d = y.val a.castSucc d.castSucc * (t d.castSucc).val := by
      rw [Units.val_mul]
      show ((of fun a b : Fin n => y.val a.castSucc b.castSucc) * diagonal fun i : Fin n => (t i.castSucc).val) a d = _
      rw [Matrix.mul_diagonal]
      rfl
    rw [l2, ← l1, Units.val_mul]
  · intro y
    have h0 : (g * ur y).val (Fin.last n) 0 = g.val (Fin.last n) 0 := by rw [mul_ur]; simp
    have hcx : cx (g * ur y) = cx g + y := by
      funext j
      unfold cx
      rw [h0, mul_ur]
      simp only [Fin.cases_succ, Pi.add_apply]
      field_simp
    refine ⟨h0, hcx, ?_⟩
    unfold chh
    rw [hcx, ← hmul, _root_.mul_inv_rev]
    have : g * ur y * ((ur y)⁻¹ * (ur (cx g))⁻¹) = g * (ur (cx g))⁻¹ := by group
    rw [this]

end GeneralLinearForms.Proofs₂.CellCoordinates
