import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UniformBounds.StripHolomorphy
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WhittakerBounds.General

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformStripBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison

theorem Lz_nil_left (v : List ℂ) (z : ℂ) : ShiftedAlongLine [] v z = [] := by simp [ShiftedAlongLine]
theorem Lz_nil_right (L : List (ℤ × ℂ)) (z : ℂ) : ShiftedAlongLine L [] z = [] := by simp [ShiftedAlongLine]
theorem Lz_cons_cons (x : ℤ × ℂ) (L : List (ℤ × ℂ)) (w : ℂ) (v : List ℂ) (z : ℂ) : ShiftedAlongLine (x :: L) (w :: v) z = (x.1, x.2 + z * w) :: ShiftedAlongLine L v z := rfl

theorem shiftedList_zero (L : List (ℤ × ℂ)) : ∀ v : List ℂ, v.length = L.length → ShiftedAlongLine L v 0 = L := by
  induction L with
  | nil => intro v _; exact Lz_nil_left v 0
  | cons x L ih =>
    intro v hv
    cases v with
    | nil => simp at hv
    | cons w v => rw [Lz_cons_cons, ih v (by simpa using hv)]; simp

theorem length_Lz (L : List (ℤ × ℂ)) (v : List ℂ) (z : ℂ) (hv : v.length = L.length) : (ShiftedAlongLine L v z).length = L.length := by
  simp [ShiftedAlongLine, hv]

theorem bLz (L : List (ℤ × ℂ)) : ∀ (v : List ℂ) (z : ℂ), v.length = L.length →
    bL (ShiftedAlongLine L v z) = List.zipWith (fun (x : CharacterEntry) (w : ℂ) => (x.1, x.2 + z * w)) (bL L) (v.flatMap fun w => [w, w]) := by
  induction L with
  | nil => intro v z _; simp [Lz_nil_left, bL]
  | cons x L ih =>
    intro v z hv
    cases v with
    | nil => simp at hv
    | cons w v =>
      rw [Lz_cons_cons]
      have e1 : bL ((x.1, x.2 + z * w) :: ShiftedAlongLine L v z) = pr (x.1, x.2 + z * w) ++ bL (ShiftedAlongLine L v z) := by simp [bL]
      have e2 : bL (x :: L) = pr x ++ bL L := by simp [bL]
      rw [e1, e2, ih v z (by simpa using hv)]
      simp only [pr, List.flatMap_cons, List.cons_append, List.nil_append, List.zipWith_cons_cons]
      congr 1
      · ext <;> simp; ring
      · congr 1
        ext <;> simp; ring

theorem getD_flatMap_duplicate (v : List ℂ) : ∀ i : ℕ, (v.flatMap fun w => [w, w]).getD i 0 = v.getD (i / 2) 0 := by
  induction v with
  | nil => intro i; simp
  | cons w v ih =>
    intro i
    match i with
    | 0 => simp
    | 1 => simp
    | i + 2 =>
      have : (i + 2) / 2 = i / 2 + 1 := by omega
      rw [this]
      simpa using ih i

theorem pairBlockList_shift {n : ℕ} (L : List (ℤ × ℂ)) (v : List ℂ) (z : ℂ) (hv : v.length = L.length) (hn : n = 2 * L.length) :
    bL (ShiftedAlongLine L v z) = auxiliaryItem₄ (bL L) (z • (v2 v : Fin n → ℂ)) := by
  rw [bLz L v z hv]
  have hl1 : (bL L).length = n := by rw [GeneralLinearForms.Proofs₂.BlockListTorusBound.length_pairBlockList, hn]
  have hl2 : (v.flatMap fun w => [w, w]).length = n := by
    rw [List.length_flatMap]; simp [hv, hn]; ring
  apply List.ext_getElem
  · simp [auxiliaryItem₄, hl1, hl2]
  · intro i h1 h2
    have hi : i < n := by simpa [auxiliaryItem₄] using h2
    simp only [auxiliaryItem₄, List.getElem_zipWith, List.getElem_ofFn, Pi.smul_apply, smul_eq_mul, v2]
    rw [List.getD_eq_getElem _ _ (by rw [hl1]; exact hi), ← getD_flatMap_duplicate, List.getD_eq_getElem _ _ (by rw [hl2]; exact hi)]

structure Fam (Θ : ℂ → ℤ × ℂ → ℂ) : Prop where
  sh : ∀ (w : ℂ) (i : ℤ) (ζ c : ℂ), Θ w (i, ζ + c) = Θ (w + c) (i, ζ)
  df : ∀ x, Differentiable ℂ fun w => Θ w x
  bd : ∀ x (a b : ℝ), ∃ C c : ℝ, ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖Θ w x‖ ≤ C * Real.exp (c * |w.im|)

theorem differentiable_prod_map_deform {Θ : ℂ → ℤ × ℂ → ℂ} (h : Fam Θ) (w₀ : ℂ) (L : List (ℤ × ℂ)) : ∀ v : List ℂ, Differentiable ℂ fun z => ((ShiftedAlongLine L v z).map (Θ w₀)).prod := by
  induction L with
  | nil => intro v; simp [Lz_nil_left]
  | cons x L ih =>
    intro v
    cases v with
    | nil => simp [Lz_nil_right]
    | cons w v =>
      simp only [Lz_cons_cons, List.map_cons, List.prod_cons, h.sh]
      exact ((h.df (x.1, x.2)).comp (by fun_prop : Differentiable ℂ fun z : ℂ => w₀ + z * w)).mul (ih v)

theorem differentiable_prod_map_family {Θ : ℂ → ℤ × ℂ → ℂ} (h : Fam Θ) (M : List (ℤ × ℂ)) : Differentiable ℂ fun w => (M.map (Θ w)).prod := by
  induction M with
  | nil => simp
  | cons x M ih => simp only [List.map_cons, List.prod_cons]; exact (h.df x).mul ih

theorem fam_bd {Θ : ℂ → ℤ × ℂ → ℂ} (h : Fam Θ) (x₀ : ℝ) (L : List (ℤ × ℂ)) : ∀ v : List ℂ, ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ z : ℂ, ‖z‖ < 2 → ∀ y : ℝ,
    ‖((ShiftedAlongLine L v z).map (Θ ((x₀ : ℂ) + y * I))).prod‖ ≤ C * Real.exp (c * |y|) := by
  induction L with
  | nil => intro v; exact ⟨1, 0, zero_le_one, le_rfl, fun z _ y => by simp [Lz_nil_left]⟩
  | cons x L ih =>
    intro v
    cases v with
    | nil => exact ⟨1, 0, zero_le_one, le_rfl, fun z _ y => by simp [Lz_nil_right]⟩
    | cons w v =>
      obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := ih v
      obtain ⟨C₂, c₂, H₂⟩ := h.bd (x.1, x.2) (x₀ - 2 * ‖w‖) (x₀ + 2 * ‖w‖)
      refine ⟨|C₂| * Real.exp (|c₂| * (2 * ‖w‖)) * C₁, |c₂| + c₁, by positivity, by positivity, fun z hz y => ?_⟩
      simp only [Lz_cons_cons, List.map_cons, List.prod_cons, h.sh, norm_mul]
      have hzw : ‖z * w‖ ≤ 2 * ‖w‖ := by rw [norm_mul]; gcongr
      have r1 := abs_le.mp (le_trans (Complex.abs_re_le_norm (z * w)) hzw)
      have i1 := le_trans (Complex.abs_im_le_norm (z * w)) hzw
      have hre : ((x₀ : ℂ) + y * I + z * w).re = x₀ + (z * w).re := by simp
      have b2 := H₂ ((x₀ : ℂ) + y * I + z * w) (by rw [hre]; linarith [r1.1]) (by rw [hre]; linarith [r1.2])
      have him : |((x₀ : ℂ) + y * I + z * w).im| ≤ |y| + 2 * ‖w‖ := by
        have : ((x₀ : ℂ) + y * I + z * w).im = y + (z * w).im := by simp
        rw [this]; exact le_trans (abs_add_le _ _) (by linarith)
      have b3 : ‖Θ ((x₀ : ℂ) + y * I + z * w) (x.1, x.2)‖ ≤ |C₂| * Real.exp (|c₂| * (2 * ‖w‖)) * Real.exp (|c₂| * |y|) := by
        refine le_trans b2 ?_
        rw [mul_assoc, ← Real.exp_add]
        have e1 : c₂ * |((x₀ : ℂ) + y * I + z * w).im| ≤ |c₂| * (2 * ‖w‖) + |c₂| * |y| := by
          calc c₂ * |((x₀ : ℂ) + y * I + z * w).im| ≤ |c₂| * |((x₀ : ℂ) + y * I + z * w).im| := by gcongr; exact le_abs_self _
            _ ≤ |c₂| * (|y| + 2 * ‖w‖) := by gcongr
            _ = _ := by ring
        calc C₂ * Real.exp (c₂ * |((x₀ : ℂ) + y * I + z * w).im|) ≤ |C₂| * Real.exp (c₂ * |((x₀ : ℂ) + y * I + z * w).im|) := by gcongr; exact le_abs_self _
          _ ≤ _ := by gcongr
      calc _ ≤ (|C₂| * Real.exp (|c₂| * (2 * ‖w‖)) * Real.exp (|c₂| * |y|)) * (C₁ * Real.exp (c₁ * |y|)) := by
            gcongr
            exact H₁ z hz y
        _ = _ := by rw [add_mul, Real.exp_add]; ring

end GeneralLinearForms.Proofs₂.UniformStripBound
