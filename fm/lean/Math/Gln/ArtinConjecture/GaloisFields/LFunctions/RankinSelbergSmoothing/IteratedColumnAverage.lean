import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.BoxAverage
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.DualZetaIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergIntegrals.RowwiseSmoothing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.ColumnSmoothingIdentity
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_iter ArtinGaloisProofs.LocalRankinSelbergIntegrals
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem weylMatrix_sq (hm : m ≤ n) : WmM (x := x) n m * WmM n m = 1 := by
  rw [weylMatrix_eq_permMatrix hm, permMatrix_mul_permMatrix₂, show (r2 m ∘ r2 m : Fin n → Fin n) = id from funext (r2_r2 hm), permMatrix_id]

theorem weylMatrix_transpose (hm : m ≤ n) : (WmM (x := x) n m)ᵀ = WmM n m := by
  refine Matrix.ext fun a b => ?_
  simp only [WmM, Matrix.transpose_apply, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

def wG (hm : m ≤ n) : x.G n := ⟨WmM n m, WmM n m, weylMatrix_sq hm, weylMatrix_sq hm⟩

theorem weylTranslate_apply (hm : m ≤ n) (W : x.G n → ℂ) (g : x.G n) : LocalCorrespondence.partialLongWeylTranslate m W g = W (g * wG hm) := by
  show LocalCorrespondence.ev W (g.val * WmM n m) = _
  rw [show g.val * WmM n m = (g * wG hm).val from rfl, ev_val]

theorem Ns_apply_eq_dite {k : ℕ} (X : Fin k × Fin m → x.K) (i j : Fin n) :
    ColumnBlockSum n X i j = if h : m + 1 ≤ j.val ∧ j.val < m + 1 + k ∧ i.val < m then
      X (⟨j.val - m - 1, by omega⟩, ⟨i.val, h.2.2⟩) else 0 := by
  unfold ColumnBlockSum
  rw [Matrix.sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.val - m - 1, by omega⟩]
    · simp only [ColumnBlockMatrix₂, Matrix.of_apply]
      rw [dif_pos ⟨by first | omega | (simp only [Fin.val_mk]; omega), h.2.2⟩]
    · intro b _ hb
      simp only [ColumnBlockMatrix₂, Matrix.of_apply]
      rw [dif_neg]
      intro h'
      exact hb (Fin.ext (by simp; omega))
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    simp only [ColumnBlockMatrix₂, Matrix.of_apply]
    rw [dif_neg]
    intro h'
    exact h ⟨by omega, by omega, h'.2⟩

def ExtendedEntry {k : ℕ} (X : Fin k × Fin m → x.K) (p c : ℕ) : x.K := if h : p < k ∧ c < m then X (⟨p, h.1⟩, ⟨c, h.2⟩) else 0

theorem Ns_apply_eq_ite_Xe {k : ℕ} (X : Fin k × Fin m → x.K) (i j : Fin n) :
    ColumnBlockSum n X i j = if m + 1 ≤ j.val ∧ j.val < m + 1 + k ∧ i.val < m then ExtendedEntry X (j.val - m - 1) i.val else 0 := by
  rw [Ns_apply_eq_dite]
  split_ifs with h1
  · rw [ExtendedEntry, dif_pos ⟨by omega, h1.2.2⟩]
  · rfl

def Tm {J : ℕ} (X : Fin J × Fin m → x.K) : Fin J × Fin m → x.K := fun p => -X (Fin.rev p.1, p.2)

set_option maxHeartbeats 800000 in
theorem key_mat (hm : m < n) (X : Fin (n - m - 1) × Fin m → x.K) :
    WmM n m * (1 - ColumnBlockSum n X)ᵀ * WmM n m = LocalCorrespondence.blk n (1 : x.G m) (Tm X) := by
  refine Matrix.ext fun a b => ?_
  rw [weylMatrix_eq_permMatrix hm.le, mul_permMatrix_apply_of_involutive _ (r2_r2 hm.le), permMatrix_mul_apply₆, Matrix.transpose_apply, Matrix.sub_apply,
    Ns_apply_eq_ite_Xe, Matrix.one_apply]
  have hA : (r2 m a).val = if a.val < m then a.val else n + m - 1 - a.val := rfl
  have hB : (r2 m b).val = if b.val < m then b.val else n + m - 1 - b.val := rfl
  have hAB : r2 m b = r2 m a ↔ a = b := ⟨fun h => by
    have := congrArg (r2 m) h
    rwa [r2_r2 hm.le, r2_r2 hm.le, eq_comm] at this, fun h => h ▸ rfl⟩
  simp only [hAB]
  by_cases hb : b.val < m
  · have hB' : (r2 m b).val = b.val := by rw [hB, if_pos hb]
    by_cases ha : a.val < m
    · have hA' : (r2 m a).val = a.val := by rw [hA, if_pos ha]
      rw [hA', hB', show (if m + 1 ≤ a.val ∧ a.val < m + 1 + (n - m - 1) ∧ b.val < m then
        ExtendedEntry X (a.val - m - 1) b.val else 0) = 0 from if_neg (fun h => by omega), sub_zero]
      simp only [LocalCorrespondence.blk, Matrix.of_apply, dif_pos hb, dif_pos ha, Units.val_one, Matrix.one_apply, Fin.ext_iff]
      all_goals (split_ifs <;> first | rfl | (exfalso; omega))
    · have hA' : (r2 m a).val = n + m - 1 - a.val := by rw [hA, if_neg ha]
      have hne : ¬ a = b := fun e => ha (e ▸ hb)
      rw [hA', hB', if_neg hne, zero_sub]
      simp only [LocalCorrespondence.blk, Matrix.of_apply, dif_pos hb, dif_neg ha]
      by_cases hj : a.val - m < n - m - 1
      · rw [if_pos (by omega), ExtendedEntry, dif_pos ⟨by omega, hb⟩, dif_pos hj, Tm]
        congr 2
        ext <;> simp [Fin.val_rev] <;> omega
      · rw [if_neg (by omega), neg_zero, dif_neg hj]
  · have hB' : (r2 m b).val = n + m - 1 - b.val := by rw [hB, if_neg hb]
    rw [hB', show (if m + 1 ≤ (r2 m a).val ∧ (r2 m a).val < m + 1 + (n - m - 1) ∧ n + m - 1 - b.val < m then
      ExtendedEntry X ((r2 m a).val - m - 1) (n + m - 1 - b.val) else 0) = 0 from if_neg (fun h => by omega), sub_zero]
    simp only [LocalCorrespondence.blk, Matrix.of_apply, dif_neg hb]

theorem mat_eq (hm : m < n) (g : x.G n) (X : Fin (n - m - 1) × Fin m → x.K) :
    (((g * ColumnBoxUnipotent n X * wG hm.le)⁻¹).val)ᵀ = (((g * wG hm.le)⁻¹).val)ᵀ * LocalCorrespondence.blk n (1 : x.G m) (Tm X) := by
  rw [← key_mat hm]
  simp only [_root_.mul_inv_rev, Units.val_mul]
  rw [show ((wG (x := x) hm.le)⁻¹).val = WmM n m from rfl, show ((ColumnBoxUnipotent (x := x) n X)⁻¹).val = 1 - ColumnBlockSum n X from rfl]
  simp only [Matrix.transpose_mul, weylMatrix_transpose hm.le]
  rw [show ((g⁻¹).val)ᵀ * WmM n m * (WmM n m * (1 - ColumnBlockSum n X)ᵀ * WmM n m) =
      ((g⁻¹).val)ᵀ * (WmM n m * WmM n m) * (1 - ColumnBlockSum n X)ᵀ * WmM n m by simp only [Matrix.mul_assoc],
    weylMatrix_sq hm.le, Matrix.mul_one, Matrix.mul_assoc]

theorem rev_det (M : Matrix (Fin n) (Fin n) x.K) (h : M.det ≠ 0) : (M.submatrix Fin.rev id).det ≠ 0 := by
  have e : M.submatrix Fin.rev id = pm Fin.rev * M := by
    refine Matrix.ext fun i j => ?_
    rw [permMatrix_mul_apply₆]; rfl
  have hp : (pm (x := x) (Fin.rev : Fin n → Fin n)) * pm Fin.rev = 1 := by
    rw [permMatrix_mul_permMatrix₂, show (Fin.rev ∘ Fin.rev : Fin n → Fin n) = id from funext Fin.rev_rev, permMatrix_id]
  have hd : (pm (x := x) (Fin.rev : Fin n → Fin n)).det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hp
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rw [e, Matrix.det_mul]
  exact mul_ne_zero hd h

theorem inv_det (h : x.G n) : (((h⁻¹).val)ᵀ).det ≠ 0 := by
  rw [Matrix.det_transpose]; exact Matrix.GeneralLinearGroup.det_ne_zero _

theorem reverseRows_mem_iff_mem_columnBox (lv : ℕ → ℕ) {J : ℕ} (X : Fin J × Fin m → x.K) :
    Tm X ∈ {u : Fin J × Fin m → x.K | ∀ p, ‖u p‖ ≤ (x.q : ℝ) ^ (fun i : Fin J => lv (Fin.rev i).val) p.1} ↔
      X ∈ ColumnBox x lv J m := by
  change (∀ p : Fin J × Fin m, ‖Tm X p‖ ≤ (x.q : ℝ) ^ lv (Fin.rev p.1).val) ↔
    ∀ p : Fin J × Fin m, ‖X p‖ ≤ (x.q : ℝ) ^ lv p.1.val
  constructor
  · intro h p
    have := h (Fin.rev p.1, p.2)
    simp only [Tm, norm_neg, Fin.rev_rev] at this
    exact this
  · intro h p
    show ‖-X (Fin.rev p.1, p.2)‖ ≤ _
    rw [norm_neg]
    exact h (Fin.rev p.1, p.2)

theorem integral_comp_reverseRows (D : LocalCorrespondence.Ms x) {J : ℕ} (G : (Fin J × Fin m → x.K) → ℂ) :
    ∫ X, G (Tm X) ∂mu D (Fin J × Fin m) = ∫ u, G u ∂mu D (Fin J × Fin m) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  have : D.dx.IsNegInvariant := inferInstance
  let e : Fin J × Fin m ≃ Fin J × Fin m := Equiv.prodCongr Fin.revPerm (Equiv.refl _)
  have hΦ := measurePreserving_piCongrLeft (fun _ : Fin J × Fin m => D.dx) e
  have hT : ∀ X, Tm X = -(MeasurableEquiv.piCongrLeft (fun _ : Fin J × Fin m => x.K) e X) := fun X => by
    funext p
    obtain ⟨s, rfl⟩ := e.surjective p
    rw [Pi.neg_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    simp [Tm, e]
  simp only [hT]
  rw [hΦ.integral_comp' (fun Y => G (-Y)), integral_neg_eq_self]

set_option maxHeartbeats 800000 in
theorem smooth_eq (D : LocalCorrespondence.Ms x) (hm : m < n) (lv : ℕ → ℕ) (V : x.G n → ℂ)
    (hF : Continuous (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V))) (g : x.G n) :
    LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde (boxSmoothing D n m (fun i => lv (Fin.rev i).val) V)) g =
      iteratedColumnAverage D n m lv (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V)) g := by
  have : D.dx.IsAddHaarMeasure := D.haar
  unfold iteratedColumnAverage
  rw [fold_eq D lv hF, weylTranslate_apply hm.le]
  set P := (((g * wG hm.le)⁻¹).val)ᵀ.submatrix Fin.rev id with hP
  have hPd : P.det ≠ 0 := rev_det _ (inv_det _)
  have e1 : LocalCorrespondence.tilde (boxSmoothing D n m (fun i => lv (Fin.rev i).val) V) (g * wG hm.le) =
      ∫ u, {u : Fin (n - m - 1) × Fin m → x.K | ∀ p, ‖u p‖ ≤ (x.q : ℝ) ^ (fun i : Fin (n - m - 1) => lv (Fin.rev i).val) p.1}.indicator
        (fun u => LocalCorrespondence.ev V (P * LocalCorrespondence.blk n (1 : x.G m) u)) u ∂mu D (Fin (n - m - 1) × Fin m) := by
    show LocalCorrespondence.ev _ P = _
    rw [LocalCorrespondence.ev, dif_pos hPd, boxSmoothing, integral_indicator]
    · rfl
    · refine IsClosed.measurableSet ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p => isClosed_le (continuous_norm.comp (continuous_apply p)) continuous_const
  rw [e1, ← integral_comp_reverseRows D]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  dsimp only
  by_cases hX : X ∈ ColumnBox x lv (n - m - 1) m
  · rw [Set.indicator_of_mem ((reverseRows_mem_iff_mem_columnBox lv X).2 hX), Set.indicator_of_mem hX, weylTranslate_apply hm.le]
    show _ = LocalCorrespondence.ev V ((((g * ColumnBoxUnipotent n X * wG hm.le)⁻¹).val)ᵀ.submatrix Fin.rev id)
    rw [mat_eq hm, hP]
    rfl
  · rw [Set.indicator_of_notMem (fun h => hX ((reverseRows_mem_iff_mem_columnBox lv X).1 h)), Set.indicator_of_notMem hX]

end ArtinGaloisProofs.ColumnSmoothingIdentity
