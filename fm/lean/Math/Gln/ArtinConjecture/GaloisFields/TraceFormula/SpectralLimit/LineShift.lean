import Mathlib
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.RectangleResidue
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SpectralSideMean

def lineC {m : ℕ} (c : Fin m → ℝ) (t : Fin m → ℝ) : Fin m → ℂ := fun a => (c a : ℂ) + (t a : ℂ) * I

theorem isOpen_strip (a b : ℝ) : IsOpen {z : ℂ | a < z.re ∧ z.re < b} :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem shift1 (F : ℂ → ℂ) (a b δ : ℝ) (hab : a ≤ b) (hδ : 0 < δ)
    (hd : DifferentiableOn ℂ F {z : ℂ | a - δ < z.re ∧ z.re < b + δ})
    (w : ℝ → ℝ) (hw : Integrable w) (hw0 : Tendsto w (cocompact ℝ) (𝓝 0))
    (hb : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖F z‖ ≤ w z.im) :
    ∫ t : ℝ, F (b + t * I) = ∫ t : ℝ, F (a + t * I) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; rfl
  set z₀ : ℂ := (((a + b) / 2 : ℝ) : ℂ) with hz₀def
  have hz₀ : z₀.re = (a + b) / 2 := by simp [z₀]
  have hz₀i : z₀.im = 0 := by simp [z₀]
  have han : AnalyticOnNhd ℂ (fun z => F z * (z - z₀)) {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := by
    have h1 : DifferentiableOn ℂ (fun z => F z * (z - z₀)) {z : ℂ | a - δ < z.re ∧ z.re < b + δ} :=
      hd.mul (differentiableOn_id.sub_const z₀)
    refine (h1.analyticOnNhd (isOpen_strip _ _)).mono ?_
    intro z hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have key := ArtinGalois.MeanValueTheory.vShift_holds (fun z => F z * (z - z₀)) a b z₀ 0 w (by rw [hz₀]; linarith)
    (by rw [hz₀]; linarith) han hw hw0 ?bd (by simp)
  · have ne : ∀ x : ℝ, x ≠ (a + b) / 2 → ∀ t : ℝ, (x : ℂ) + t * I - z₀ ≠ 0 := by
      intro x hx t h0
      have := congrArg Complex.re h0
      simp [z₀] at this
      exact hx (by linarith)
    have e : ∀ x : ℝ, x ≠ (a + b) / 2 →
        (fun t : ℝ => F (x + t * I) * (x + t * I - z₀) / (x + t * I - z₀)) = fun t : ℝ => F (x + t * I) := by
      intro x hx; funext t; exact mul_div_cancel_right₀ _ (ne x hx t)
    rw [e b (by intro h'; linarith), e a (by intro h'; linarith)] at key
    simpa using key
  case bd =>
    intro z hz1 hz2 _
    by_cases hz : z = z₀
    · subst hz; simp only [sub_self, div_zero, norm_zero]
      exact (norm_nonneg _).trans (hb _ hz1 hz2)
    · rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hz)]; exact hb z hz1 hz2


theorem shift_coord {m : ℕ} (F : (Fin (m + 1) → ℂ) → ℂ) (k : Fin (m + 1)) (c : Fin (m + 1) → ℝ)
    (a b δ K : ℝ) (hab : a ≤ b) (hδ : 0 < δ) (w : ℝ → ℝ) (hw : Integrable w)
    (hw0 : Tendsto w (cocompact ℝ) (𝓝 0))
    (hd : ∀ t' : Fin m → ℝ, DifferentiableOn ℂ (fun z => F (Function.update (lineC c (k.insertNth 0 t')) k z))
      {z : ℂ | a - δ < z.re ∧ z.re < b + δ})
    (hc : ∀ s ∈ ({a, b} : Set ℝ), Continuous fun t => F (lineC (Function.update c k s) t))
    (hb : ∀ (t' : Fin m → ℝ) (z : ℂ), a ≤ z.re → z.re ≤ b →
      ‖F (Function.update (lineC c (k.insertNth 0 t')) k z)‖ ≤ K * w z.im * ∏ j, w (t' j)) :
    ∫ t, F (lineC (Function.update c k b) t) = ∫ t, F (lineC (Function.update c k a) t) := by
  have hupd : ∀ (s x : ℝ) (t' : Fin m → ℝ), lineC (Function.update c k s) (k.insertNth x t') =
      Function.update (lineC c (k.insertNth 0 t')) k ((s : ℂ) + (x : ℂ) * I) := by
    intro s x t'; funext j
    rcases eq_or_ne j k with rfl | hj
    · simp [lineC]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      simp [lineC, Fin.insertNth_apply_succAbove]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) k).symm
  have hI : ∀ s ∈ ({a, b} : Set ℝ), ∫ t, F (lineC (Function.update c k s) t) =
      ∫ y : Fin m → ℝ, ∫ x : ℝ, F (Function.update (lineC c (k.insertNth 0 y)) k ((s : ℂ) + (x : ℂ) * I)) := by
    intro s hs
    have hs' : a ≤ s ∧ s ≤ b := by
      rcases hs with rfl | rfl
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hab, le_rfl⟩
    rw [volume_pi, ← hmp.integral_comp']
    have e2 : ∀ p : ℝ × (Fin m → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm p =
        k.insertNth p.1 p.2 := fun p => rfl
    simp only [e2]
    have hint : Integrable (fun p : ℝ × (Fin m → ℝ) => F (lineC (Function.update c k s) (k.insertNth p.1 p.2)))
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin m => (volume : Measure ℝ))) := by
      refine Integrable.mono' ((hw.const_mul K).mul_prod (Integrable.fintype_prod (fun _ => hw))) ?_ ?_
      · exact ((hc s hs).measurable.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm.measurable).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun p => ?_
        rw [hupd]
        have := hb p.2 ((s : ℂ) + (p.1 : ℂ) * I) (by simpa using hs'.1) (by simpa using hs'.2)
        simpa [mul_assoc] using this
    rw [integral_prod_symm _ hint]
    simp only [hupd, ← volume_pi]
  rw [hI b (by simp), hI a (by simp)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have := shift1 (fun z => F (Function.update (lineC c (k.insertNth 0 y)) k z)) a b δ hab hδ (hd y)
    (fun x => K * w x * ∏ j, w (y j)) ((hw.const_mul K).mul_const _) ?_ ?_
  · simpa using this
  · have := (hw0.const_mul K).mul_const (∏ j, w (y j)); simpa using this
  · intro z h1 h2; exact hb y z h1 h2

theorem shift_box {m : ℕ} (F : (Fin m → ℂ) → ℂ) (lo hi δ K : ℝ) (hδ : 0 < δ) (w : ℝ → ℝ) (hw : Integrable w)
    (hw0 : Tendsto w (cocompact ℝ) (𝓝 0))
    (hd : ∀ u : Fin m → ℂ, (∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi) → ∀ k,
      DifferentiableOn ℂ (fun z => F (Function.update u k z)) {z : ℂ | lo - δ < z.re ∧ z.re < hi + δ})
    (hc : ContinuousOn F {u | ∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi})
    (hb : ∀ u : Fin m → ℂ, (∀ a, lo ≤ (u a).re ∧ (u a).re ≤ hi) → ‖F u‖ ≤ K * ∏ a, w (u a).im)
    (σ σ' : ℝ) (h1 : lo ≤ σ ∧ σ ≤ hi) (h2 : lo ≤ σ' ∧ σ' ≤ hi) :
    ∫ t : Fin m → ℝ, F (fun a => (σ : ℂ) + t a * I) = ∫ t : Fin m → ℝ, F (fun a => (σ' : ℂ) + t a * I) := by
  wlog hle : σ ≤ σ' generalizing σ σ'
  · exact (this σ' σ h2 h1 (le_of_lt (not_le.mp hle))).symm
  cases m with
  | zero => congr 1; funext t; congr 1; funext a; exact a.elim0
  | succ m =>
  let c : ℕ → Fin (m + 1) → ℝ := fun j a => if (a : ℕ) < j then σ' else σ
  have hcbox : ∀ j a, lo ≤ c j a ∧ c j a ≤ hi := by
    intro j a; simp only [c]; split_ifs <;> assumption
  have hcont : ∀ j, Continuous fun t => F (lineC (c j) t) := by
    intro j
    refine hc.comp_continuous (continuous_pi fun a => ?_) (fun t a => ?_)
    · exact continuous_const.add ((continuous_ofReal.comp (continuous_apply a)).mul continuous_const)
    · simpa [lineC] using hcbox j a
  have step : ∀ j, j < m + 1 → ∫ t, F (lineC (c (j + 1)) t) = ∫ t, F (lineC (c j) t) := by
    intro j hj
    set k : Fin (m + 1) := ⟨j, hj⟩
    have e1 : Function.update (c j) k σ' = c (j + 1) := by
      funext a; rcases eq_or_ne a k with rfl | ha
      · simp [c, k]
      · rw [Function.update_of_ne ha]; simp only [c]
        have : (a : ℕ) ≠ j := fun h => ha (Fin.ext h)
        by_cases h' : (a : ℕ) < j
        · simp [h', Nat.lt_succ_of_lt h']
        · have : ¬ (a : ℕ) < j + 1 := by omega
          simp [h', this]
    have e0 : Function.update (c j) k σ = c j := by
      funext a; rcases eq_or_ne a k with rfl | ha
      · simp [c, k]
      · rw [Function.update_of_ne ha]
    rw [← e1]
    conv_rhs => rw [← e0]
    refine shift_coord F k (c j) σ σ' δ K hle hδ w hw hw0 ?_ ?_ ?_
    · intro t'
      refine (hd _ (fun a => ?_) k).mono ?_
      · simpa [lineC] using hcbox j a
      · intro z hz; exact ⟨by linarith [hz.1, h1.1], by linarith [hz.2, h2.2]⟩
    · intro s hs
      rcases hs with rfl | rfl
      · rw [e0]; exact hcont j
      · rw [e1]; exact hcont (j + 1)
    · intro t' z hz1 hz2
      have hu : ∀ a, lo ≤ ((Function.update (lineC (c j) (k.insertNth 0 t')) k z) a).re ∧
          ((Function.update (lineC (c j) (k.insertNth 0 t')) k z) a).re ≤ hi := by
        intro a; rcases eq_or_ne a k with rfl | ha
        · simp only [Function.update_self]; exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
        · rw [Function.update_of_ne ha]; simpa [lineC] using hcbox j a
      have := hb _ hu
      rw [Fin.prod_univ_succAbove _ k] at this
      simp only [Function.update_self] at this
      have e3 : ∀ j' : Fin m, (Function.update (lineC (c j) (k.insertNth 0 t')) k z (k.succAbove j')).im = t' j' := by
        intro j'
        rw [Function.update_of_ne (Fin.succAbove_ne k j')]
        simp [lineC, Fin.insertNth_apply_succAbove]
      simp only [e3] at this
      simpa [mul_assoc] using this
  have chain : ∀ j, j ≤ m + 1 → ∫ t, F (lineC (c j) t) = ∫ t, F (lineC (c 0) t) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [step j (by omega), ih (by omega)]
  have hc0 : c 0 = fun _ => σ := by funext a; simp [c]
  have hcm : c (m + 1) = fun _ => σ' := by funext a; simp [c, a.isLt]
  have := chain (m + 1) le_rfl
  rw [hcm, hc0] at this
  exact this.symm

end ArtinGaloisProofs.SpectralSideMean
