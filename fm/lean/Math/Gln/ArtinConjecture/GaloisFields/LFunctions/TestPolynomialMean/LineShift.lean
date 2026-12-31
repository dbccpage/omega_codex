import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.LineShift
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.MeanTestStrip

def strip (m : ℕ) (a b : ℝ) : Set (Fin m → ℂ) := {u | ∀ j, a ≤ (u j).re ∧ (u j).re ≤ b}

theorem w2 (x : ℝ) : (1 + |x|) ^ (-2 : ℝ) ≤ (1 + x ^ 2)⁻¹ := by
  have h1 : (0 : ℝ) < 1 + |x| := by positivity
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1.le, Real.rpow_natCast]
  apply inv_anti₀ (by positivity)
  nlinarith [abs_nonneg x, sq_abs x]

theorem w2_pos (x : ℝ) : 0 < (1 + |x|) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _

theorem w2_int : Integrable fun x : ℝ => (1 + |x|) ^ (-2 : ℝ) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  simpa [Real.norm_eq_abs] using this

theorem integrable_prod_one_add_abs_rpow_neg_two (m : ℕ) : Integrable fun t : Fin m → ℝ => ∏ j, (1 + |t j|) ^ (-2 : ℝ) :=
  Integrable.fintype_prod (f := fun _ x => (1 + |x|) ^ (-2 : ℝ)) (fun _ => w2_int)

theorem cons_c1 {m : ℕ} (v : Fin m → ℂ) : Continuous (fun w : ℂ => (Fin.cons w v : Fin (m + 1) → ℂ)) := by
  refine continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]; fun_prop
  · simp only [Fin.cons_succ]; fun_prop

theorem cons_c2 {m : ℕ} (w : ℂ) : Continuous (fun v : Fin m → ℂ => (Fin.cons w v : Fin (m + 1) → ℂ)) := by
  refine continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]; fun_prop
  · simp only [Fin.cons_succ]; fun_prop

theorem cons_c {m : ℕ} (x y : ℝ) : Continuous fun p : ℝ × (Fin m → ℝ) =>
    (Fin.cons ((x : ℂ) + p.1 * I) (fun j => (y : ℂ) + p.2 j * I) : Fin (m + 1) → ℂ) := by
  refine continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]; fun_prop
  · simp only [Fin.cons_succ]; fun_prop

theorem cons_strip {m : ℕ} {a b : ℝ} {w : ℂ} {v : Fin m → ℂ} (hw : a ≤ w.re ∧ w.re ≤ b) (hv : v ∈ strip m a b) :
    (Fin.cons w v : Fin (m + 1) → ℂ) ∈ strip (m + 1) a b := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa using hw
  · simpa using hv j

theorem line_strip {m : ℕ} {a b x : ℝ} (hx : a ≤ x ∧ x ≤ b) (t : Fin m → ℝ) :
    (fun j => (x : ℂ) + t j * I) ∈ strip m a b := fun j => by simpa using hx

theorem prod_cons {m : ℕ} (w : ℂ) (v : Fin m → ℂ) :
    ∏ j, (1 + |((Fin.cons w v : Fin (m + 1) → ℂ) j).im|) ^ (-2 : ℝ) =
      (1 + |w.im|) ^ (-2 : ℝ) * ∏ j, (1 + |(v j).im|) ^ (-2 : ℝ) := by
  rw [Fin.prod_univ_succ]; simp

theorem cons_eq_update_cons_zero {m : ℕ} (w w₀ : ℂ) (v : Fin m → ℂ) :
    (Fin.cons w v : Fin (m + 1) → ℂ) = Function.update (Fin.cons w₀ v) 0 w := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Function.update_of_ne (Fin.succ_ne_zero j)]

theorem moveLine : ∀ (m : ℕ) (Ψ : (Fin m → ℂ) → ℂ) (a b A : ℝ), a ≤ b →
    ContinuousOn Ψ (strip m a b) →
    (∀ u ∈ strip m a b, ∀ j, DifferentiableOn ℂ (fun w => Ψ (Function.update u j w)) {w | a < w.re ∧ w.re < b}) →
    (∀ u ∈ strip m a b, ‖Ψ u‖ ≤ A * ∏ j, (1 + |(u j).im|) ^ (-2 : ℝ)) →
    ∫ t : Fin m → ℝ, Ψ (fun j => (a : ℂ) + t j * I) = ∫ t : Fin m → ℝ, Ψ (fun j => (b : ℂ) + t j * I) := by
  intro m
  induction m with
  | zero =>
    intro Ψ a b A _ _ _ _
    congr 1; funext t; congr 1; funext j; exact j.elim0
  | succ m ih =>
    intro Ψ a b A hab hcS hd hB
    have hP : ∀ t : Fin (m + 1) → ℝ, 0 < ∏ j, (1 + |t j|) ^ (-2 : ℝ) :=
      fun t => Finset.prod_pos fun j _ => w2_pos _
    have hA : 0 ≤ A := by
      have h := hB _ (line_strip ⟨le_rfl, hab⟩ (fun _ => 0))
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero] at h
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (hP _)
    have hInt : ∀ x y : ℝ, a ≤ x → x ≤ b → a ≤ y → y ≤ b → Integrable (fun p : ℝ × (Fin m → ℝ) =>
        Ψ (Fin.cons ((x : ℂ) + p.1 * I) (fun j => (y : ℂ) + p.2 j * I))) (volume.prod volume) := by
      intro x y hx1 hx2 hy1 hy2
      refine Integrable.mono' ((Integrable.mul_prod w2_int (integrable_prod_one_add_abs_rpow_neg_two m)).const_mul A)
        ((hcS.comp_continuous (cons_c x y) fun p =>
          cons_strip (by simpa using And.intro hx1 hx2) (line_strip ⟨hy1, hy2⟩ _)).aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      have h := hB _ (cons_strip (w := (x : ℂ) + p.1 * I) (by simpa using And.intro hx1 hx2)
        (line_strip ⟨hy1, hy2⟩ p.2))
      rw [prod_cons] at h
      simpa [mul_assoc] using h
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have E : ∀ x : ℝ, ∫ t : Fin (m + 1) → ℝ, Ψ (fun j => (x : ℂ) + t j * I) =
        ∫ p : ℝ × (Fin m → ℝ), Ψ (Fin.cons ((x : ℂ) + p.1 * I) (fun j => (x : ℂ) + p.2 j * I))
          ∂(volume.prod volume) := by
      intro x
      rw [← hmp.integral_comp']
      congr 1; funext p; congr 1; funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hwa : a ≤ ((a : ℂ)).re ∧ ((a : ℂ)).re ≤ b := by simpa using hab
    rw [E a, E b]
    calc ∫ p : ℝ × (Fin m → ℝ), Ψ (Fin.cons ((a : ℂ) + p.1 * I) (fun j => (a : ℂ) + p.2 j * I))
          ∂(volume.prod volume)
        = ∫ t0 : ℝ, ∫ t' : Fin m → ℝ, Ψ (Fin.cons ((a : ℂ) + t0 * I) (fun j => (a : ℂ) + t' j * I)) :=
          integral_prod _ (hInt a a le_rfl hab le_rfl hab)
      _ = ∫ t0 : ℝ, ∫ t' : Fin m → ℝ, Ψ (Fin.cons ((a : ℂ) + t0 * I) (fun j => (b : ℂ) + t' j * I)) := by
          congr 1; funext t0
          have hw : a ≤ ((a : ℂ) + t0 * I).re ∧ ((a : ℂ) + t0 * I).re ≤ b := by simpa using hab
          refine ih (fun v => Ψ (Fin.cons ((a : ℂ) + t0 * I) v)) a b (A * (1 + |t0|) ^ (-2 : ℝ)) hab
            (hcS.comp (cons_c2 _).continuousOn fun v hv => cons_strip hw hv) ?_ ?_
          · intro v hv j
            simp only [Fin.cons_update]
            exact hd _ (cons_strip hw hv) j.succ
          · intro v hv
            have h := hB _ (cons_strip hw hv)
            rw [prod_cons] at h
            simpa [mul_assoc] using h
      _ = ∫ p : ℝ × (Fin m → ℝ), Ψ (Fin.cons ((a : ℂ) + p.1 * I) (fun j => (b : ℂ) + p.2 j * I))
          ∂(volume.prod volume) := (integral_prod _ (hInt a b le_rfl hab hab le_rfl)).symm
      _ = ∫ t' : Fin m → ℝ, ∫ t0 : ℝ, Ψ (Fin.cons ((a : ℂ) + t0 * I) (fun j => (b : ℂ) + t' j * I)) :=
          integral_prod_symm _ (hInt a b le_rfl hab hab le_rfl)
      _ = ∫ t' : Fin m → ℝ, ∫ t0 : ℝ, Ψ (Fin.cons ((b : ℂ) + t0 * I) (fun j => (b : ℂ) + t' j * I)) := by
          congr 1; funext t'
          set v : Fin m → ℂ := fun j => (b : ℂ) + t' j * I with hv
          have hvs : v ∈ strip m a b := line_strip ⟨hab, le_rfl⟩ t'
          have hPv : 0 ≤ ∏ j, (1 + |(v j).im|) ^ (-2 : ℝ) := Finset.prod_nonneg fun j _ => (w2_pos _).le
          refine (ArtinGaloisProofs.DeterminantLineShift.line_shift (fun w => Ψ (Fin.cons w v)) a b (A * ∏ j, (1 + |(v j).im|) ^ (-2 : ℝ)) hab
            (hcS.comp (cons_c1 v).continuousOn fun w hw => cons_strip hw hvs) ?_ ?_).symm
          · have e : (fun w => Ψ (Fin.cons w v)) = fun w => Ψ (Function.update (Fin.cons (a : ℂ) v) 0 w) := by
              funext w; rw [cons_eq_update_cons_zero w (a : ℂ) v]
            rw [e]
            exact hd _ (cons_strip hwa hvs) 0
          · intro w h1 h2
            have h := hB _ (cons_strip ⟨h1, h2⟩ hvs)
            rw [prod_cons] at h
            refine h.trans ?_
            calc A * ((1 + |w.im|) ^ (-2 : ℝ) * ∏ j, (1 + |(v j).im|) ^ (-2 : ℝ))
                ≤ A * ((1 + w.im ^ 2)⁻¹ * ∏ j, (1 + |(v j).im|) ^ (-2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w2 _) hPv) hA
              _ = _ := by ring
      _ = ∫ p : ℝ × (Fin m → ℝ), Ψ (Fin.cons ((b : ℂ) + p.1 * I) (fun j => (b : ℂ) + p.2 j * I))
          ∂(volume.prod volume) := (integral_prod_symm _ (hInt b b hab le_rfl hab le_rfl)).symm

end ArtinGaloisProofs.MeanTestStrip
