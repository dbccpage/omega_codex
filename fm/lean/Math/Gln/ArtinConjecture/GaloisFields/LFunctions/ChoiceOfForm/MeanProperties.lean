import Gln.ArtinConjecture.GaloisFields.LFunctions.ChoiceOfForm.SecondMoments
set_option autoImplicit false
open MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Pick
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

structure Short52 (W : TowerWithFamilies B) (i : W.Fam) (l : ℝ) : Prop where
  one : 1 ≤ l
  bound : ∀ {ι : Type} (J : Finset ι) (v : ι → W.Pt i → ℂ), (∀ t ∈ J, v t ∈ W.Len i l) → ∀ o₀ : W.Ω i,
    ArtinGalois.A9.MassWeightedMean W i (fun z => ∑ t ∈ J, ‖v t z‖ ^ 2) ≤ 2 * ∫ g, ∑ t ∈ J, ‖v t (o₀, g)‖ ^ 2 ∂W.μK

theorem liftK (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hW : W.Ax c) {l : ℝ} {f : W.K → ℂ} (hf : f ∈ W.LenK i l) :
    IsBoundedMeasurable₂ f ∧ (fun z : W.Pt i => f z.2) ∈ W.Len i l := by
  obtain ⟨-, hPi⟩ := hP B c W hW.pl hW.a3
  obtain ⟨-, -, -, hK, -⟩ := hPi i
  exact ⟨⟨(hK l f hf).1, (hK l f hf).2.1⟩, (hK l f hf).2.2.2.1⟩

theorem pick_step_two (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hW : W.Ax c) (o₀ : W.Ω i) {l l' M : ℝ} (hS : Short52 W i l) (hl : l' ≤ l) (J : Finset ℤ)
    (P : ℤ → ℤ → W.K → ℂ) (hL : ∀ t t', P t t' ∈ W.LenK i l') (hM : 0 < M)
    (h8 : ∀ t t', ∫ g, ‖P t t' g‖ ^ 8 ∂W.μK ≤ M ^ 8) :
    ArtinGalois.A9.MassWeightedMean W i (fun z => ∑ t ∈ J, ∑ t' ∈ J, ‖P t t' z.2‖ ^ 2) ≤ 4 * (J.card : ℝ) ^ 2 * M ^ 2 := by
  obtain ⟨hpr, hPi⟩ := hP B c W hW.pl hW.a3
  have := hpr
  have h := hS.bound (J ×ˢ J) (fun q z => P q.1 q.2 z.2)
    (fun q _ => (hPi i).2.1 hl (liftK hP hW (hL q.1 q.2)).2) o₀
  have hi : ∀ q ∈ J ×ˢ J, Integrable (fun g => ‖P q.1 q.2 g‖ ^ 2) W.μK := fun q _ => (liftK hP hW (hL q.1 q.2)).1.int_pow 2
  refine le_trans (le_of_eq ?_) (le_trans h ?_)
  · exact congrArg (ArtinGalois.A9.MassWeightedMean W i) (funext fun z => (Finset.sum_product J J fun q => ‖P q.1 q.2 z.2‖ ^ 2).symm)
  rw [integral_finset_sum (μ := W.μK) (J ×ˢ J) (f := fun q g => ‖P q.1 q.2 g‖ ^ 2) hi]
  have hb : ∑ q ∈ J ×ˢ J, ∫ g, ‖P q.1 q.2 g‖ ^ 2 ∂W.μK ≤ ∑ _q ∈ J ×ˢ J, 2 * M ^ 2 :=
    Finset.sum_le_sum fun q _ => int2 (μ := W.μK) (f := P q.1 q.2) (liftK hP hW (hL q.1 q.2)).1 hM (h8 q.1 q.2)
  rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul] at hb
  linarith

theorem mean_matrix_product_sq_le (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hPt : ArtinGalois.MeanValueSeriesProperties.Point) (hW : W.Ax c) (o₀ : W.Ω i) (J : Finset ℤ) (hJ : J.Nonempty)
    (P : ℤ → ℤ → W.K → ℂ) {Y M R : ℝ} (hL : ∀ t t', P t t' ∈ W.LenK i Y) (hM : 0 < M)
    (h8 : ∀ t t', ∫ g, ‖P t t' g‖ ^ 8 ∂W.μK ≤ M ^ 8) (hsym : ∀ t t' g, P t' t g = conj (P t t' g)) (Q : ℤ → W.Pt i → ℂ)
    (hQ : ∀ g : ℤ → ℤ → W.Pt i → ℂ, (∀ t t', g t t' ∈ W.Len i (Y ^ 4) ∧ W.nrm i 2 (g t t') ≤ 1) →
      ∑ t ∈ J, ∑ t' ∈ J, ‖W.E i fun z => g t t' z * Q t z * conj (Q t' z)‖ ≤ R) :
    ArtinGalois.A9.MassWeightedMean W i (fun z => ∑ t ∈ J, ∑ t' ∈ J, ‖∑ s ∈ J, P t s z.2 * Q s z * P s t' z.2‖ ^ 2) ≤
      (J.card : ℝ) ^ 2 * M ^ 4 * R := by
  obtain ⟨hpr, hPi⟩ := hP B c W hW.pl hW.a3
  have := hpr
  obtain ⟨-, -, -, hK, -⟩ := hPi i
  have hν : 0 < (J.card : ℝ) ^ 2 * M ^ 4 := by
    have : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
    exact mul_pos (pow_pos this 2) (pow_pos hM 4)
  refine pick_step_three hW J P Q hsym hν (hQ (fun s s' z => conj (∑ t ∈ J, P s t z.2 * conj (P s' t z.2)) *
        (∑ t ∈ J, P s t z.2 * conj (P s' t z.2)) / (((J.card : ℝ) ^ 2 * M ^ 4 : ℝ) : ℂ)) fun s s' => ⟨?_, ?_⟩)
  · have hA : ∑ t ∈ J, P s t * star (P s' t) ∈ W.LenK i (Y * Y) := Submodule.sum_mem _ fun t _ =>
      (hK _ _ (hL s t)).2.2.2.2 Y _ (hK _ _ (hL s' t)).2.2.1
    have hg := (hK _ _ (hK _ _ hA).2.2.1).2.2.2.2 (Y * Y) _ hA
    have hg' := Submodule.smul_mem _ ((((J.card : ℝ) ^ 2 * M ^ 4 : ℝ) : ℂ)⁻¹) (hK _ _ hg).2.2.2.1
    rw [show Y ^ 4 = Y * Y * (Y * Y) by ring]
    convert hg' using 1
    funext z
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.star_apply, Finset.sum_apply, smul_eq_mul, RCLike.star_def]
    ring
  · rw [nrm2 hPt hW o₀]
    have e : ∀ z : ℂ, ‖z / (((J.card : ℝ) ^ 2 * M ^ 4 : ℝ) : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / ((J.card : ℝ) ^ 2 * M ^ 4) ^ 2 := fun z => by
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
    simp only [e]
    rw [integral_div, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hν.le, div_le_one hν]
    exact sqrt_integral_sq_le_card_sq_mul_pow_four J (P s) (P s') (fun t _ => (liftK hP hW (hL s t)).1) (fun t _ => (liftK hP hW (hL s' t)).1)
      fun t _ => ⟨h8 s t, h8 s' t⟩

def dv (J : Finset ℤ) (P : ℤ → ℤ → W.K → ℂ) (lw : ℤ → ℝ) (w : ℤ → W.Pt i → ℂ) (t : ℤ) (z : W.Pt i) : ℂ :=
  (∑ t' ∈ J, P t t' z.2 * lw t' * w t' z) - lw t * w t z

theorem pick_step_four (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hW : W.Ax c) (o₀ : W.Ω i) {l Y Lw A X : ℝ} (hS : Short52 W i l) (hY : 1 ≤ Y) (hLw : 1 ≤ Lw)
    (hl : Y * Lw ≤ l) (hA : 0 ≤ A) (hX : 0 < X) (J : Finset ℤ) (P : ℤ → ℤ → W.K → ℂ) (lw : ℤ → ℝ) (w : ℤ → W.Pt i → ℂ)
    (hL : ∀ t t', P t t' ∈ W.LenK i Y) (hw : ∀ t ∈ J, w t ∈ W.Len i Lw)
    (h81 : Real.sqrt (∫ g, ∑ t ∈ J, ‖dv J P lw w t (o₀, g)‖ ^ 2 ∂W.μK) ≤
      A * Real.sqrt (∫ g, ∑ t ∈ J, ‖(lw t : ℂ) * w t (o₀, g)‖ ^ 2 ∂W.μK) + 1 / X) :
    0 < A * (⨆ z, Real.sqrt (∑ t ∈ J, ‖(lw t : ℂ) * w t z‖ ^ 2)) + 1 / X ∧
    ArtinGalois.A9.MassWeightedMean W i (fun z => ∑ t ∈ J, ‖dv J P lw w t z‖ ^ 2) ≤
      2 * (A * (⨆ z, Real.sqrt (∑ t ∈ J, ‖(lw t : ℂ) * w t z‖ ^ 2)) + 1 / X) ^ 2 := by
  obtain ⟨hpr, hPi⟩ := hP B c W hW.pl hW.a3
  obtain ⟨-, hmono, -, -, hLen, -⟩ := hPi i
  have hw' : ∀ t ∈ J, (fun z => (lw t : ℂ) * w t z) ∈ W.Len i Lw := fun t ht => Submodule.smul_mem _ (lw t : ℂ) (hw t ht)
  have hd : ∀ t ∈ J, dv J P lw w t ∈ W.Len i l := by
    intro t ht
    have h1 : (∑ t' ∈ J, (fun z : W.Pt i => P t t' z.2) * fun z => (lw t' : ℂ) * w t' z) ∈ W.Len i l :=
      Submodule.sum_mem _ fun t' ht' => hmono hl ((hLen Y _ (liftK hP hW (hL t t')).2).2.2.2.2.2 Lw _ (hw' t' ht')).1
    have h2 := Submodule.sub_mem _ h1 (hmono ((le_mul_of_one_le_left (by linarith) hY).trans hl) (hw' t ht))
    convert h2 using 1
    funext z
    simp [dv, Finset.sum_apply, mul_assoc]
  have hsup := sqrt_int_le_iSup hP hW o₀ J (fun t z => (lw t : ℂ) * w t z) hw'
  have h0 : 0 ≤ ⨆ z, Real.sqrt (∑ t ∈ J, ‖(lw t : ℂ) * w t z‖ ^ 2) := Real.iSup_nonneg fun z => Real.sqrt_nonneg _
  have hpos : 0 < A * (⨆ z, Real.sqrt (∑ t ∈ J, ‖(lw t : ℂ) * w t z‖ ^ 2)) + 1 / X := by positivity
  refine ⟨hpos, (hS.bound J _ hd o₀).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)⟩
  refine (Real.sqrt_le_left hpos.le).1 (h81.trans ?_)
  linarith [mul_le_mul_of_nonneg_left hsup hA]

theorem moment (hW : W.Ax c) (f : W.Pt i → ℂ) {a b : ℝ} (ha : 0 < a) (m : ℕ)
    (h : ArtinGalois.A9.MassWeightedMean W i (fun z => ‖f z‖ ^ (2 * m)) ≤ b) :
    ArtinGalois.A9.MassWeightedMean W i (fun z => (‖f z‖ / a) ^ (2 * m)) ≤ b / a ^ (2 * m) := by
  simp only [div_pow, Er_div_const]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem le_of_pow_le_one {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) {m : ℕ} (hm : m ≠ 0) (h : (x / a) ^ (2 * m) ≤ 1) : x ≤ a := by
  rw [pow_le_one_iff_of_nonneg (by positivity) (by omega), div_le_one ha] at h
  exact h

end ArtinGaloisProofs.A6Pick
