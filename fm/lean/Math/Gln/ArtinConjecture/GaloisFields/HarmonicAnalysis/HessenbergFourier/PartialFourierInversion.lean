import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.UniformlyLocallyConstant
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix
open scoped Classical NNReal
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
namespace ArtinGaloisProofs.HessenbergFourierIdentity
variable {x : LocalCorrespondence.LF}

theorem psi_norm (D : LocalCorrespondence.Ms x) (a : x.K) : ‖(D.ψ a : ℂ)‖ = 1 := Circle.norm_coe _

theorem psi_add (D : LocalCorrespondence.Ms x) (a b : x.K) : (D.ψ (a + b) : ℂ) = D.ψ a * D.ψ b := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

theorem psi_cont (D : LocalCorrespondence.Ms x) : Continuous fun a : x.K => (D.ψ a : ℂ) :=
  continuous_subtype_val.comp D.cont

theorem hat_zero (D : LocalCorrespondence.Ms x) {r : ℕ} (f : (Fin r → x.K) → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ y y0, ‖y0‖ < δ → f (y + y0) = f y) {a : x.K} (ha : D.ψ a ≠ 1) (w : Fin r → x.K)
    (hw : ‖a‖ / δ < ‖w‖) :
    ∫ y, f y * (D.ψ (-(∑ i, y i * w i)) : ℂ) ∂ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r) = 0 := by
  have := D.haar
  obtain ⟨i, hi⟩ : ∃ i, ‖w‖ = ‖w i‖ := by
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖)
      (by
        by_contra h
        simp only [Finset.univ_nonempty_iff, not_nonempty_iff] at h
        have : ‖w‖ = 0 := by simp [Subsingleton.elim w 0]
        rw [this] at hw
        exact absurd hw (not_lt.2 (div_nonneg (norm_nonneg _) hδ.le)))
    exact ⟨i, le_antisymm (pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2 fun j => hi j (Finset.mem_univ _))
      (norm_le_pi_norm w i)⟩
  have wpos : 0 < ‖w i‖ := hi ▸ lt_of_le_of_lt (div_nonneg (norm_nonneg _) hδ.le) hw
  have w0 : w i ≠ 0 := norm_pos_iff.1 wpos
  set c : x.K := -a / w i
  set y0 : Fin r → x.K := Pi.single i c
  have hy0 : ‖y0‖ < δ := by
    have : ‖y0‖ = ‖c‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun j => by by_cases h : j = i <;> simp [y0, h])
      (by simpa [y0] using norm_le_pi_norm y0 i)
    rw [this, norm_div, norm_neg, div_lt_iff₀ wpos, ← hi]
    rwa [div_lt_iff₀ hδ, mul_comm] at hw
  have key : (∫ y, f y * (D.ψ (-(∑ i, y i * w i)) : ℂ) ∂ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r)) =
      (D.ψ a : ℂ) * ∫ y, f y * (D.ψ (-(∑ i, y i * w i)) : ℂ) ∂ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r) := by
    have e := integral_add_right_eq_self (μ := ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r))
      (fun y => f y * (D.ψ (-(∑ i, y i * w i)) : ℂ)) y0
    conv_lhs => rw [← e]
    rw [← integral_const_mul]
    congr 1; funext y
    rw [hu y y0 hy0]
    have s : -(∑ j, (y + y0) j * w j) = -(∑ j, y j * w j) + a := by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, y0, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, c]
      field_simp
      ring
    rw [s, psi_add]; ring
  have : ((D.ψ a : ℂ) - 1) * (∫ y, f y * (D.ψ (-(∑ i, y i * w i)) : ℂ) ∂ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r)) = 0 := by
    rw [sub_mul, ← key]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (Circle.coe_inj.1 (by rw [sub_eq_zero.1 h]; rfl)) ha
  · exact h

theorem psi_meas (D : LocalCorrespondence.Ms x) {r : ℕ} :
    Measurable fun z : (Fin r → x.K) × (Fin r → x.K) => (D.ψ (-(∑ i, z.1 i * z.2 i)) : ℂ) :=
  ((psi_cont D).comp (continuous_neg.comp (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)))).measurable

theorem psi_meas' (D : LocalCorrespondence.Ms x) {r : ℕ} (e : Fin r → x.K) :
    Measurable fun w : Fin r → x.K => (D.ψ (e ⬝ᵥ w) : ℂ) :=
  ((psi_cont D).comp (continuous_const.dotProduct continuous_id)).measurable

set_option maxHeartbeats 800000 in
theorem par_inv (D : LocalCorrespondence.Ms x) {r : ℕ} {H : Type} [MeasurableSpace H] (μH : Measure H) [SigmaFinite μH]
    (Ψ : (Fin r → x.K) → H → ℂ)
    (hlc : ∀ h, IsLocallyConstant fun y => Ψ y h) (hcs : ∀ h, HasCompactSupport fun y => Ψ y h)
    (hm : Measurable fun p : (Fin r → x.K) × H => Ψ p.1 p.2)
    {C R : ℝ} (hC : 0 ≤ C) (hb : ∀ y h, ‖Ψ y h‖ ≤ C) (hR : ∀ y h, Ψ y h ≠ 0 → ‖y‖ ≤ R)
    {A : Set H} (hA : MeasurableSet A) (hA' : μH A ≠ ⊤) (hAs : ∀ y h, Ψ y h ≠ 0 → h ∈ A)
    {δ : ℝ} (hδ : 0 < δ) (hu : ∀ y y0 h, ‖y0‖ < δ → Ψ (y + y0) h = Ψ y h) (e : Fin r → x.K) :
    ∫ w, (∫ p, Ψ p.1 p.2 * (D.ψ (-(∑ i, p.1 i * w i)) : ℂ) ∂(ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r)).prod μH) *
      (D.ψ (e ⬝ᵥ w) : ℂ) ∂ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r) = ∫ h, Ψ e h ∂μH := by
  have := D.haar
  obtain ⟨a, ha⟩ : ∃ a, D.ψ a ≠ 1 := by
    by_contra h
    exact D.ne (DFunLike.ext _ _ fun a => by rw [AddChar.one_apply]; by_contra ha; exact h ⟨a, ha⟩)
  have ball_m : ∀ t : ℝ, MeasurableSet {y : Fin r → x.K | ‖y‖ ≤ t} := fun t =>
    (isClosed_le continuous_norm continuous_const).measurableSet
  have ball_f : ∀ t : ℝ, (ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r)) {y : Fin r → x.K | ‖y‖ ≤ t} ≠ ⊤ := fun t =>
    (SymplecticTransfer.vec_ball_compact (F := x.F) (v := x.v) t).measure_lt_top.ne
  let BY : Set (Fin r → x.K) := {y | ‖y‖ ≤ R}
  let BW : Set (Fin r → x.K) := {w | ‖w‖ ≤ ‖a‖ / δ}
  have h1 : Measurable fun q : ((Fin r → x.K) × H) × (Fin r → x.K) => Ψ q.2 q.1.2 :=
    hm.comp (f := fun q : ((Fin r → x.K) × H) × (Fin r → x.K) => (q.2, q.1.2)) (by fun_prop)
  have h2 : Measurable fun q : ((Fin r → x.K) × H) × (Fin r → x.K) => (D.ψ (-(∑ i, q.2 i * q.1.1 i)) : ℂ) :=
    (psi_meas D).comp (f := fun q : ((Fin r → x.K) × H) × (Fin r → x.K) => (q.2, q.1.1)) (by fun_prop)
  have hmF : Measurable fun q : ((Fin r → x.K) × H) × (Fin r → x.K) =>
      Ψ q.2 q.1.2 * (D.ψ (-(∑ i, q.2 i * q.1.1 i)) : ℂ) := h1.mul h2
  let I : (Fin r → x.K) → H → ℂ := fun w h => ∫ y, Ψ y h * (D.ψ (-(∑ i, y i * w i)) : ℂ) ∂(ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r))
  have hIm : StronglyMeasurable fun q : (Fin r → x.K) × H => I q.1 q.2 :=
    hmF.stronglyMeasurable.integral_prod_right'
  have hI0 : ∀ w h, I w h ≠ 0 → w ∈ BW ∧ h ∈ A := fun w h hne => by
    refine ⟨?_, ?_⟩
    · by_contra hw
      exact hne (hat_zero D (fun y => Ψ y h) hδ (fun y y0 hy => hu y y0 h hy) ha w (not_le.1 hw))
    · by_contra hh
      refine hne (integral_eq_zero_of_ae (ae_of_all _ fun y => ?_))
      have : Ψ y h = 0 := by by_contra h0; exact hh (hAs y h h0)
      simp [this]
  have hIb : ∀ w h, ‖I w h‖ ≤ C * ((ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r)) BY).toReal := fun w h => by
    have hg : Integrable (BY.indicator fun _ => C) (ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r)) :=
      (integrable_indicator_iff (ball_m R)).2 (integrableOn_const (ball_f R))
    refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun y => ?_)).trans ?_
    · rw [norm_mul, psi_norm, mul_one]
      by_cases hy : y ∈ BY
      · rw [Set.indicator_of_mem hy]; exact hb y h
      · rw [Set.indicator_of_notMem hy]
        by_contra hc
        exact hy (hR y h (fun h0 => hc (by rw [h0, norm_zero])))
    · rw [integral_indicator_const _ (ball_m R), smul_eq_mul, mul_comm]; rfl
  have hInt : Integrable (fun q : (Fin r → x.K) × H => I q.1 q.2 * (D.ψ (e ⬝ᵥ q.1) : ℂ)) ((ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r)).prod μH) := by
    refine Integrable.mono' (g := (BW ×ˢ A).indicator fun _ => C * ((ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r)) BY).toReal) ?_ ?_ ?_
    · refine (integrable_indicator_iff ((ball_m _).prod hA)).2 (integrableOn_const ?_)
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (ball_f _) hA'
    · exact hIm.aestronglyMeasurable.mul ((psi_meas' D e).comp (f := fun q : (Fin r → x.K) × H => q.1) (by fun_prop)).aestronglyMeasurable
    · refine ae_of_all _ fun q => ?_
      rw [norm_mul, psi_norm, mul_one]
      by_cases hq : I q.1 q.2 = 0
      · rw [hq, norm_zero]; exact Set.indicator_nonneg (fun _ _ => mul_nonneg hC ENNReal.toReal_nonneg) _
      · rw [Set.indicator_of_mem (Set.mk_mem_prod (hI0 _ _ hq).1 (hI0 _ _ hq).2)]; exact hIb _ _
  have hin : ∀ w, ∫ p, Ψ p.1 p.2 * (D.ψ (-(∑ i, p.1 i * w i)) : ℂ) ∂(ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin r)).prod μH = ∫ h, I w h ∂μH := fun w => by
    rw [integral_prod_symm]
    refine Integrable.mono' (g := (BY ×ˢ A).indicator fun _ => C) ?_ ?_ ?_
    · refine (integrable_indicator_iff ((ball_m _).prod hA)).2 (integrableOn_const ?_)
      rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (ball_f _) hA'
    · exact (hm.mul ((psi_meas D).comp (f := fun p : (Fin r → x.K) × H => (p.1, w)) (by fun_prop))).aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      rw [norm_mul, psi_norm, mul_one]
      by_cases hp : Ψ p.1 p.2 = 0
      · rw [hp, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hC) _
      · rw [Set.indicator_of_mem (show p ∈ BY ×ˢ A from ⟨hR _ _ hp, hAs _ _ hp⟩)]; exact hb _ _
  simp_rw [hin, ← integral_mul_const]
  rw [integral_integral_swap hInt]
  congr 1; funext h
  exact ArtinGaloisProofs.WhittakerUnipotentIntegral₂.inversion D (hlc h) (hcs h) e

end ArtinGaloisProofs.HessenbergFourierIdentity
