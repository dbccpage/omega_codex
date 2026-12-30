import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.GaussianDecay
set_option autoImplicit false
open MeasureTheory Set Filter Complex
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate

lemma horizontalEnds_integrable_and_bound {J : Type*} [Fintype J] (Ib : J → Set ℝ) (hIm : ∀ j, MeasurableSet (Ib j)) (L : ℝ) (hL : 0 ≤ L)
    (hIL : ∀ j, Ib j ⊆ Set.Icc (-L) L) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hn : θ * (Fintype.card J) < 1)
    {a b : ℝ} (hab : a ≤ b) (c1 c2 : J → ℝ) (e1 e2 : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (F1 F2 : (J → ℝ) → ℝ → ℂ) (Hz : (J → ℝ) → ℂ)
    (hHz : ∀ t, Hz t = -I * ((∫ x in a..b, F1 t x) - ∫ x in a..b, F2 t x))
    (hmeas : AEStronglyMeasurable Hz (volume.restrict (Set.univ.pi Ib)))
    (hF1 : ∀ t ∈ Set.univ.pi Ib, (∀ j, t j ≠ e1) → ∀ x ∈ Set.Icc a b, (∀ j, x ≠ c1 j ∧ x ≠ c2 j) →
      ‖F1 t x‖ ≤ C * (∏ j, (1 + |x - c1 j| ^ (-θ) + |x - c2 j| ^ (-θ))) * ∏ j, (1 + |t j - e1| ^ (-(1 - θ))))
    (hF2 : ∀ t ∈ Set.univ.pi Ib, (∀ j, t j ≠ e2) → ∀ x ∈ Set.Icc a b, (∀ j, x ≠ c1 j ∧ x ≠ c2 j) →
      ‖F2 t x‖ ≤ C * (∏ j, (1 + |x - c1 j| ^ (-θ) + |x - c2 j| ^ (-θ))) * ∏ j, (1 + |t j - e2| ^ (-(1 - θ)))) :
    IntegrableOn Hz (Set.univ.pi Ib) ∧
      ∫ t in Set.univ.pi Ib, ‖Hz t‖ ≤ C * (∫ x in a..b, SingularPowerMajorant (Fintype.card J) θ Finset.univ c1 c2 x) *
        ((∏ j, ∫ τ in Ib j, (1 + |τ - e1| ^ (-(1 - θ)))) + ∏ j, ∫ τ in Ib j, (1 + |τ - e2| ^ (-(1 - θ)))) := by
  have hθ0 : 0 ≤ θ := h0.le
  obtain ⟨hGi, -⟩ := integral_Gx_bound (n := Fintype.card J) hθ0 hn Finset.univ c1 c2 a b hab
  set Ix := ∫ x in a..b, SingularPowerMajorant (Fintype.card J) θ Finset.univ c1 c2 x
  have hp0 : 0 ≤ 1 - θ := by linarith
  have hp1 : 1 - θ < 1 := by linarith
  have fint : ∀ (e : ℝ) j, IntegrableOn (fun τ => 1 + |τ - e| ^ (-(1 - θ))) (Ib j) :=
    fun e j => (t_fac hp0 hp1 L e hL (Ib j) (hIL j) (hIm j)).1
  set P : ℝ → (J → ℝ) → ℝ := fun e t => ∏ j, (1 + |t j - e| ^ (-(1 - θ)))
  have hP : ∀ e, IntegrableOn (P e) (Set.univ.pi Ib) ∧
      ∫ t in Set.univ.pi Ib, P e t = ∏ j, ∫ τ in Ib j, (1 + |τ - e| ^ (-(1 - θ))) :=
    fun e => pi_prod_int Ib (fun j τ => 1 + |τ - e| ^ (-(1 - θ))) (fint e)
  have hIx0 : 0 ≤ Ix := intervalIntegral.integral_nonneg hab fun x _ => by unfold SingularPowerMajorant; positivity
  have one : ∀ (F : (J → ℝ) → ℝ → ℂ) (e : ℝ), (∀ t ∈ Set.univ.pi Ib, (∀ j, t j ≠ e) → ∀ x ∈ Set.Icc a b,
      (∀ j, x ≠ c1 j ∧ x ≠ c2 j) → ‖F t x‖ ≤ C * (∏ j, (1 + |x - c1 j| ^ (-θ) + |x - c2 j| ^ (-θ))) * P e t) →
      ∀ t ∈ Set.univ.pi Ib, (∀ j, t j ≠ e) → ‖∫ x in a..b, F t x‖ ≤ C * Ix * P e t := by
    intro F e hF t ht hte
    have hPt : 0 ≤ P e t := Finset.prod_nonneg fun j _ => by positivity
    have hb : IntervalIntegrable (fun x => C * SingularPowerMajorant (Fintype.card J) θ Finset.univ c1 c2 x * P e t) volume a b :=
      (hGi.const_mul C).mul_const _
    refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ hb).trans (le_of_eq ?_)
    · have h1 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ j, x ≠ c1 j := ae_all_iff.2 fun j => Measure.ae_ne _ _
      have h2 : ∀ᵐ x ∂(volume : Measure ℝ), ∀ j, x ≠ c2 j := ae_all_iff.2 fun j => Measure.ae_ne _ _
      filter_upwards [h1, h2] with x hx1 hx2 hxI
      refine (hF t ht hte x ⟨hxI.1.le, hxI.2⟩ fun j => ⟨hx1 j, hx2 j⟩).trans ?_
      have := prod_le_singularPowerMajorant hθ0 Finset.univ c1 c2 x
      rw [Finset.card_univ] at this
      gcongr
    · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hvol : (volume : Measure (J → ℝ)) = Measure.pi fun _ => volume := volume_pi
  have hae : ∀ e, ∀ᵐ t ∂(volume.restrict (Set.univ.pi Ib)), ∀ j, t j ≠ e := by
    intro e
    refine ae_restrict_of_ae ?_
    rw [hvol]
    exact ae_all_iff.2 fun j => Measure.ae_eval_ne (fun _ : J => (volume : Measure ℝ)) j e
  set g : (J → ℝ) → ℝ := fun t => C * Ix * (P e1 t + P e2 t)
  have hg : IntegrableOn g (Set.univ.pi Ib) := ((hP e1).1.add (hP e2).1).const_mul _
  have hle : ∀ᵐ t ∂(volume.restrict (Set.univ.pi Ib)), ‖Hz t‖ ≤ g t := by
    filter_upwards [hae e1, hae e2, ae_restrict_mem (MeasurableSet.univ_pi hIm)] with t h1 h2 ht
    rw [hHz t, norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_sub_le _ _).trans ?_
    have a1 := one F1 e1 hF1 t ht h1
    have a2 := one F2 e2 hF2 t ht h2
    simp only [g]; linarith
  have hint : IntegrableOn Hz (Set.univ.pi Ib) := Integrable.mono' hg hmeas hle
  refine ⟨hint, ?_⟩
  calc ∫ t in Set.univ.pi Ib, ‖Hz t‖ ≤ ∫ t in Set.univ.pi Ib, g t := integral_mono_ae hint.norm hg hle
    _ = _ := by
        simp only [g]
        rw [integral_const_mul, integral_add (hP e1).1 (hP e2).1, (hP e1).2, (hP e2).2]

end ArtinGaloisProofs.HorizontalEndsEstimate
