import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeilRepresentation.KudlaSplittingSplitPlace
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Topology Filter
open scoped Classical
namespace ArtinGaloisProofs.FourierSchwartzBruhat

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem no_small {z : ℂ} (hz : ∀ k : ℕ, ‖z ^ k - 1‖ ≤ 1 / 2) : z = 1 := by
  by_contra hne
  have h0 : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have key : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖z - 1‖ ≤ ‖z ^ (2 ^ k) - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : z ^ (2 ^ (k + 1)) - 1 = (z ^ (2 ^ k) + 1) * (z ^ (2 ^ k) - 1) := by
        rw [pow_succ (2 : ℕ) k, pow_mul]; ring
      have h2 : (3 / 2 : ℝ) ≤ ‖z ^ (2 ^ k) + 1‖ := by
        have h := norm_sub_le (z ^ (2 ^ k) + 1) (z ^ (2 ^ k) - 1)
        have e2 : z ^ (2 ^ k) + 1 - (z ^ (2 ^ k) - 1) = 2 := by ring
        rw [e2] at h
        have := hz (2 ^ k)
        norm_num at h
        linarith
      rw [e, norm_mul, pow_succ]
      calc (3 / 2 : ℝ) ^ k * (3 / 2) * ‖z - 1‖ = (3 / 2) * ((3 / 2) ^ k * ‖z - 1‖) := by ring
        _ ≤ _ := mul_le_mul h2 ih (by positivity) (norm_nonneg _)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 / 2) / ‖z - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  rw [div_lt_iff₀ h0] at hk
  linarith [key k, hz (2 ^ k)]

theorem ker_ball (ψ : AddChar F ℂ) (hc : Continuous ψ) : ∃ r : ℝ, 0 < r ∧ ∀ u : F, ‖u‖ < r → ψ u = 1 := by
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0 : F))) (1 / 2) (by norm_num)
  refine ⟨r, hr, fun u hu => no_small fun k => ?_⟩
  rw [← AddChar.map_nsmul_eq_pow]
  have hk : ‖k • u‖ < r := lt_of_le_of_lt (IsUltrametricDist.norm_nsmul_le u k) hu
  have := h (x := k • u) (by simpa [dist_eq_norm] using hk)
  rw [dist_eq_norm, AddChar.map_zero_eq_one] at this
  exact this.le

variable [LocallyCompactSpace F]

theorem unif_inv {m n : ℕ} (φ : (Fin m → Fin n → F) → ℂ) (hl : IsLocallyConstant φ) (hs : HasCompactSupport φ) :
    ∃ s : ℝ, 0 < s ∧ ∀ x h, ‖h‖ < s → φ (x + h) = φ x := by
  obtain ⟨s, hs0, hcov⟩ := lebesgue_number_lemma_of_metric (c := fun c : ℂ => φ ⁻¹' {c}) hs
    (fun c => hl.isOpen_fiber c) (fun x _ => mem_iUnion.mpr ⟨φ x, rfl⟩)
  refine ⟨s, hs0, fun x h hh => ?_⟩
  have step : ∀ a b, a ∈ tsupport φ → dist b a < s → φ b = φ a := by
    intro a b ha hb
    obtain ⟨c, hc⟩ := hcov a ha
    exact (hc (mem_ball.mpr hb)).trans (hc (mem_ball_self hs0)).symm
  by_cases hx : x ∈ tsupport φ
  · exact step x _ hx (by simpa [dist_eq_norm] using hh)
  by_cases hy : x + h ∈ tsupport φ
  · exact (step _ x hy (by simpa [dist_eq_norm] using hh)).symm
  rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]

variable [MeasurableSpace F] [BorelSpace F]

theorem main (ψ : AddChar F ℂ) (μ : Measure F) (hc : Continuous ψ) (h1 : ψ ≠ 1) [μ.IsAddHaarMeasure]
    (m n : ℕ) (φ : (Fin m → Fin n → F) → ℂ) (hl : IsLocallyConstant φ) (hs : HasCompactSupport φ) :
    ArtinGalois.KudlaSplitting.IsSchwartzBruhat (fun y : Fin m → Fin n → F => ∫ x, φ x * ψ (∑ i, ∑ j, x i j * y i j) ∂(ArtinGalois.KudlaSplitting.pp μ)) := by
  haveI : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  obtain ⟨r, hr, hker⟩ := ker_ball ψ hc
  obtain ⟨s, hs0, hinv⟩ := unif_inv φ hl hs
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_, ?_⟩
  · obtain ⟨S, hS⟩ := hs.isCompact.isBounded.exists_norm_le
    have hS1 : 0 < max S 1 := lt_max_of_lt_right one_pos
    filter_upwards [ball_mem_nhds y (div_pos (half_pos hr) hS1)] with y' hy'
    refine congrArg (integral _) (funext fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · congr 1
      have e : ∑ i, ∑ j, x i j * y' i j = (∑ i, ∑ j, x i j * y i j) + ∑ i, ∑ j, x i j * (y' - y) i j := by
        simp [← Finset.sum_add_distrib, mul_sub]
      rw [e, AddChar.map_add_eq_mul, hker (∑ i, ∑ j, x i j * (y' - y) i j) ?_, mul_one]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hr).le fun i _ =>
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hr).le fun j _ => ?_) (half_lt_self hr)
      rw [norm_mul]
      have a1 : ‖x i j‖ ≤ max S 1 :=
        (((norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i)).trans (hS x hx)).trans (le_max_left _ _)
      have a2 : ‖(y' - y) i j‖ ≤ r / 2 / max S 1 :=
        ((norm_le_pi_norm ((y' - y) i) j).trans (norm_le_pi_norm (y' - y) i)).trans (mem_ball_iff_norm.mp hy').le
      calc _ ≤ max S 1 * (r / 2 / max S 1) := mul_le_mul a1 a2 (norm_nonneg _) hS1.le
        _ = r / 2 := by field_simp
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · obtain ⟨a, ha⟩ : ∃ a, ψ a ≠ 1 := AddChar.ne_one_iff.mp h1
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin m → Fin n → F) (‖a‖ / s)) fun y hy => ?_
    have hR : 0 ≤ ‖a‖ / s := by positivity
    obtain ⟨i, j, hij⟩ : ∃ i j, ‖a‖ / s < ‖y i j‖ := by
      by_contra! hle
      refine hy (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hR).mpr fun i =>
        (pi_norm_le_iff_of_nonneg hR).mpr fun j => hle i j))
    have hy0 : y i j ≠ 0 := norm_pos_iff.mp (hR.trans_lt hij)
    let h : Fin m → Fin n → F := Pi.single i (Pi.single j (a / y i j))
    have hh : ‖h‖ < s := by
      simp only [h, Pi.norm_single, norm_div]
      rw [div_lt_iff₀ (norm_pos_iff.mpr hy0)]
      rw [div_lt_iff₀ hs0] at hij
      linarith
    have hp : ∑ k, ∑ l, h k l * y k l = a := by
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [h, hy0]
      · intro l _ hl; simp [h, hl]
      · simp
      · intro k _ hk; simp [h, hk]
      · simp
    haveI : (ArtinGalois.KudlaSplitting.pp μ : Measure (Fin m → Fin n → F)).IsAddHaarMeasure := by
      unfold ArtinGalois.KudlaSplitting.pp
      haveI : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
      haveI : SecondCountableTopology F := inferInstance
      haveI : SigmaFinite μ := inferInstance
      haveI : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
      haveI : MeasurableAdd (Fin n → F) := inferInstance
      haveI : BorelSpace (Fin n → F) := inferInstance
      exact Measure.pi.isAddHaarMeasure _
    have key := integral_add_right_eq_self (μ := (ArtinGalois.KudlaSplitting.pp μ : Measure (Fin m → Fin n → F)))
      (fun x : Fin m → Fin n → F => φ x * ψ (∑ k, ∑ l, x k l * y k l)) h
    simp only [hinv _ h hh] at key
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hp, AddChar.map_add_eq_mul, ← mul_assoc,
      integral_mul_const] at key
    exact (mul_right_eq_self₀.mp key).resolve_left ha

end ArtinGaloisProofs.FourierSchwartzBruhat

theorem ArtinGalois.KudlaSplitting.padicFourierSchwartzBruhat_holds : ArtinGalois.KudlaSplitting.PadicFourierSchwartzBruhat := by
  unfold ArtinGalois.KudlaSplitting.PadicFourierSchwartzBruhat
  intro F _ _ _ _ _ _ ψ μ hc h1 hμ m n φ hφ
  exact ArtinGaloisProofs.FourierSchwartzBruhat.main ψ μ hc h1 m n φ hφ.1 hφ.2
