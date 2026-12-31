import Gln.ArtinConjecture.GaloisFields.Topology.RelativeChains.BumpCoordinates
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z Filter Topology Metric MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable {X : Setup K N} {o : Fin (Fintype.card X.ι) ≃ X.ι} {ε : ℝ} {T : Set (Fin (Fintype.card X.ι) → X.Z)}
  {σ : Fin (Fintype.card X.ι) → X.Z} {t₀ : Fin (Fintype.card X.ι) → ℝ} {ρ : ℝ}

theorem openSimplexCone_iff (hd : X.orient o σ ≠ 0) (y : X.H) : y ∈ X.openSimplexCone σ ↔ ∀ i, 0 < co X o σ y i := by
  constructor
  · rintro ⟨t, ht, hy⟩
    have e : y = Lin X σ t := hy
    rw [e, co_Lin X o σ hd]
    exact ht
  · intro h
    exact ⟨co X o σ y, h, (Lin_co X o σ hd y).symm⟩

theorem openSimplexCone_open (hd : X.orient o σ ≠ 0) : IsOpen (X.openSimplexCone σ) := by
  have e : X.openSimplexCone σ = co X o σ ⁻¹' Set.pi Set.univ (fun _ => Set.Ioi 0) := by
    ext y
    rw [openSimplexCone_iff hd]
    simp
  rw [e]
  exact (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi).preimage (co_cont X o σ)

variable (hT : ArtinGalois.SmallRelativeCycleSubdivision.InvariantTypedFan X o ε T) (hpos : 0 < Fintype.card X.ι) (hσ : σ ∈ T)
include hT hpos hσ

theorem int_ne (hρ : 0 < ρ) (hball : ∀ t ∈ ball t₀ ρ, ∀ i, 0 < t i)
    (hgood : ∀ t ∈ ball t₀ ρ, 1 < X.m (Lin X σ t, X.tag σ) ∧ X.m (Lin X σ t, X.tag σ) < Real.exp 1) :
    ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
      ((fv X σ t₀ ρ (y, X.tag σ) : ℝ) : ℂ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) ≠ 0 := by
  set a := Setup.adet (X.tag σ).out with ha_def
  have ha : 0 < a := ArtinGaloisProofs.z6quo.adelicDet_pos₃ _
  have hd := hT.nd σ hσ
  set S := X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * a ∧ X.detProduct₂ y * a ≤ Real.exp 1} with hS_def
  have hmD : Measurable fun y => X.detProduct₂ y * a := ((ArtinGaloisProofs.z6quo.continuous_dete₂ X).mul continuous_const).measurable
  have hSm : MeasurableSet S :=
    (openSimplexCone_open hd).measurableSet.inter ((measurableSet_le measurable_const hmD).inter (measurableSet_le hmD measurable_const))
  have hdet : ∀ y ∈ S, 0 < X.detProduct₂ y := by
    intro y hy
    have := hy.2.1
    by_contra h
    have h' := not_lt.1 h
    nlinarith
  have hfv : ∀ y ∈ S, fv X σ t₀ ρ (y, X.tag σ) = coordinateTent t₀ ρ (co X o σ y) := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := hy.1
    have e : y = Lin X σ t := hyt
    have hw : InTranslatedOpenCone X σ y (X.tag σ) t := ⟨1, ht, by rw [tr_one]; exact e, by rw [tr_one]⟩
    rw [coneBump_eq_coordinateTent hT hpos hσ hw, e, co_Lin X o σ hd]
  set h : X.H → ℝ := fun y => coordinateTent t₀ ρ (co X o σ y) * X.detProduct₂ y ^ (-(N : ℝ)) with h_def
  have hmeas : Measurable h :=
    ((continuous_bet₂ t₀ ρ).comp (co_cont X o σ)).measurable.mul ((ArtinGaloisProofs.z6quo.continuous_dete₂ X).measurable.pow_const _)
  have e1 : ∫ y in S, ((fv X σ t₀ ρ (y, X.tag σ) : ℝ) : ℂ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) =
      ∫ y in S, ((h y : ℝ) : ℂ) := by
    refine setIntegral_congr_fun hSm fun y hy => ?_
    simp only [h_def]
    rw [hfv y hy, Complex.ofReal_mul, Complex.ofReal_cpow (hdet y hy).le]
    push_cast
    rfl
  set C := Lin X σ '' closedBall t₀ ρ
  have hC : IsCompact C := (isCompact_closedBall t₀ ρ).image (Lin_cont X σ)
  have hzero : ∀ y ∈ S \ (S ∩ C), h y = 0 := by
    intro y hy
    by_contra hne
    have hb : coordinateTent t₀ ρ (co X o σ y) ≠ 0 := left_ne_zero_of_mul hne
    apply hy.2
    refine ⟨hy.1, co X o σ y, ball_subset_closedBall (mem_ball_of_coordinateTent_ne_zero hb), Lin_co X o σ hd y⟩
  have hbd : ∀ y ∈ S ∩ C, ‖h y‖ ≤ ρ * a ^ N := by
    intro y hy
    have hy0 := hdet y hy.1
    have hle : 1 / a ≤ X.detProduct₂ y := by
      rw [div_le_iff₀ ha]; exact hy.1.2.1
    have hb1 : coordinateTent t₀ ρ (co X o σ y) ≤ ρ := max_le hρ.le (by linarith [dist_nonneg (x := co X o σ y) (y := t₀)])
    have hp : X.detProduct₂ y ^ (-(N : ℝ)) ≤ a ^ N := by
      rw [Real.rpow_neg hy0.le, Real.rpow_natCast]
      have h1 : (1 / a) ^ N ≤ X.detProduct₂ y ^ N := pow_le_pow_left₀ (by positivity) hle N
      have h2 := inv_anti₀ (by positivity) h1
      rwa [one_div, inv_pow, inv_inv] at h2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (zero_le_bet _ _ _) (Real.rpow_nonneg hy0.le _))]
    exact mul_le_mul hb1 hp (Real.rpow_nonneg hy0.le _) hρ.le
  have hint' : IntegrableOn h (S ∩ C) :=
    Measure.integrableOn_of_bounded
      (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hC.measure_lt_top))
      hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem (hSm.inter hC.isClosed.measurableSet) hbd)
  have hint : IntegrableOn h S := hint'.of_forall_sdiff_eq_zero hSm hzero
  have hnn : 0 ≤ᵐ[volume.restrict S] h :=
    ae_restrict_of_forall_mem hSm fun y hy => mul_nonneg (zero_le_bet _ _ _) (Real.rpow_nonneg (hdet y hy).le _)
  set U := co X o σ ⁻¹' ball t₀ ρ
  have hU : IsOpen U := isOpen_ball.preimage (co_cont X o σ)
  have hUne : (U).Nonempty := ⟨Lin X σ t₀, by
    show co X o σ (Lin X σ t₀) ∈ ball t₀ ρ
    rw [co_Lin X o σ hd]; exact mem_ball_self hρ⟩
  have hsub : U ⊆ Function.support h ∩ S := by
    intro y hy
    have hc : co X o σ y ∈ ball t₀ ρ := hy
    have hyL := Lin_co X o σ hd y
    have hg := hgood _ hc
    rw [hyL] at hg
    have hm1 : 1 < X.detProduct₂ y * a := hg.1
    have hm2 : X.detProduct₂ y * a < Real.exp 1 := hg.2
    have hy0 : 0 < X.detProduct₂ y := by
      by_contra h0
      have h0' := not_lt.1 h0
      nlinarith
    refine ⟨?_, ⟨co X o σ y, hball _ hc, hyL.symm⟩, hm1.le, hm2.le⟩
    exact (mul_pos (coordinateTent_pos hc) (Real.rpow_pos_of_pos hy0 _)).ne'
  have hpos_int : 0 < ∫ y in S, h y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    exact lt_of_lt_of_le (hU.measure_pos _ hUne) (measure_mono hsub)
  rw [e1, integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.2 hpos_int.ne'

end ArtinGaloisProofs.v6_bump
