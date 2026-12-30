import Gln.ArtinConjecture.GaloisFields.Lattices.BumpFunction.TentFunction
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z IsDedekindDomain Filter Topology Metric MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
open ArtinGaloisProofs.StabilizerFiniteness (mv mv_mul)
variable {X : Setup K N} {c : ℝ} {bx : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H} {br : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℝ}

theorem m_meas (X : Setup K N) : Measurable X.m := by
  show Measurable fun z : X.Z => X.detProduct₂ z.1 * Setup.adet z.2.out
  exact ((continuous_determinant₂ X).measurable.comp measurable_fst).mul
    ((measurable_from_top (f := fun q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U => Setup.adet q.out)).comp measurable_snd)

theorem phi_meas (b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Measurable (phi X bx br b₀) := by
  unfold phi
  exact Measurable.ite (measurable_snd (MeasurableSpace.measurableSet_top (s := {b₀})))
    ((psi_cont _ _).measurable.comp measurable_fst) measurable_const

theorem phi_le (hB : IsComponentBallChoice X c bx br) (b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (z : X.Z) : phi X bx br b₀ z ≤ br b₀ := by
  unfold phi psi
  split_ifs
  · exact max_le (hB b₀).1.le (by linarith [dist_nonneg (x := z.1) (y := bx b₀)])
  · exact (hB b₀).1.le

def hh (X : Setup K N) (bx : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → X.H) (br : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → ℝ) (b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (z : X.Z) : ℝ :=
  phi X bx br b₀ z * (X.detProduct₂ z.1 ^ N)⁻¹

theorem integral_componentBump_pos (hB : IsComponentBallChoice X c bx br) (b₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : 0 < ∫ z, hh X bx br b₀ z ∂X.μ := by
  have hcone : ∀ z : X.Z, phi X bx br b₀ z ≠ 0 → 0 < X.detProduct₂ z.1 := fun z h =>
    ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X ((hB b₀).2.1 _ (phi_ne h).2).1
  have hnn : 0 ≤ hh X bx br b₀ := fun z => by
    by_cases h : phi X bx br b₀ z = 0
    · simp [hh, h]
    · exact mul_nonneg (phi_nonneg _ _) (inv_nonneg.2 (pow_nonneg (hcone z h).le _))
  set T : Set X.Z := closedBall (bx b₀) (br b₀) ×ˢ {b₀}
  have hTm : MeasurableSet T := measurableSet_closedBall.prod (MeasurableSpace.measurableSet_top)
  have hsupp : Function.support (hh X bx br b₀) ⊆ T := fun z hz => by
    have h : phi X bx br b₀ z ≠ 0 := fun h0 => hz (by simp [hh, h0])
    obtain ⟨h2, h1⟩ := phi_ne h
    exact ⟨ball_subset_closedBall h1, h2⟩
  have hmeas : Measurable (hh X bx br b₀) :=
    (phi_meas b₀).mul ((((continuous_determinant₂ X).measurable.comp measurable_fst).pow_const N).inv)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (bx b₀) (br b₀)).exists_bound_of_continuousOn
    (f := fun y : X.H => (X.detProduct₂ y ^ N)⁻¹)
    (((continuous_determinant₂ X).pow N).continuousOn.inv₀ fun y hy =>
      pow_ne_zero _ (ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X ((hB b₀).2.2.1 hy)).ne')
  have hT : X.μ T ≠ ⊤ := by
    show ((volume : Measure X.H).prod Measure.count) T ≠ ⊤
    rw [Measure.prod_prod, Measure.count_singleton' (MeasurableSpace.measurableSet_top), mul_one]
    exact (measure_closedBall_lt_top).ne
  have hint : Integrable (hh X bx br b₀) X.μ := by
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
    refine Measure.integrableOn_of_bounded hT hmeas.aestronglyMeasurable (M := br b₀ * M) ?_
    refine (ae_restrict_iff' hTm).2 (Eventually.of_forall fun z hz => ?_)
    rw [hh, norm_mul]
    refine mul_le_mul ?_ (hM z.1 hz.1) (norm_nonneg _) (hB b₀).1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg _ _)]
    exact phi_le hB b₀ z
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hsub : ball (bx b₀) (br b₀) ×ˢ {b₀} ⊆ Function.support (hh X bx br b₀) := by
    rintro z ⟨h1, h2⟩
    have h2' : z.2 = b₀ := h2
    have hp : phi X bx br b₀ z = psi (bx b₀) (br b₀) z.1 := by simp [phi, h2']
    have hd : 0 < X.detProduct₂ z.1 := ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X ((hB b₀).2.1 _ h1).1
    show hh X bx br b₀ z ≠ 0
    rw [hh, hp]
    exact (mul_pos (psi_pos h1) (inv_pos.2 (pow_pos hd _))).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  show 0 < ((volume : Measure X.H).prod Measure.count) (ball (bx b₀) (br b₀) ×ˢ {b₀})
  rw [Measure.prod_prod, Measure.count_singleton' (MeasurableSpace.measurableSet_top), mul_one]
  exact Metric.measure_ball_pos volume _ (hB b₀).1

theorem int_ne (hB : IsComponentBallChoice X c bx br) {D₁ : Set X.Z} (hD₁ : X.IsStrictFundamentalDomain D₁) (b : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ∫ z in X.slab (FundamentalDomainWithBalls X bx br D₁) ∩ {z | ∃ g : GL (Fin N) K, z.2 = iK K N g • b},
      ((BumpOrbitSum X bx br (rep X b) z : ℝ) : ℂ) * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ ≠ 0 := by
  set b₀ := rep X b
  have hb₀ : rep X b₀ = b₀ := rep_rep X b
  have hD := D_FD hB hD₁
  set S := X.slab (FundamentalDomainWithBalls X bx br D₁) ∩ {z | ∃ g : GL (Fin N) K, z.2 = iK K N g • b}
  have hSm : MeasurableSet S := by
    refine MeasurableSet.inter ?_ (measurable_snd (MeasurableSpace.measurableSet_top
      (s := {q | ∃ g : GL (Fin N) K, q = iK K N g • b})))
    show MeasurableSet (FundamentalDomainWithBalls X bx br D₁ ∩ ({z | 1 ≤ X.m z} ∩ {z | X.m z ≤ Real.exp 1}))
    exact hD.1.inter ((measurableSet_le measurable_const (m_meas X)).inter
      (measurableSet_le (m_meas X) measurable_const))
  have hcp : ∀ z : X.Z, (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) = (((X.detProduct₂ z.1 ^ N)⁻¹ : ℝ) : ℂ) := fun z => by
    rw [Complex.cpow_neg, Complex.cpow_natCast]; push_cast; rfl
  have e1 : ∫ z in S, ((BumpOrbitSum X bx br b₀ z : ℝ) : ℂ) * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ =
      ∫ z in S, ((hh X bx br b₀ z : ℝ) : ℂ) ∂X.μ := by
    refine setIntegral_congr_fun hSm fun z hz => ?_
    rw [hcp, Fs_D hB hD₁ hb₀ hz.1.1, hh]; push_cast; rfl
  have e2 : ∫ z in S, ((hh X bx br b₀ z : ℝ) : ℂ) ∂X.μ = ∫ z, ((hh X bx br b₀ z : ℝ) : ℂ) ∂X.μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    by_contra hne
    have h : phi X bx br b₀ z ≠ 0 := fun h0 => hne (by simp [hh, h0])
    obtain ⟨h2, h1⟩ := phi_ne h
    apply hz
    have hgood := (hB b₀).2.1 _ h1
    have ez : z = (z.1, b₀) := Prod.ext rfl h2
    obtain ⟨g, hg⟩ := rep_rel X b
    refine ⟨⟨Or.inl ⟨by rw [h2, hb₀], by rw [h2]; exact ball_subset_closedBall h1⟩, ?_, ?_⟩, g, by rw [h2, hg]⟩
    · rw [ez]; exact hgood.2.2.1
    · rw [ez]; exact hgood.2.2.2
  rw [e1, e2, integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.2 (integral_componentBump_pos hB b₀).ne'

end ArtinGaloisProofs.z4bump
