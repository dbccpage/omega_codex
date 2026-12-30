import Gln.ArtinConjecture.GaloisFields.Lattices.BumpFunction.BalancedPoint
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.ShortLatticeVectorsNearPoint
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z IsDedekindDomain Filter Topology Metric
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem continuous_determinant₂ (X : Setup K N) : Continuous X.detProduct₂ :=
  continuous_finsetProd _ fun σ _ =>
    Complex.continuous_re.comp (ArtinGaloisProofs.StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ)).matrix_det

theorem m_cont (X : Setup K N) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : Continuous fun y : X.H => X.m (y, q) := by
  show Continuous fun y : X.H => X.detProduct₂ y * Setup.adet q.out
  exact (continuous_determinant₂ X).mul continuous_const

theorem mk_mul (X : Setup K N) (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    (((iK K N g * q.out : FiniteAdelicGeneralLinear₂ K N)) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g • q := by
  conv_rhs => rw [← QuotientGroup.out_eq' q, MulAction.Quotient.smul_mk, smul_eq_mul]

theorem short_mv (X : Setup K N) (hS : X.Std) {c : ℝ} (g : GL (Fin N) K) {z : X.Z} (h : X.Short c z) :
    X.Short c (ArtinGaloisProofs.StabilizerFiniteness.mv X g z) := by
  obtain ⟨v, hv0, hl, hn⟩ := h
  refine ⟨g.val *ᵥ v, fun h0 => hv0 ?_, ?_, ?_⟩
  · have : (g⁻¹).val *ᵥ (g.val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← this, h0, Matrix.mulVec_zero]
  · have := ArtinGaloisProofs.ShortLatticeVectorLengths.inLat_act X hS g z.2.out (v := v) (by rwa [QuotientGroup.out_eq'])
    rwa [mk_mul] at this
  · have := ArtinGaloisProofs.ShortLatticeVectorLengths.scaleFreeLength_act X g z.1 z.2.out v
    rw [mk_mul, QuotientGroup.out_eq'] at this
    show X.scaleFreeLength (X.act g z.1, iK K N g • z.2) (g.val *ᵥ v) < c
    rw [this]; exact hn

theorem good_q (X : Setup K N) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ∃ x ∈ X.cone, X.m (x, q) = Real.exp (1 / 2) ∧
    ∀ v : Fin N → K, v ≠ 0 → Setup.InLat q.out v → 1 ≤ X.scaleFreeLength (x, q) v := by
  set x₁ := pt X q.out
  have hx₁ : x₁ ∈ X.cone := pt_cone X q.out
  have hm₁ : X.m (x₁, q) = 1 := dete_pt_mul_adet_eq_one X q.out
  have hn : (0 : ℝ) < (N * X.Φ.card : ℕ) := by
    have := Phi_pos X; have := X.pos; positivity
  set s : ℝ := Real.exp (1 / (2 * (N * X.Φ.card : ℕ)))
  have hs : 0 < s := Real.exp_pos _
  refine ⟨s • x₁, ArtinGaloisProofs.z6quo.smul_cone X hs hx₁, ?_, fun v hv0 hv => ?_⟩
  · show X.detProduct₂ (s • x₁) * Setup.adet q.out = _
    rw [ArtinGaloisProofs.z6quo.coneDeterminant_smul, mul_assoc]
    have : X.detProduct₂ x₁ * Setup.adet q.out = 1 := hm₁
    rw [this, mul_one, ← Real.exp_nat_mul]
    congr 1
    field_simp
  · rw [ArtinGaloisProofs.FineMeshShortVectors.scaleFreeLength_smul₂ X hx₁ q hs v]
    show 1 ≤ X.columnLength x₁ v * X.m (x₁, q) ^ _
    rw [hm₁, Real.one_rpow, mul_one]
    have h1 : (1 : ℝ) ≤ X.Φ.card := by exact_mod_cast Phi_pos X
    exact h1.trans (pt_good X q.out v hv0 hv)

theorem good_ball (X : Setup K N) {c : ℝ} (hc : c < 1) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ∃ (x : X.H) (r : ℝ), 0 < r ∧
    (∀ y ∈ ball x r, y ∈ X.cone ∧ ¬ X.Short c (y, q) ∧ 1 ≤ X.m (y, q) ∧ X.m (y, q) ≤ Real.exp 1) ∧
    closedBall x r ⊆ X.cone ∧
    ∀ g : GL (Fin N) K, iK K N g • q = q → ∀ y ∈ closedBall x r, X.act g y ∈ closedBall x r → g = 1 := by
  obtain ⟨x, hx, hm, hgood⟩ := good_q X q
  obtain ⟨F, hF⟩ := ArtinGaloisProofs.ShortLatticeVectorLengths.scaleFreeLength_finite X hx q c
  have hv : ∀ v ∈ F, ∀ᶠ y in 𝓝 x, v ≠ 0 → Setup.InLat q.out v → c < X.scaleFreeLength (y, q) v := by
    intro v _
    by_cases h : v ≠ 0 ∧ Setup.InLat q.out v
    · have hca : ContinuousAt (fun y => X.scaleFreeLength (y, q) v) x :=
        ((ArtinGaloisProofs.ShortLatticeVectorLengths.contDiffOn_scaleFreeLength X q v).continuousOn.continuousAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx))
      exact (hca.eventually (lt_mem_nhds (lt_of_lt_of_le hc (hgood v h.1 h.2)))).mono fun y hy _ _ => hy
    · exact Eventually.of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ h
  have hm1 : ∀ᶠ y in 𝓝 x, 1 < X.m (y, q) :=
    (m_cont X q).continuousAt.eventually (lt_mem_nhds (show 1 < X.m (x, q) by rw [hm]; linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)]))
  have hm2 : ∀ᶠ y in 𝓝 x, X.m (y, q) < Real.exp 1 :=
    (m_cont X q).continuousAt.eventually (gt_mem_nhds (show X.m (x, q) < Real.exp 1 by rw [hm]; exact Real.exp_lt_exp.2 (by norm_num)))
  obtain ⟨V, hVo, hxV, hVc, hVd⟩ := ArtinGaloisProofs.StabilizerFiniteness.local_disjoint X hx q
  have hall := ((hF.and ((Filter.eventually_all_finset F).2 hv)).and (hm1.and hm2)).and (hVo.mem_nhds hxV)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hall
  have hsub : closedBall x (ε / 2) ⊆ ball x ε := closedBall_subset_ball (by linarith)
  refine ⟨x, ε / 2, by linarith, fun y hy => ?_, fun y hy => hVc (hb y (hsub hy)).2, ?_⟩
  · obtain ⟨⟨⟨⟨hyc, hF'⟩, hv'⟩, hm1', hm2'⟩, -⟩ := hb y (ball_subset_ball (by linarith) hy)
    refine ⟨hyc, ?_, hm1'.le, hm2'.le⟩
    rintro ⟨v, hv0, hl, hn⟩
    exact absurd hn (not_lt.2 (hv' v (hF' v hl hn) hv0 hl).le)
  · intro g hg y hy hgy
    exact hVd g hg y (hb y (hsub hy)).2 (hb _ (hsub hgy)).2

end ArtinGaloisProofs.z4bump
