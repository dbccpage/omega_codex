import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.FiniteQuotientAverage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.EtaOfSolution

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary_atEveryPrime solution_io_mem_FF
  isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer theta_apply_mem_gaussField_FF)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sectionBlock_beta_add₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  unfold PtAtEveryPrime.β form
  simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem FF_le_of_genOver₄_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {L : Subfield z.G.CC} {x0 : z.G.CC}
    {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) : z.G.FF ≤ L :=
  fun _ ha => hL.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)

theorem exists_coboundary_eq_neg_beta_ab_atEveryPrime (hHy : EtaExistsUnique p) (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W))
    (h0 : ∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) :
    ∃ x2 : z.G.CC, ∀ σ : isometricAutFixing L, σ.1 x2 - x2 = - z.β (M.ab (cc σ.1)) := by
  classical
  have hG := gHom_ab_comp_cocycle_atEveryPrime GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ X M z L x0 F hL A res cc hres hV hcoc hfac
  set κ : z.G.De → M.B := fun δ => M.ab (cc δ.1) with hκ
  obtain ⟨-, hH, -⟩ := hHy (M.d + 1) M.h z.G
  obtain ⟨⟨u, T0, hT0, hT0'⟩, -⟩ := hH κ hG
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M
  have hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w :=
    fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw
  obtain ⟨-, -, -, -, hRr⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hFL := FF_le_of_genOver₄_atEveryPrime hL
  let jL : isometricAutFixing L → z.G.De := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hFL ha)⟩
  let jH : isometricAutFixing L → isometricAutFixing A.H := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (A.H_le ha)⟩
  have hres1 : ∀ σ : isometricAutFixing L, res (jH σ) = 1 := fun σ => (hone _).2 fun a ha => σ.2.2 a ha
  have hkadd : ∀ σ τ : isometricAutFixing L, M.ab (cc (σ * τ).1) = M.ab (cc σ.1) + M.ab (cc τ.1) := by
    intro σ τ
    have h := hcoc (jH σ) (jH τ) 1 (by rw [hres1 σ]; simp)
    have e : (σ * τ).1 = (jH σ * jH τ).1 := rfl
    rw [e, h, map_one, MulAut.one_apply]
    exact hadd _ (hV (jH σ)) _ (hV (jH τ))
  set y : z.G.CC := ∑ j, z.G.θ j * z.G.frm (z.c j) u with hy
  set φ : isometricAutFixing L → z.G.CC := fun σ => σ.1 (-y) - (-y) + z.β (M.ab (cc σ.1)) with hφ
  have hfixL : ∀ (σ : isometricAutFixing L) (a : M.B), σ.1 (z.β a) = z.β a := fun σ a => σ.2.2 _ (hFL (sectionBlock_beta_mem_FF₂_atEveryPrime z a))
  have hcocφ : ∀ σ τ : isometricAutFixing L, φ (σ * τ) = φ σ + ((isometricAutFixing L).subtype σ) (φ τ) := by
    intro σ τ
    simp only [hφ, Subgroup.coe_subtype, map_add, map_sub, hfixL, hkadd, sectionBlock_beta_add₂_atEveryPrime]
    change σ.1 (τ.1 (-y)) - -y + (z.β (M.ab (cc σ.1)) + z.β (M.ab (cc τ.1))) = _
    ring
  have hT0L : finsetAlgebraicOver L T0 := fun s hs => by
    obtain ⟨q, hq0, hq, hqs⟩ := hT0 s hs
    exact ⟨q, hq0, fun n => hFL (hq n), hqs⟩
  obtain ⟨N, hNn, hNf, hNfix⟩ := exists_normal_finite_index_fixing_finset L T0 hT0L
  have hvan : ∀ n ∈ N, φ n = 0 := by
    intro n hn
    obtain ⟨-, hE⟩ := hT0' (jL n) (hNfix n hn)
    have hb := beta_cocycle_eq_coboundary_atEveryPrime z κ u (jL n) hE h0
    simp only [hφ]
    change n.1 (-y) - -y + z.β (κ (jL n)) = 0
    rw [hb, map_neg]
    ring
  obtain ⟨y2, hy2⟩ := coboundary_of_vanishes_on_finite_index_normal (isometricAutFixing L).subtype N φ hcocφ hvan
  refine ⟨-y - y2, fun σ => ?_⟩
  have := hy2 σ
  simp only [hφ, Subgroup.coe_subtype] at this
  rw [map_sub]
  linear_combination this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary_atEveryPrime solution_io_mem_FF
  isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer theta_apply_mem_gaussField_FF)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_pow_dvd_imp_norm_beta_lt_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ a : M.B, (∀ i, (p : ℤ_[p]) ^ k ∣ a i) → ‖z.β a‖ < ε := by
  have hc : Continuous z.β := by
    unfold PtAtEveryPrime.β form
    simp only [map_sum, map_mul]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (z.G.zp_cont.comp (continuous_apply i)).mul continuous_const)
  have h0 : z.β 0 = 0 := by simp [PtAtEveryPrime.β, form]
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hc 0 ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hδ
  refine ⟨k, fun a ha => ?_⟩
  have h1 : ‖a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2 (ha i))
  have := h a (by rw [dist_zero_right]; exact h1.trans_lt hk)
  rwa [h0, dist_zero_right] at this

theorem norm_twisted_coboundary_add_beta_lt_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) (x : z.G.CC) (ε : ℝ) (hε : 0 < ε) :
    ∃ O : Set (padicInertiaSubgroup p), IsOpen O ∧ (1 : padicInertiaSubgroup p) ∈ O ∧ ∀ v ∈ O, ∃ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) = v ∧
      ‖z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x + z.β (M.ab (cc σ.1))‖ < ε := by
  classical
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M
  have hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w :=
    fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw
  have hcc1 : cc 1 = 1 := by
    have h := hcoc 1 1 1 (by simp)
    simp only [mul_one, map_one, MulAut.one_apply, OneMemClass.coe_one] at h
    exact mul_eq_left.mp h.symm
  have h4 : 0 < ε / 4 := by positivity
  obtain ⟨-, -, -, hden, -⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 (hden ▸ Set.mem_univ x) _ h4
  rw [dist_eq_norm] at hd
  obtain ⟨k, hk⟩ := exists_pow_dvd_imp_norm_beta_lt_atEveryPrime z h4
  obtain ⟨T, hT, hT'⟩ := hfac (abModPowKernel₂AtEveryPrime M hadd k) (isOpen_abModPowKernel₂_atEveryPrime M hadd hVo (fun i => (hP.2.2.1 i).1) k)
  obtain ⟨O, hO, hO1, hOv⟩ := exists_open_nhds_subset_image_fixer z.G hL A res hres (insert a T) fun s hs => by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ha
    · exact hT s hs
  have hχ : Continuous fun v : padicInertiaSubgroup p => z.G.io (chi p (v : padicAbsGaloisGroup p)) :=
    z.G.zp_cont.comp (padicCyclotomicChar_cont.comp continuous_subtype_val)
  refine ⟨O ∩ {v | ‖(z.G.io (chi p (v : padicAbsGaloisGroup p)) - 1) * a‖ < ε / 4},
    hO.inter (isOpen_lt ((hχ.sub continuous_const).mul continuous_const).norm continuous_const),
    ⟨hO1, by change ‖_‖ < _; rw [io_chi_one, sub_self, zero_mul, norm_zero]; exact h4⟩, ?_⟩
  rintro v ⟨hv, hv2⟩
  obtain ⟨σ, rfl, hσ⟩ := hOv v hv
  refine ⟨σ, rfl, ?_⟩
  have h := hT' σ 1 fun s hs => by rw [hσ s (Finset.mem_insert_of_mem hs)]; rfl
  simp only [OneMemClass.coe_one, hcc1] at h
  have h2 := QuotientGroup.eq.mp h
  rw [mul_one] at h2
  have h3 := hk _ ((Subgroup.inv_mem_iff _).mp h2).2
  set χ := z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
  have e : χ * σ.1 x - x + z.β (M.ab (cc σ.1)) =
      χ * σ.1 (x - a) - (x - a) + (χ - 1) * a + z.β (M.ab (cc σ.1)) := by
    rw [map_sub, hσ a (Finset.mem_insert_self _ _)]; ring
  have h5 : ‖χ * σ.1 (x - a)‖ ≤ ‖x - a‖ := by
    rw [norm_mul, σ.2.1]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_io_chi_le_one z.G _)
  have h6 : ‖(χ - 1) * a‖ < ε / 4 := hv2
  rw [e]
  have n1 := norm_add_le (χ * σ.1 (x - a) - (x - a) + (χ - 1) * a) (z.β (M.ab (cc σ.1)))
  have n2 := norm_add_le (χ * σ.1 (x - a) - (x - a)) ((χ - 1) * a)
  have n3 := norm_sub_le (χ * σ.1 (x - a)) (x - a)
  linarith

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock

end
