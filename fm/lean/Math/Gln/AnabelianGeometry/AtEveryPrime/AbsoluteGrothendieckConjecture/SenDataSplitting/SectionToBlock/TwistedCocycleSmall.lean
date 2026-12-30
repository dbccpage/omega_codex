import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.TwistedCocycleSmall
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.OpenSubgroup

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_pow_dvd_imp_norm_beta_lt₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {ε : ℝ} (hε : 0 < ε) :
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

theorem twisted_cocycle_norm_lt_near_one_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) (x : z.G.CC) (ε : ℝ) (hε : 0 < ε) :
    ∃ O : Set (padicInertiaSubgroup p), IsOpen O ∧ (1 : padicInertiaSubgroup p) ∈ O ∧ ∀ v ∈ O, ∃ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) = v ∧
      ‖z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x + z.β (M.ab (cc σ.1))‖ < ε := by
  classical
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := M.ex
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
  obtain ⟨k, hk⟩ := exists_pow_dvd_imp_norm_beta_lt₂_atEveryPrime z h4
  obtain ⟨T, hT, hT'⟩ := hfac (abKernelModPowAtEveryPrime M hadd k) (isOpen_abKernelModPow_atEveryPrime M hadd hVo (fun i => (hP.2.2.1 i).1) k)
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

end AbsoluteGrothendieck.W71.Pn
