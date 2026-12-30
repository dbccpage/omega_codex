import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.Main

namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.CompleteCurveLocalTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary solution_io_mem_FF
  isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer theta_apply_mem_gaussField_FF)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def ignoresCocycleFailure {X : Ctx p} {CC Y : Type} [NontriviallyNormedField CC] {H : Subfield CC} {U : Subgroup (padicInertiaSubgroup p)} (res : isometricAutFixing H →* U) (cc : RingAut CC → X.F) (f : X.F → Y) : Prop :=
  ∀ (σ τ : isometricAutFixing H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → f (cc (σ * τ).1) = f (cc σ.1 * X.ρ u (cc τ.1))
def pS {CC Y : Type} [NontriviallyNormedField CC] (H : Subfield CC) (cc : RingAut CC → Y) (W : Set Y) : Prop :=
  ∃ T : Finset CC, finsetAlgebraicOver H T ∧ ∀ σ : isometricAutFixing H, (∀ s ∈ T, σ.1 s = s) → cc σ.1 ∈ W
theorem GHom_ab_cocycle (hR : GaussFieldAbelConverse.RestrictionStatement) (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hco : ignoresCocycleFailure res cc M.ab) (hfac : ∀ k : ℕ, pS A.H cc {y | ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab y i}) :
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) := by
  classical
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := exists_pair_foxDerivationMatrix M
  have hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w :=
    fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw
  obtain ⟨-, -, -, -, hRr⟩ := hR p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hlift : ∀ δ : z.G.De, δ.1 x0 = x0 → δ.1 ∈ isometricAutFixing A.H := fun δ hx =>
    ⟨δ.2.1, fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a (A.H_le ha)⟩
  have hres1 : ∀ (δ : z.G.De) (hx : δ.1 x0 = x0), res ⟨δ.1, hlift δ hx⟩ = 1 := fun δ hx =>
    (hone _).2 fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a ha
  refine ⟨{x0}, fun s hs => ?_, fun σ τ hσ hτ => ?_, fun k => ?_⟩
  · rw [Finset.mem_singleton] at hs; subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
  · have hσx : σ.1 x0 = x0 := hσ x0 (Finset.mem_singleton_self _)
    have hτx : τ.1 x0 = x0 := hτ x0 (Finset.mem_singleton_self _)
    have h := hco ⟨σ.1, hlift σ hσx⟩ ⟨τ.1, hlift τ hτx⟩ 1 (by rw [hres1 σ hσx]; simp)
    have e : (σ * τ).1 = ((⟨σ.1, hlift σ hσx⟩ : isometricAutFixing A.H) * ⟨τ.1, hlift τ hτx⟩).1 := rfl
    show M.ab (cc (σ * τ).1) = M.ab (cc σ.1) + M.ab (cc τ.1)
    rw [e, h, map_one, MulAut.one_apply]
    exact hadd _ (hV ⟨σ.1, hlift σ hσx⟩) _ (hV ⟨τ.1, hlift τ hτx⟩)
  · obtain ⟨T', hT'alg, hT'⟩ := hfac k
    refine ⟨insert x0 T', fun s hs => ?_, fun σ hσ => ?_⟩
    · rcases Finset.mem_insert.mp hs with hs | hs
      · subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
      · obtain ⟨q, hq0, hq, hqs⟩ := hT'alg s hs
        exact isAlgebraicOverSubfield_trans_of_genOver hL ⟨q, hq0, fun n => A.H_le (hq n), hqs⟩
    · have hσx : σ.1 x0 = x0 := hσ x0 (Finset.mem_insert_self _ _)
      exact hT' ⟨σ.1, hlift σ hσx⟩ fun s hs => hσ s (Finset.mem_insert_of_mem hs)
theorem eta_eq_neg_of_twisted_coboundary (hR : GaussFieldAbelConverse.RestrictionStatement) (hHy : EtaExistsUnique p) (hCL1 : ClassesOfPoint p) (X : Ctx p) (M : Mod X) (z : Pt M)
    (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hco : ignoresCocycleFailure res cc M.ab) (hfac : ∀ k : ℕ, pS A.H cc {y | ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab y i}) (x : z.G.CC)
    (hx : ∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))) :
    z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) := by
  classical
  have hG := GHom_ab_cocycle hR X M z L x0 F hL A res cc hres hV hco hfac
  obtain ⟨-, hβc, hβl, -⟩ := hCL1 X M z
  obtain ⟨-, hlin2, hneg, -⟩ := AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear hβl
  obtain ⟨cβ, hcβ, hcβ'⟩ := hβc
  have hinj : ∀ a a' : M.B, z.β a = z.β a' → a = a' := by
    intro a a' h
    have h1 : z.β (a - a') = 0 := by rw [sub_eq_add_neg, hlin2, hneg, h, add_neg_cancel]
    have h2 := hcβ' (a - a')
    rw [h1, norm_zero] at h2
    have h3 : ‖a - a'‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - a')]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  obtain ⟨-, -, -, -, hRr⟩ := hR p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hlift : ∀ δ : z.G.De, δ.1 x0 = x0 → δ.1 ∈ isometricAutFixing A.H := fun δ hx =>
    ⟨δ.2.1, fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a (A.H_le ha)⟩
  have hres1 : ∀ (δ : z.G.De) (hx : δ.1 x0 = x0), res ⟨δ.1, hlift δ hx⟩ = 1 := fun δ hx =>
    (hone _).2 fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a ha
  set κ : z.G.De → M.B := fun δ => M.ab (cc δ.1) with hκ
  obtain ⟨-, hH, -⟩ := hHy (M.d + 1) M.h z.G
  obtain ⟨-, -, -, hπc, -⟩ := hH κ hG
  obtain ⟨hGπ, hπ⟩ := hπc M.h (-LinearMap.id)
  obtain ⟨-, hgerm, -⟩ := hH _ hGπ
  have hEv : z.G.HoldsOnOpenGaussSubgroup (fun δ => z.P x δ = (fun σ => (-LinearMap.id : M.B →ₗ[ℤ_[p]] M.B) (κ σ)) δ) := by
    refine ⟨{x0}, fun s hs => ?_, fun δ hδ => ?_⟩
    · rw [Finset.mem_singleton] at hs; subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
    · have hδx : δ.1 x0 = x0 := hδ x0 (Finset.mem_singleton_self _)
      have h := hx ⟨δ.1, hlift δ hδx⟩
      rw [hres1 δ hδx] at h
      simp only [OneMemClass.coe_one, chi, map_one, Units.val_one, one_mul] at h
      have hex : ∃ a, z.β a = δ.1 x - x := ⟨-κ δ, by rw [hneg, ← h]⟩
      have hs := Classical.epsilon_spec hex
      apply hinj
      change z.β (z.G.PP z.β x δ) = _
      rw [show z.G.PP z.β x δ = Classical.epsilon fun a => z.β a = δ.1 x - x from rfl, hs]
      simp only [LinearMap.neg_apply, LinearMap.id_apply]
      rw [hneg, ← h]
  obtain ⟨-, hhy⟩ := hgerm (z.P x) hEv
  unfold Pt.eta
  rw [hhy]
  funext i k
  rw [hπ i k]
  simp [Pi.single_apply]
theorem exists_coboundary_of_forms_vanish (hHy : EtaExistsUnique p) (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hco : ignoresCocycleFailure res cc M.ab) (hfac : ∀ k : ℕ, pS A.H cc {y | ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab y i})
    (h0 : ∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) :
    ∃ x2 : z.G.CC, ∀ σ : isometricAutFixing L, σ.1 x2 - x2 = - z.β (M.ab (cc σ.1)) := by
  classical
  have hG := GHom_ab_cocycle GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ X M z L x0 F hL A res cc hres hV hco hfac
  set κ : z.G.De → M.B := fun δ => M.ab (cc δ.1) with hκ
  obtain ⟨-, hH, -⟩ := hHy (M.d + 1) M.h z.G
  obtain ⟨⟨u, T0, hT0, hT0'⟩, -⟩ := hH κ hG
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := exists_pair_foxDerivationMatrix M
  have hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w :=
    fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw
  obtain ⟨-, -, -, -, hRr⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hFL := FF_le_of_genOver₃ hL
  let jL : isometricAutFixing L → z.G.De := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hFL ha)⟩
  let jH : isometricAutFixing L → isometricAutFixing A.H := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (A.H_le ha)⟩
  have hres1 : ∀ σ : isometricAutFixing L, res (jH σ) = 1 := fun σ => (hone _).2 fun a ha => σ.2.2 a ha
  have hkadd : ∀ σ τ : isometricAutFixing L, M.ab (cc (σ * τ).1) = M.ab (cc σ.1) + M.ab (cc τ.1) := by
    intro σ τ
    have h := hco (jH σ) (jH τ) 1 (by rw [hres1 σ]; simp)
    have e : (σ * τ).1 = (jH σ * jH τ).1 := rfl
    rw [e, h, map_one, MulAut.one_apply]
    exact hadd _ (hV (jH σ)) _ (hV (jH τ))
  set y : z.G.CC := ∑ j, z.G.θ j * z.G.frm (z.c j) u with hy
  set φ : isometricAutFixing L → z.G.CC := fun σ => σ.1 (-y) - (-y) + z.β (M.ab (cc σ.1)) with hφ
  have hfixL : ∀ (σ : isometricAutFixing L) (a : M.B), σ.1 (z.β a) = z.β a := fun σ a => σ.2.2 _ (hFL (beta_mem_FF₂ z a))
  have hcoφ : ∀ σ τ : isometricAutFixing L, φ (σ * τ) = φ σ + ((isometricAutFixing L).subtype σ) (φ τ) := by
    intro σ τ
    simp only [hφ, Subgroup.coe_subtype, map_add, map_sub, hfixL, hkadd, beta_add₃]
    change σ.1 (τ.1 (-y)) - -y + (z.β (M.ab (cc σ.1)) + z.β (M.ab (cc τ.1))) = _
    ring
  have hT0L : finsetAlgebraicOver L T0 := fun s hs => by
    obtain ⟨q, hq0, hq, hqs⟩ := hT0 s hs
    exact ⟨q, hq0, fun n => hFL (hq n), hqs⟩
  obtain ⟨N, hNn, hNf, hNfix⟩ := exists_normal_finite_index_fixing_finset L T0 hT0L
  have hvan : ∀ n ∈ N, φ n = 0 := by
    intro n hn
    obtain ⟨-, hE⟩ := hT0' (jL n) (hNfix n hn)
    have hb := beta_ab_eq_coboundary z κ u (jL n) hE h0
    simp only [hφ]
    change n.1 (-y) - -y + z.β (κ (jL n)) = 0
    rw [hb, map_neg]
    ring
  obtain ⟨y2, hy2⟩ := coboundary_of_vanishes_on_finite_index_normal (isometricAutFixing L).subtype N φ hcoφ hvan
  refine ⟨-y - y2, fun σ => ?_⟩
  have := hy2 σ
  simp only [hφ, Subgroup.coe_subtype] at this
  rw [map_sub]
  linear_combination this
theorem exists_twisted_coboundary_norm_lt (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hco : ignoresCocycleFailure res cc M.ab) (hfac : ∀ k : ℕ, pS A.H cc {y | ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab y i}) (x : z.G.CC) (ε : ℝ) (hε : 0 < ε) :
    ∃ O : Set (padicInertiaSubgroup p), IsOpen O ∧ (1 : padicInertiaSubgroup p) ∈ O ∧ ∀ v ∈ O, ∃ σ : isometricAutFixing A.H, (res σ : padicInertiaSubgroup p) = v ∧
      ‖z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x + z.β (M.ab (cc σ.1))‖ < ε := by
  classical
  have h4 : 0 < ε / 4 := by positivity
  obtain ⟨-, -, -, hden, -⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 (hden ▸ Set.mem_univ x) _ h4
  rw [dist_eq_norm] at hd
  obtain ⟨k, hk⟩ := exists_norm_beta_lt_of_pow_dvd₂ z h4
  obtain ⟨T, hT, hT'⟩ := hfac k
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
  have h3 := hk _ (hT' σ fun s hs => hσ s (Finset.mem_insert_of_mem hs))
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
theorem exists_twisted_coboundary_solution (hHy : EtaExistsUnique p) (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hio : A.io = z.G.io) (hU : z.Grp A.U) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hco : ignoresCocycleFailure res cc M.ab) (hfac : ∀ k : ℕ, pS A.H cc {y | ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab y i})
    (h0 : ∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) :
    ∃ x : z.G.CC, ∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1)) := by
  obtain ⟨x, hx⟩ := exists_coboundary_of_forms_vanish hHy X M z L x0 F hL A res cc hres hV hco hfac h0
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := exists_pair_foxDerivationMatrix M
  obtain ⟨-, -, -, -, hall⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  have hone := (hall res hres).2.1
  have hσio : ∀ (σ : isometricAutFixing A.H) (a : ℂ_[p]),
      σ.1 (z.G.io a) = z.G.io (((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a) := fun σ a => hio ▸ hres σ a
  have hσθ : ∀ (σ : isometricAutFixing A.H) (j : Fin (M.d + 1)), σ.1 (z.G.θ j) = z.G.θ j := by
    intro σ j
    refine σ.2.2 _ ?_
    rw [A.H_eq]
    refine Subfield.subset_closure (Or.inl ?_)
    rw [A.H0_eq]
    exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))
  have hσχ : ∀ (σ : isometricAutFixing A.H) (u : padicAbsGaloisGroup p), σ.1 (z.G.io (chi p u)) = z.G.io (chi p u) := by
    intro σ u
    rw [hσio]
    exact congrArg z.G.io (padicAbsGalois_smul_algebraMap _ _)
  have hχ : ∀ σ τ : isometricAutFixing A.H, z.G.io (chi p ((res (σ * τ) : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) =
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * z.G.io (chi p ((res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) := by
    intro σ τ
    simp only [chi, map_mul, Subgroup.coe_mul, Units.val_mul]
  have hβ : ∀ σ τ : isometricAutFixing A.H, z.β (M.ab (cc (σ * τ).1)) = z.β (M.ab (cc σ.1)) +
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 (z.β (M.ab (cc τ.1))) := by
    intro σ τ
    let u : X.H0 := ⟨res σ, hU.2.1 (res σ).2⟩
    have hu : X.ρ u (cc τ.1) ∈ M.V := (hU.2.2.1 u (res σ).2 _).2 (hV τ)
    rw [hco σ τ u rfl, show M.ab (cc σ.1 * X.ρ u (cc τ.1)) = M.ab (cc σ.1) + M.ab (X.ρ u (cc τ.1)) from
      funext fun i => (hP.2.2.1 i).2 _ (hV σ) _ hu, beta_add₃]
    congr 1
    unfold Pt.β
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hU.2.2.2 u (res σ).2 _ (hV τ) j, map_mul, map_mul, hσθ, hσio]
    ring
  obtain ⟨y, hy⟩ := weight_one_cocycle_is_coboundary (AbsoluteGrothendieck.CompleteCurveLocalTheorem.W71.Ch.three_le_prime₂ X) z.G hL A res hres
    (fun σ => z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x + z.β (M.ab (cc σ.1)))
    (fun σ τ => by
      rw [hχ, hβ, map_add, map_sub, map_mul, hσχ, show (σ * τ).1 x = σ.1 (τ.1 x) from rfl]
      ring)
    (fun σ hσ => by
      have h := hx ⟨σ.1, σ.2.1, (hone σ).1 hσ⟩
      rw [hσ, OneMemClass.coe_one, io_chi_one, one_mul]
      linear_combination h)
    (exists_twisted_coboundary_norm_lt X M z L x0 F hL A res cc hres hco hfac x)
  refine ⟨x - y, fun σ => ?_⟩
  rw [map_sub]
  linear_combination hy σ
end
end ProPGrothendieck.MetabelianQuotients
