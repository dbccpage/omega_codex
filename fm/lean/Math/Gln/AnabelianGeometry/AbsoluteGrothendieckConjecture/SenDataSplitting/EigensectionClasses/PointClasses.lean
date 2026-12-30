import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.ArithmeticTorsor

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem exists_finset_eqv_representatives₂ {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ} {β : (Fin h → ℤ_[p]) → CC}
    (hc : holomorphicClosureProperties β) (x : Fin R → CC) (s : Finset (Fin R)) :
    ∃ XX : Finset CC, (∀ y ∈ XX, ∃ i ∈ s, Eqv β (x i) y) ∧ (∀ y ∈ XX, ∀ y' ∈ XX, Eqv β y y' → y = y') ∧
      ∀ i ∈ s, ∃ y ∈ XX, Eqv β y (x i) := by
  let r : CC → CC := fun y => Classical.epsilon (Eqv β y)
  have h1 : ∀ y, Eqv β y (r y) := fun y => Classical.epsilon_spec ⟨y, exponentEqv_refl hc y⟩
  refine ⟨s.image fun i => r (x i), fun y hy => ?_, fun y hy y' hy' e => ?_, fun i hi =>
    ⟨_, Finset.mem_image_of_mem _ hi, exponentEqv_symm hc (h1 _)⟩⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨i, hi, h1 _⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy'
    have h2 : Eqv β (x i) (x j) := exponentEqv_trans hc (exponentEqv_trans hc (h1 _) e) (exponentEqv_symm hc (h1 _))
    exact congrArg Classical.epsilon (funext fun t => propext
      ⟨exponentEqv_trans hc (exponentEqv_symm hc h2), exponentEqv_trans hc h2⟩)

theorem classesOfPoint_of_descent₂ (hEx : GenusZeroDataExist p) (hF : FunAuxiliaryStatement p) (hO : RestrictionToSigmaRingHom p) (h0 : FreeModuleSplittingOnSigma p) (hS : SplittingProperty p)
    (hD : EquivariantMapCommutesTheta p) (hA : Act_Cut p) (hAr : ArithmeticFormsExistDense p) (hH : EtaExistsUnique p) (hFl : EtaBoundByIndex p) (hR : GaussFieldAbelConverse.RestrictionStatement)
    (hX1 : GaussFieldAbelConverse.AxFixedFieldsTwistedInvariants) (hEt : GaussFieldAbelConverse.EtaFormProperties) (hDe : GaussFieldAbelConverse.DescentTheorem) (hK : GaussFieldAbelConverse.EigenvectorSumsEqKernel) : ClassesOfPoint p := by
  intro X M z
  classical
  obtain ⟨hc, hi, ⟨x, w, i0, hE, e0, e1, e2⟩, hv, U, hU, hle⟩ := finrank_eig_le_finrank_eig_twist hEx hF hO h0 hS hD hA z
  obtain ⟨hcont, c0, c00, hl⟩ := continuous_and_exists_norm_lower_bound z.G.io_norm (point_beta_eq_sum_single₃ z) hi
  have hrk : ∀ y, Module.finrank z.G.CC (Eig z.β z.T y) = z.m y + if Eqv z.β 0 y then 1 else 0 :=
    finrank_eig_eq_finrank_kernel_add_ite hc hE e0 e1 e2
  have hct : ∀ y, z.m y = ((Finset.univ.erase i0).filter fun i => Eqv z.β (x i) y).card := finrank_kernel_eq_card_filter_eqv hc hE e0 e1 e2
  have hcl : ∀ y, z.Cl y ↔ ∃ i ∈ Finset.univ.erase i0, Eqv z.β (x i) y := fun y => by
    rw [Pt.Cl, hct, Finset.card_pos, Finset.filter_nonempty_iff]
  have hmE : ∀ y y', Eqv z.β y y' → z.m y' = z.m y := fun y y' e => by
    rw [hct, hct]
    exact congrArg _ (Finset.filter_congr fun i _ =>
      ⟨fun h1 => exponentEqv_trans hc h1 (exponentEqv_symm hc e), fun h1 => exponentEqv_trans hc h1 e⟩)
  obtain ⟨-, act, -, -, -, hP, -⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.2 z
  have hz : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ y, Eqv z.β 0 y →
      Eqv z.β 0 (z.G.io (chi p u) * σ y) := by
    rintro σ u hu hσ y ⟨a, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
    exact ⟨M.ab (X.ρ ⟨u, hU.2.1 hu⟩ v), by
      rw [zero_add, zero_add]; exact chi_mul_map_beta_ab₂ z hU ⟨u, hU.2.1 hu⟩ hu hσ hv⟩
  have hm : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U → z.G.IsIsometricAutomorphismOver σ u → ∀ y,
      z.m (z.G.io (chi p u) * σ y) = z.m y := fun σ u hu hσ y => by
    have hb : z.G.io (chi p ((u⁻¹ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ⁻¹ (z.G.io (chi p u) * σ y) = y := by
      rw [map_mul, (ov_inv_of_ov hσ).2.1, smul_chi_eq_chi, ← mul_assoc, ← map_mul, ← chi_map_mul, Subgroup.coe_inv,
        inv_mul_cancel, chi_map_one, map_one, one_mul]
      exact σ.symm_apply_apply y
    have h1 := hle σ u hu hσ y
    have h2 := hle σ⁻¹ u⁻¹ (U.inv_mem hu) (ov_inv_of_ov hσ) (z.G.io (chi p u) * σ y)
    have h3 := hz σ⁻¹ u⁻¹ (U.inv_mem hu) (ov_inv_of_ov hσ) (z.G.io (chi p u) * σ y)
    rw [hb] at h2 h3
    have h4 := le_antisymm h1 h2
    rw [hrk, hrk, propext ⟨h3, hz σ u hu hσ y⟩] at h4
    exact (Nat.add_right_cancel h4).symm
  have hδ : ∀ (δ : z.G.De) y, z.m (δ.1 y) = z.m y := fun δ y => by
    simpa [chi_map_one] using hm δ.1 1 U.one_mem (ov_one_of_mem_De z.G δ) y
  obtain ⟨ε, ε0, hε⟩ := exists_pos_eqv_of_norm_sub_lt₂ hcont x
  have hnear : ∀ y y', z.Cl y → z.Cl y' → ‖y' - y‖ < ε → Eqv z.β y y' := fun y y' h1 h2 h3 => by
    obtain ⟨i, -, a, rfl⟩ := (hcl y).mp h1
    obtain ⟨j, -, b, rfl⟩ := (hcl y').mp h2
    have h4 := hε i j (a + -b) (by rw [hc.add, hc.neg]; convert h3 using 2; ring)
    exact exponentEqv_trans hc (exponentEqv_symm hc ⟨a, rfl⟩) (exponentEqv_trans hc h4 ⟨b, rfl⟩)
  refine ⟨⟨x, w, i0, hE, e0, e1, e2⟩, ⟨c0, c00, hl⟩, point_beta_eq_sum_single₃ z, ?_, fun XX hXX => ?_, hv, fun y => ⟨?_,
    mem_KK_iff_isEig_and_dd_eq_zero hc _ _ y, hrk y, fun y' e => ⟨hmE y y' e, ?_⟩, fun δ => hδ δ y⟩, ⟨U, hU, hm⟩, fun y hy => ?_⟩
  · obtain ⟨XX, h1, h2, h3⟩ := exists_finset_eqv_representatives₂ hc x (Finset.univ.erase i0)
    refine ⟨XX, fun y hy => (hcl y).mpr (h1 y hy), h2, fun y hy => ?_⟩
    obtain ⟨i, hi, e⟩ := (hcl y).mp hy
    obtain ⟨y0, h4, h5⟩ := h3 i hi
    exact ⟨y0, h4, exponentEqv_trans hc h5 e⟩
  · simp only [hct, Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => 1) fun i hi => ?_]
    · have := Fin.pos i0
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      omega
    · obtain ⟨y0, h1, h2⟩ := hXX.2.2 (x i) ((hcl _).mpr ⟨i, hi, exponentEqv_refl hc _⟩)
      rw [Finset.sum_eq_single_of_mem y0 h1 fun y hy hne =>
        if_neg fun h3 => hne (hXX.2.1 y0 h1 y hy (exponentEqv_trans hc h2 h3)).symm, if_pos (exponentEqv_symm hc h2)]
  · have := (hE.2.2.2.2 y).2.2.1
    exact Submodule.finiteDimensional_of_le (S₂ := Eig z.β z.T y) (Submodule.span_mono fun _ hv => hv.1)
  · obtain ⟨a, rfl⟩ := e
    refine congrArg z.G.hy (funext fun σ => congrArg Classical.epsilon (funext fun b => ?_))
    rw [map_add, σ.2.2 _ (point_beta_mem_baseField z a), add_sub_add_right_eq_sub]
  have hW : z.G.HoldsOnOpenGaussSubgroup (· ∈ classStabilizer₂ hc (point_beta_mem_baseField z) y) := gaussField_eventually_mono (eventually_norm_map_sub_lt y ε0) fun σ hσ =>
    hnear y _ hy (by rw [Pt.Cl, hδ]; exact hy) hσ
  have hG : z.G.IsContinuousHomOnOpenSubgroup (z.P y) := gHom_PP_of_stabiliser hc (point_beta_mem_baseField z) hi c00 hl hW
  have har := fun (U0 : Subgroup (padicInertiaSubgroup p)) (hU0 : IsOpen (U0 : Set (padicInertiaSubgroup p))) => exists_arithmetic_form_torsor_cocycle₄ hEx hAr hR hX1 z hc hi c00 hl y (U ⊓ U0)
    (hU.1.inter hU0) ε0 fun σ u hu hσ h1 => hnear y _ hy (by rw [Pt.Cl, hm σ u hu.1 hσ]; exact hy) h1
  have hbr : ∀ {L x0 F} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F), (∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y)) →
      (∀ i, GaussFieldAbelConverse.Hom L fun σ => z.P y (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ) i) ∧ ∃ D, isLogDerivations (z.G.ext hL) D ∧ ∀ i k,
        z.eta y i k * z.G.θ k = GaussFieldAbelConverse.eta (z.G.ext hL) (fun n => z.G.io (eps p n)) D
          (fun σ => z.P y (fixingAutInclusion₂ (baseField_le_of_genOver hL) σ) i) k := fun hL h1 => by
    have h2 := hom_comp_fixingAutInclusion (baseField_le_of_genOver hL) hG fun σ τ => PP_mul_eq_add hc (point_beta_mem_baseField z) hi (h1 σ) (h1 τ)
    obtain ⟨⟨D, hD⟩, h3⟩ := (hH _ M.h z.G).2.2 _ _ _ hL
    exact ⟨h2, D, hD, (h3 _ _ (fun _ => rfl) h2).2 D hD⟩
  refine ⟨hG, fun k => ?_, fun c hc0 k => ?_, fun h1 σ hσ => ?_, ?_⟩
  · rw [← euler_sum_beta_single_mul_hy_eq_zero hH (point_beta_eq_sum_single₃ z) (point_beta_mem_baseField z) hW hG k]
    simp only [Pt.E, GaussField₂.frm, Pt.β, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [form, Pi.single_apply, apply_ite, mul_assoc, Pt.eta, Pt.P]
  · obtain ⟨H, h1, -, -, h2⟩ := hc0
    obtain ⟨L, x0, F, hL, A, res, ρ, P, hio, hAU, hA0, hres, -, -, hco, hPP, hEq, hab⟩ := har H h1
    obtain ⟨-, D, hD, h3⟩ := hbr hL hEq
    have h4 := (hDe p z.G.CC (z.G.ext hL) A res _ D M.h ρ P (three_le_prime_of_ctx₃ X) hres (isKummerData_ext hEx.1 hL).1 hD hco).2.2.2
      0 c zero_ne_one (fun u a => by
        obtain ⟨v, hv, rfl⟩ := hP.2.2.2.1 a
        obtain ⟨h5, h6⟩ := hab u ⟨u, hA0 u.2⟩ rfl v hv
        have h7 := h2 ⟨u, hA0 u.2⟩ (hAU u.2).2 ⟨v, hv⟩ h5
        rw [h6, ← GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
        exact h7) k
    refine (mul_eq_zero.mp ?_).resolve_right (gaussField_theta_ne_zero₂ (G := z.G) k)
    refine Eq.trans ?_ h4
    unfold GaussFieldAbelConverse.weightedEtaCoeff
    rw [GaussField₂.frm, Finset.sum_mul, hio]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, h3]
    congr 2
    exact funext fun τ => (congrFun (hPP τ) i).symm
  · obtain ⟨L, x0, F, hL, A, res, ρ, P, -, -, -, hres, hρ, hcn, hco, hPP, hEq, -⟩ := har ⊤ isOpen_univ
    obtain ⟨-, D, hD, h3⟩ := hbr hL hEq
    have h4 := (hK p z.G.CC (z.G.ext hL) A res _ D M.h ρ P (three_le_prime_of_ctx₃ X) hres (isKummerData_ext hEx.1 hL).1 hD hρ hcn hco).1
      fun i k => by
        have h5 := h3 i k
        have h6 : z.eta y i k = 0 := congrFun (congrFun h1 i) k
        refine Eq.trans ?_ (h5.symm.trans (by rw [h6, zero_mul]))
        congr 1
        exact funext fun τ => congrFun (hPP τ) i
    let W' : Subgroup z.G.De := (MulAction.stabilizer (RingAut z.G.CC) x0).comap (isometricAutFixing z.G.FF).subtype
    have h5 := (hFl.1 _ z.G W' ⟨{x0}, fun s hs => Finset.mem_singleton.mp hs ▸
      ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩, fun τ hτ => hτ x0 (Finset.mem_singleton_self _)⟩).1
    obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h5 σ
    have h6 : ∀ a ∈ L, (σ ^ n).1 a = a := fun a ha => by
      rw [hL.2.2.2.2] at ha
      exact RingHom.eqOn_field_closure (f := ((σ ^ n).1 : z.G.CC →+* z.G.CC)) (g := RingHom.id _)
        (fun b hb => hb.elim ((σ ^ n).2.2 b) fun e => e ▸ hn) ha
    have h7 : z.P y (σ ^ n) = 0 := (hPP ⟨(σ ^ n).1, (σ ^ n).2.1, h6⟩).symm.trans (h4 _)
    have h8 : ∀ m : ℕ, z.P y (σ ^ m) = m • z.P y σ := fun m => by
      induction m with
      | zero => exact eq_of_beta_eq hc hi (by
          rw [zero_smul, hc.zero, pow_zero, Pt.P, beta_PP_eq_sub (classStabilizer₂ hc (point_beta_mem_baseField z) y).one_mem]
          exact sub_self y)
      | succ m ih =>
        rw [pow_succ, succ_nsmul, ← ih]
        exact PP_mul_eq_add hc (point_beta_mem_baseField z) hi ((classStabilizer₂ hc (point_beta_mem_baseField z) y).pow_mem hσ m) hσ
    have h9 := beta_PP_eq_sub hσ
    rw [show z.G.PP z.β y σ = 0 from (smul_eq_zero.mp ((h8 n).symm.trans h7)).resolve_left n0.ne', hc.zero] at h9
    exact sub_eq_zero.mp h9.symm
  · obtain ⟨-, L, x0, F, hL, hdeg, hfix⟩ := hFl.1 _ z.G _ hW
    have hEq : ∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y) := fun τ => (hfix (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ)).mp τ.2.2
    obtain ⟨h2, D, hD, h3⟩ := hbr hL hEq
    refine ⟨L, x0, F, hL, ?_, hfix, fun i k => ?_⟩
    · choose f hf1 hf2 using fun σ : z.G.De => (hcl (σ.1 y)).mp (by rw [Pt.Cl, hδ]; exact hy)
      have h4 : Function.Injective fun q : z.G.De ⧸ classStabilizer₂ hc (point_beta_mem_baseField z) y =>
          (⟨f q.out, hf1 _⟩ : ↥(Finset.univ.erase i0)) := fun q q' e => by
        have h5 : f q.out = f q'.out := congrArg Subtype.val e
        obtain ⟨a, ha⟩ := exponentEqv_trans hc (exponentEqv_symm hc (hf2 q.out)) (h5 ▸ hf2 q'.out)
        rw [← q.out_eq, ← q'.out_eq]
        refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ⟨a, q.out.1.injective ?_⟩)
        change q.out.1 (q.out.1.symm (q'.out.1 y)) = _
        rw [RingEquiv.apply_symm_apply, ha, map_add, q.out.2.2 _ (point_beta_mem_baseField z a)]
      have h6 := Nat.card_le_card_of_injective _ h4
      have := Fin.pos i0
      rw [Nat.card_eq_fintype_card (α := ↥(Finset.univ.erase i0)), Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin] at h6
      rw [hdeg, Subgroup.index]
      omega
    · have h4 := ((hEt p z.G.CC (z.G.ext hL) _ _ _ D (isKummerData_ext hEx.1 hL) hD).1 _ (h2 i)).2.2.1 k
      have h4' : z.eta y i k * z.G.θ k ∈ L := (h3 i k).symm ▸ h4
      have h5 := L.div_mem h4' (baseField_le_of_genOver hL (theta_mem_baseField z.G k))
      rwa [mul_div_cancel_right₀ _ (gaussField_theta_ne_zero₂ k)] at h5

end
end AbsoluteGrothendieck.W71.Ch
