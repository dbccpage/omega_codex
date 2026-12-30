import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.ClosedGroupClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.CuspSectionCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.MarkedGroupClasses

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Tors val es Eqv onZ dd Hol chi form eps)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (surfSys_image_of_markSys conj_cusp_mem_rad rad_le_of_conj_cusps_mem isClosed_rad₂ y_rad cusp_vectors_linearIndependent shiftedSectionSpan isEig_es_smul_and_dd_eq_zero)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem classesOfPoint_of_gradedSenMatrixExists_atEveryPrime (hEx : Up.L0.MarkedGroupDataExist₂AtEveryPrime p) (hGr : Up.L0.GradedOrGrowthStatementAtEveryPrime p) (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) : L0.ClassesOfPointAtEveryPrime p := by
  classical
  intro X M z
  obtain ⟨u1, u2, u3, ⟨X0, hX0⟩, u5, u6, u7, ⟨U, hU, u8⟩, u9⟩ := marked_classesOfPoint_of_gradedSenMatrixExists_atEveryPrime hEx hGr hEg X.P M.up z.up
  obtain ⟨n, xc, U', hU'o, hU'U, hn, hxc, hct, hσ⟩ := eucl_cnt_atEveryPrime hEx hGr hEg z hU
  have hc : holomorphicClosureProperties z.β := (eucl_exp_atEveryPrime z.up).cl
  have hadd := eucl_m_add_atEveryPrime hGr z
  have hmE : ∀ x x', Eqv z.β x x' → z.m x' = z.m x := fun x x' e => by
    have h1 := ((u7 x).2.2.2.1 x' e).1
    rw [← hadd, ← hadd, hct, hct, card_filter_eqv_congr hc xc e] at h1
    exact Nat.add_right_cancel h1
  have hm : ∀ (σ : RingAut z.G.CC) (u : padicInertiaSubgroup p), u ∈ U' → z.G.IsIsometricAutomorphismOver σ u → ∀ x,
      z.m (z.G.io (chi p u) * σ x) = z.m x := fun σ u hu h x => by
    have h1 : z.up.m (z.G.io (chi p u) * σ x) = z.up.m x := u8 σ u (hU'U hu) h x
    rw [← hadd, ← hadd, hσ σ u hu h] at h1
    exact Nat.add_right_cancel h1
  have hδ : ∀ (δ : z.G.De) y, z.m (δ.1 y) = z.m y := fun δ y => by
    simpa [chi_map_one] using hm δ.1 1 U'.one_mem (ov_one_of_mem_De z.G δ) y
  have hup : ∀ x, z.Cl x → z.up.RepresentsMarkedClass₂ x := fun x hx => lt_of_lt_of_le hx (hadd x ▸ Nat.le_add_right _ _)
  have hfl : ∀ Q : z.G.CC → Prop, ∃ Y : Finset z.G.CC, ∀ {x}, x ∈ Y ↔ x ∈ X0 ∧ Q x := fun Q =>
    ⟨X0.filter Q, Finset.mem_filter⟩
  obtain ⟨X1, hX1⟩ := hfl z.Cl
  have hR : z.Reps X1 := by
    refine ⟨fun x hx => (hX1.1 hx).2, fun x hx x' hx' => hX0.2.1 x (hX1.1 hx).1 x' (hX1.1 hx').1, fun x hx => ?_⟩
    obtain ⟨x0, h1, h2⟩ := hX0.2.2 x (hup x hx)
    exact ⟨x0, hX1.2 ⟨h1, lt_of_lt_of_eq hx (hmE x0 x h2)⟩, h2⟩
  have hS : ∀ XX, z.Reps XX → ∑ x ∈ XX, z.m x + 1 = M.R := by
    intro XX hXX
    obtain ⟨Y, hY0⟩ := hfl fun x => z.m x = 0
    have hd : Disjoint XX Y := Finset.disjoint_left.2 fun x h1 h2 => (hXX.1 x h1).ne' (hY0.1 h2).2
    have hY : z.up.Reps (XX ∪ Y) := by
      refine ⟨fun x hx => (Finset.mem_union.1 hx).elim (fun h => hup x (hXX.1 x h))
        fun h => hX0.1 x (hY0.1 h).1, fun x hx x' hx' e => ?_, fun x hx => ?_⟩
      · have h0 := hmE x x' e
        rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_union.1 hx' with h' | h'
        · exact hXX.2.1 x h x' h' e
        · exact absurd (h0.symm.trans (hY0.1 h').2) (hXX.1 x h).ne'
        · exact absurd (h0.trans (hY0.1 h).2) (hXX.1 x' h').ne'
        · exact hX0.2.1 x (hY0.1 h).1 x' (hY0.1 h').1 e
      · by_cases h : z.Cl x
        · obtain ⟨x0, h1, h2⟩ := hXX.2.2 x h
          exact ⟨x0, Finset.mem_union_left _ h1, h2⟩
        · obtain ⟨x0, h1, h2⟩ := hX0.2.2 x hx
          exact ⟨x0, Finset.mem_union_right _ (hY0.2
            ⟨h1, (hmE x0 x h2).symm.trans (Nat.eq_zero_of_not_pos h)⟩), h2⟩
    have h1 : ∑ x ∈ XX ∪ Y, z.up.m x + 1 = M.FreeModuleRank₂ := u5 _ hY
    have h2 : ∑ x ∈ XX ∪ Y, Module.finrank z.G.CC (z.CuspSections₂ x) = n := by
      simp only [hct]
      exact sum_card_filter_eqv_eq hc xc hY.2.1 fun f => hY.2.2 _ (hxc f)
    have h3 : ∑ x ∈ Y, z.m x = 0 := Finset.sum_eq_zero fun x hx => (hY0.1 hx).2
    simp only [← hadd, Finset.sum_add_distrib] at h1
    rw [h2, Finset.sum_union hd, h3] at h1
    omega
  refine ⟨u1, u2, u3, ⟨_, hR⟩, hS, fun v hv => M.hab v hv ▸ u6 v hv, fun x => ⟨(u7 x).1, (u7 x).2.1, ?_,
    fun x' e => ⟨hmE x x' e, ((u7 x).2.2.2.1 x' e).2⟩, fun δ => hδ δ x⟩, ⟨U', eucl_grp_atEveryPrime z hU hU'o hU'U, hm⟩,
    fun y hy => ?_⟩
  · rw [hadd]
    exact (u7 x).2.2.1
  obtain ⟨hG, v2, v3, v4, L1, x1, F1, hL1, -, hfix1, -⟩ := u9 y (hup y hy)
  refine ⟨hG, v2, fun c h => v3 c (eucl_wt_atEveryPrime h), v4, ?_⟩
  have hmem : ∀ a, z.β a ∈ z.G.FF := eucl_β_mem_atEveryPrime z.up
  have hW : z.G.HoldsOnOpenGaussSubgroup (· ∈ classStabilizer₂ hc hmem y) := by
    refine ⟨{x1}, fun s hs => Finset.mem_singleton.mp hs ▸
      ⟨F1, hL1.1.ne_zero, fun n => (hL1.2.1 n).1, hL1.2.2.1⟩, fun τ hτ => (hfix1 τ).1 fun a ha => ?_⟩
    rw [hL1.2.2.2.2] at ha
    exact RingHom.eqOn_field_closure (f := (τ.1 : z.G.CC →+* z.G.CC)) (g := RingHom.id _)
      (fun b hb => hb.elim (τ.2.2 b) fun e => e ▸ hτ x1 (Finset.mem_singleton_self _)) ha
  obtain ⟨-, L, x0, F, hL, hdeg, hfix⟩ := (etaBoundByIndex_holds p).1 _ z.G _ hW
  have hEq : ∀ τ : isometricAutFixing L, Eqv z.β y (τ.1 y) := fun τ => (hfix (fixingAutInclusion₂ (baseField_le_of_genOver hL) τ)).mp τ.2.2
  have h2 := hom_comp_fixingAutInclusion (baseField_le_of_genOver hL) hG fun σ τ => PP_mul_eq_add hc hmem (eucl_inj_atEveryPrime z.up hEx) (hEq σ) (hEq τ)
  obtain ⟨⟨D, hD⟩, h3'⟩ := (etaExistsUnique_holds₂ p _ M.h z.G).2.2 _ _ _ hL
  have h3 := (h3' _ _ (fun _ => rfl) h2).2 D hD
  refine ⟨L, x0, F, hL, ?_, hfix, fun i k => ?_⟩
  · choose f hf1 hf2 using fun σ : z.G.De => hR.2.2 (σ.1 y) (by rw [PtAtEveryPrime.Cl, hδ]; exact hy)
    have h4 : Function.Injective fun q : z.G.De ⧸ classStabilizer₂ hc hmem y =>
        (⟨f q.out, hf1 _⟩ : ↥X1) := fun q q' e => by
      have h5 : f q.out = f q'.out := congrArg Subtype.val e
      obtain ⟨a, ha⟩ := exponentEqv_trans hc (exponentEqv_symm hc (hf2 q.out)) (h5 ▸ hf2 q'.out)
      rw [← q.out_eq, ← q'.out_eq]
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ⟨a, q.out.1.injective ?_⟩)
      change q.out.1 (q.out.1.symm (q'.out.1 y)) = _
      rw [RingEquiv.apply_symm_apply, ha, map_add, q.out.2.2 _ (hmem a)]
    have h6 := Nat.card_le_card_of_injective _ h4
    rw [Nat.card_eq_fintype_card (α := ↥X1), Fintype.card_coe] at h6
    have h7 : X1.card • 1 ≤ ∑ x ∈ X1, z.m x := Finset.card_nsmul_le_sum _ z.m 1 hR.1
    have h8 := hS _ hR
    rw [smul_eq_mul, mul_one] at h7
    rw [hdeg, Subgroup.index]
    omega
  · have h4 := ((GaussFieldAbelConverse.etaFormProperties_holds₂ p z.G.CC (z.G.ext hL) _ _ _ D (isKummerData_ext hEx.1 hL) hD).1 _ (h2 i)).2.2.1 k
    have h4' : z.eta y i k * z.G.θ k ∈ L := (h3 i k).symm ▸ h4
    have h5 := L.div_mem h4' (baseField_le_of_genOver hL (theta_mem_baseField z.G k))
    rwa [mul_div_cancel_right₀ _ (gaussField_theta_ne_zero₂ k)] at h5

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
