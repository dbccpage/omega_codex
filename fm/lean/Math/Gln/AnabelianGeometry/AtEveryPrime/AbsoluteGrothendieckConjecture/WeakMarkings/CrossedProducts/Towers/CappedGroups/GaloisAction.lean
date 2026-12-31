import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.GaloisAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.CuspClassInvariance

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GmDatAtEveryPrime
open AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM.GmDat
variable (D : GmDatAtEveryPrime p)

abbrev gm_Y (hEx : GaussFieldDataExistenceAtEveryPrime p) : CtxAtEveryPrime p where
  H0 := D.cappedInertiaSubgroup
  F := D.gm_Q
  ρ := D.gm_ρY
  g := D.gU
  n := D.m
  α := fun j => D.cappedQuotientHom (D.αU j)
  β := fun j => D.cappedQuotientHom (D.βU j)
  x := fun a => D.cappedQuotientHom (D.y a.castSucc)
  hyp := D.marking_hypotheses_capped_quotient
  w01 := D.gm_hWY
  good := hEx.2.2.1 D.cappedInertiaSubgroup D.gm_Q D.gm_ρY D.gU D.m _ _ _ D.marking_hypotheses_capped_quotient D.gm_hWY D.e1 D.atCusp_capped_quotient

theorem gm_ρG_cont : Continuous fun q : D.G2 × D.U => D.gm_ρG q.1 q.2 := by
  show Continuous fun q : D.G2 × D.U => (⟨D.A.ρ1 (D.gm_inc q.1) q.2, D.arithmetic_action_mem_open_subgroup q.1 q.2 q.2.2⟩ : D.U)
  exact (D.A.cont.comp ((D.gm_inc_cont.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem gm_ρQ_mk (σ : D.G2) (z : D.U) : D.gm_ρQ σ (z : D.gm_Q) = ((D.gm_ρG σ z : D.U) : D.gm_Q) :=
  quotientInducedAut_mk D.gm_K (D.gm_ρG σ) (D.galois_action_mem_capping_kernel σ) (D.galois_action_symm_mem_capping_kernel σ) z

theorem galois_action_cappedQuotientHom (σ : D.G2) (z : D.U) : D.gm_ρQ σ (D.cappedQuotientHom z) = D.cappedQuotientHom (D.gm_ρG σ z) := D.gm_ρQ_mk σ z

theorem gm_ρQ_cont : Continuous fun q : D.G2 × D.gm_Q => D.gm_ρQ q.1 q.2 :=
  quotientInducedAut_cont D.gm_K D.gm_ρG D.galois_action_mem_capping_kernel D.galois_action_symm_mem_capping_kernel D.gm_ρG_cont

theorem gm_co_cont' : Continuous fun q : D.G2 × D.G2 => D.gm_co q.1 q.2 := by
  show Continuous fun q : D.G2 × D.G2 => (⟨D.A.co (D.gm_inc q.1) (D.gm_inc q.2), D.gm_co_mem q.1 q.2⟩ : D.U)
  exact (D.A.co_cont.comp ((D.gm_inc_cont.comp continuous_fst).prodMk
    (D.gm_inc_cont.comp continuous_snd))).subtype_mk _

theorem gm_co_cont : Continuous fun q : D.G2 × D.G2 => D.cappedQuotientHom (D.gm_co q.1 q.2) :=
  D.continuous_cappedQuotientHom.comp D.gm_co_cont'

theorem gm_ρQ_mul (s t : D.G2) (y : D.gm_Q) : D.gm_ρQ s (D.gm_ρQ t y) =
    D.cappedQuotientHom (D.gm_co s t) * D.gm_ρQ (s * t) y * (D.cappedQuotientHom (D.gm_co s t))⁻¹ := by
  induction y using QuotientGroup.induction_on with | _ z => ?_
  simp only [gm_ρQ_mk]
  show D.cappedQuotientHom _ = D.cappedQuotientHom _ * D.cappedQuotientHom _ * (D.cappedQuotientHom _)⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  show D.A.ρ1 (D.gm_inc s) (D.A.ρ1 (D.gm_inc t) z) =
    D.A.co (D.gm_inc s) (D.gm_inc t) * D.A.ρ1 (D.gm_inc (s * t)) z * (D.A.co (D.gm_inc s) (D.gm_inc t))⁻¹
  rw [map_mul D.gm_inc, D.A.ρ_mul]

theorem gm_co_co (s t u : D.G2) : D.gm_ρQ s (D.cappedQuotientHom (D.gm_co t u)) * D.cappedQuotientHom (D.gm_co s (t * u)) =
    D.cappedQuotientHom (D.gm_co s t) * D.cappedQuotientHom (D.gm_co (s * t) u) := by
  rw [galois_action_cappedQuotientHom, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  show D.A.ρ1 (D.gm_inc s) (D.A.co (D.gm_inc t) (D.gm_inc u)) * D.A.co (D.gm_inc s) (D.gm_inc (t * u)) =
    D.A.co (D.gm_inc s) (D.gm_inc t) * D.A.co (D.gm_inc (s * t)) (D.gm_inc u)
  rw [map_mul D.gm_inc, map_mul D.gm_inc]
  exact D.A.co_co _ _ _

theorem gm_co_one_left (t : D.G2) : D.cappedQuotientHom (D.gm_co 1 t) = 1 := by
  have h : D.gm_co 1 t = 1 := Subtype.ext (by
    show D.A.co (D.gm_inc 1) (D.gm_inc t) = 1
    rw [map_one]
    exact D.A.co_one_left _)
  rw [h, map_one]

theorem gm_co_one_right (s : D.G2) : D.cappedQuotientHom (D.gm_co s 1) = 1 := by
  have h : D.gm_co s 1 = 1 := Subtype.ext (by
    show D.A.co (D.gm_inc s) (D.gm_inc 1) = 1
    rw [map_one]
    exact D.A.co_one_right _)
  rw [h, map_one]

theorem gm_co_in (s t : D.G2) (hs : (s : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p) (ht : (t : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p) :
    D.cappedQuotientHom (D.gm_co s t) = 1 := by
  have h : D.gm_co s t = 1 := Subtype.ext (D.A.co_in (D.gm_inc s) (D.gm_inc t) hs ht)
  rw [h, map_one]

theorem gm_ρG_y (e : Fin (D.m + 1)) (σ : D.G2) : ∃ w : D.U, D.gm_ρG σ (D.y e) =
    w * D.ye e (Multiplicative.ofAdd ((D.A.u (D.gm_inc σ) : ℤ_[p]ˣ) : ℤ_[p])) * w⁻¹ := by
  obtain ⟨w, hw, hwe⟩ := D.hkeep e (D.gm_inc σ) σ.2
  refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
  rw [gm_ρG_apply, hwe]
  rfl

abbrev cappedArithmeticAction (hEx : GaussFieldDataExistenceAtEveryPrime p) (ht : HasHodgeTateOpenHomology D.gm_ρQ) : ArithAtEveryPrime (D.gm_Y hEx) where
  G1 := D.G2
  G1_open := D.galoisSubgroup_isOpen
  ρ1 := D.gm_ρQ
  co := fun σ τ => D.cappedQuotientHom (D.gm_co σ τ)
  cont := D.gm_ρQ_cont
  co_cont := D.gm_co_cont
  ρ_mul := D.gm_ρQ_mul
  co_co := D.gm_co_co
  co_one_left := D.gm_co_one_left
  co_one_right := D.gm_co_one_right
  co_in := D.gm_co_in
  mem := fun _ => Iff.rfl
  res := by
    intro τ σ hστ
    ext q
    induction q using QuotientGroup.induction_on with | _ z => ?_
    show D.gm_ρQ σ (z : D.gm_Q) = D.gm_ρY τ (D.cappedQuotientHom z)
    rw [gm_ρQ_mk, ← D.cappedQuotientHom_inertia_action]
    show D.cappedQuotientHom (D.gm_ρG σ z) = D.cappedQuotientHom (D.restrictedInertiaAction τ z)
    congr 1
    apply Subtype.ext
    rw [gm_ρG_apply]
    show _ = ((D.ρU (Subgroup.inclusion D.cappedInertiaSubgroup_le τ) z : D.U) : D.X.F)
    rw [D.hρU, D.A.res ⟨τ, _⟩ (D.gm_inc σ) hστ]
    rfl
  u := D.A.u.comp D.gm_inc
  u_cont := D.A.u_cont.comp D.gm_inc_cont
  u_in := fun σ hσ => D.A.u_in (D.gm_inc σ) hσ
  marked := by
    intro c
    refine ⟨D.cappedQuotientHom.comp (D.ye c.castSucc), D.continuous_cappedQuotientHom.comp (D.continuous_family₂ _), ?_, fun σ => ?_⟩
    · show D.cappedQuotientHom (D.ye c.castSucc _) = _
      rw [D.cuspParam_one]
    · obtain ⟨w, hw⟩ := D.gm_ρG_y c.castSucc σ
      refine ⟨D.cappedQuotientHom w, ?_⟩
      show D.gm_ρQ σ (D.y c.castSucc : D.gm_Q) = _
      rw [gm_ρQ_mk, hw]
      rfl
  ht := ht

theorem gm_cap (hEx : GaussFieldDataExistenceAtEveryPrime p) (ht : HasHodgeTateOpenHomology D.gm_ρQ) : AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CapAtEveryPrime D.A (D.cappedArithmeticAction hEx ht) D.U D.y0 D.cappedQuotientProjection := by
  refine ⟨D.hU, D.hy0, ?_, ?_, ?_, ?_, ?_, ?_, D.galoisSubgroup_le, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (D.U : Set D.X.F).domRestrict D.cappedQuotientProjection = fun u : D.U => (u : D.gm_Q) := by
      funext u
      exact D.cappedQuotientProjection_coe u
    rw [this]
    exact D.continuous_cappedQuotientHom
  · intro u hu u' hu'
    have h1 := D.cappedQuotientProjection_coe ⟨u * u', D.U.mul_mem hu hu'⟩
    have h2 := D.cappedQuotientProjection_coe ⟨u, hu⟩
    have h3 := D.cappedQuotientProjection_coe ⟨u', hu'⟩
    change D.cappedQuotientProjection (u * u') = D.cappedQuotientProjection u * D.cappedQuotientProjection u'
    rw [h1, h2, h3]
    rfl
  · intro γ
    induction γ using QuotientGroup.induction_on with | _ z => ?_
    exact ⟨z, z.2, D.cappedQuotientProjection_coe z⟩
  · exact D.gm_ker
  · exact D.gm_cusp
  · exact fun τ hτ => D.hH1 (D.cappedInertiaSubgroup_le hτ)
  · intro σ σ' hσ u hu
    have hσ' : σ = D.gm_inc σ' := Subtype.ext hσ
    subst hσ'
    refine ⟨D.arithmetic_action_mem_open_subgroup σ' u hu, ?_⟩
    have h2 := D.cappedQuotientProjection_coe ⟨u, hu⟩
    have h1 := D.cappedQuotientProjection_coe (D.gm_ρG σ' ⟨u, hu⟩)
    change D.cappedQuotientProjection ((D.gm_ρG σ' ⟨u, hu⟩ : D.U) : D.X.F) = D.gm_ρQ σ' (D.cappedQuotientProjection u)
    rw [h1, h2]
    exact (D.gm_ρQ_mk σ' _).symm

end GmDatAtEveryPrime

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_open_act_cusp_eq_conj_power_atEveryPrime (hCus : Cus_Cut_atEveryPrime p) {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (U : Subgroup X.F) (hU : IsOpen (U : Set X.F))
    (y : U) (hy : (y : X.F) ≠ 1) (c : Fin X.n) (hl : IsLift U (X.x c) y) :
    ∃ (e : Multiplicative ℤ_[p] →* U) (O : Set (padicAbsGaloisGroup p)), Continuous e ∧ e (Multiplicative.ofAdd 1) = y ∧
      IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O → ∃ w ∈ U, A.ρ1 σ y =
        w * (e (Multiplicative.ofAdd ((A.u σ : ℤ_[p]ˣ) : ℤ_[p])) : X.F) * w⁻¹ := by
  obtain ⟨s, hs⟩ := hl
  have h1 := mem_procyclic_self₃ (y : X.F)
  rw [hs] at h1
  have h2 : s⁻¹ * y * s ∈ Cyc (X.x c) := by simpa [mul_assoc] using cyc_conj_mem s⁻¹ h1.1
  obtain ⟨μ, hμ⟩ := exists_padicHom_eq_of_mem_procyclic _ (continuous_cuspPadicPower_atEveryPrime A c) _ (cuspPadicPower_one_atEveryPrime A c) h2
  have hyμ : s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹ = y := by rw [hμ]; group
  obtain ⟨O, hO, hO1, hOk⟩ := act_conj_cuspPadicPower_eq_conj_near_one_atEveryPrime A hCus U hU c s μ (hyμ ▸ y.2) (hyμ ▸ hy)
  let e0 : Multiplicative ℤ_[p] →* X.F := (MulAut.conj s).toMonoidHom.comp ((gmEAtEveryPrime A c).comp (GmDat.padicMulLeftHom μ))
  have he0 : Continuous e0 :=
    (continuous_const.mul ((continuous_cuspPadicPower_atEveryPrime A c).comp (GmDat.continuous_padicMulLeftHom μ))).mul continuous_const
  have he1 : e0 (Multiplicative.ofAdd 1) = y := by
    show s * gmEAtEveryPrime A c (Multiplicative.ofAdd (μ * 1)) * s⁻¹ = y
    rw [mul_one, hyμ]
  have hmem : ∀ b, e0 b ∈ U := fun b =>
    procyclic_le_of_isClosed₂ (Subgroup.isClosed_of_isOpen _ hU) y.2 (padicHom_apply_mem_procyclic e0 he0 _ he1 (Multiplicative.toAdd b))
  refine ⟨e0.codRestrict U hmem, O, he0.subtype_mk _, Subtype.ext he1, hO, hO1, fun σ hσ => ?_⟩
  obtain ⟨w, hw, h⟩ := hOk σ hσ
  rw [hyμ] at h
  exact ⟨w, hw, h⟩

theorem GmDatAtEveryPrime.gm_ht (D : GmDatAtEveryPrime p) : HasHodgeTateOpenHomology D.gm_ρQ :=
  hodgeTate_of_surjective_equivariant_atEveryPrime D.galoisSubgroup_isOpen D.gm_ρG D.gm_ρQ D.cappedQuotientHom D.continuous_cappedQuotientHom D.cappedQuotientHom_surjective (fun σ z => (D.gm_ρQ_mk σ z).symm)
    D.X.hyp.1.1 (hodgeTate_restrict_subgroup D.galoisSubgroup_le D.U D.hU D.A.ρ1 D.gm_ρG D.gm_ρG_apply D.A.ht)

theorem cap_main_atEveryPrime (hEx : GaussFieldDataExistenceAtEveryPrime p) (hCus : Cus_Cut_atEveryPrime p) : QuotientByCuspInertiaAtEveryPrime p := by
  intro X A c0 c t hAt hne
  obtain ⟨N, hN, hNt, c1, s, hs⟩ := exists_subgroup_separating_cusp_double_cosets_atEveryPrime X A c0 c t hne
  refine ⟨N, hN, fun U hU hUN => ⟨?_, fun y0 hy0 => ?_⟩⟩
  · obtain ⟨_, m, _, _, y, -, -, h⟩ := exists_markSys_last_cusp_eq_inf_atEveryPrime X c t U hU
    exact ⟨_, h⟩
  obtain ⟨g', m, α', β', y, hM, hCO, ⟨v, hv, hlast⟩, hm, hy1, e1, he1⟩ := exists_marking_with_last_cusp_conj_atEveryPrime hCus X A c0 c t U hU
    (fun h n hn => hNt h n (hUN hn)) c1 s (fun j k u hu => hs j k u (hUN hu)) y0 hy0
  obtain ⟨H1, hH1, ρU, hρU, hMU, -, hWU⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup_atEveryPrime p X.H0 X.F X.ρ X.g X.n X.α X.β X.x X.hyp
    U g' (m + 1) α' β' y hU hM hCO
  have hk := fun e => (hCO.1 e).elim fun c' h => exists_open_act_cusp_eq_conj_power_atEveryPrime hCus A U hU (y e) (hy1 e) c' h
  choose ye O continuous_family₂ cuspParam_one hO hO1 hOk using hk
  obtain ⟨OU, hOU, hOU1, hOUk⟩ := exists_open_nhds_one_action_preserves_atEveryPrime A U hU
  obtain ⟨Gc, hGco, -, hGc⟩ := A.co_small U hU
  obtain ⟨OH, hOH, hOHe⟩ := isOpen_induced_iff.1 hMU.1.2.1
  have hOH1 : (1 : padicAbsGaloisGroup p) ∈ OH := by
    have : (1 : padicInertiaSubgroup p) ∈ (H1 : Set (padicInertiaSubgroup p)) := H1.one_mem
    rw [← hOHe] at this
    exact this
  obtain ⟨M, hMs⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((((A.G1_open.inter hOU).inter hOH).inter (isOpen_iInter_of_finite hO)).inter hGco)
    ⟨⟨⟨⟨A.G1.one_mem, hOU1⟩, hOH1⟩, Set.mem_iInter.2 hO1⟩, Gc.one_mem⟩
  have hy0U : y0 ∈ U := by
    have := mem_procyclic_self₃ y0
    rw [hy0] at this
    exact this.2
  let D : GmDatAtEveryPrime p :=
    { X := X, A := A, U := U, hU := hU, y0 := y0, gU := g', m := m, αU := α', βU := β', y := y, hM := hM
      hCO := hCO, v := v, hv := hv, hlast := hlast, hy0 := hy0U, hm := hm, c0 := c0, hAt0 := hAt, e1 := e1
      he1 := he1, H1 := H1, hH1 := hH1, ρU := ρU, hρU := hρU, hMU := hMU, hWU := hWU X.w01
      G2 := M.toSubgroup, galoisSubgroup_isOpen := M.isOpen', galoisSubgroup_le := fun σ hσ => (hMs hσ).1.1.1.1
      mem_inertiaSubgroup_of_mem := fun τ hτ => by
        have : τ ∈ Subtype.val ⁻¹' OH := (hMs hτ).1.1.2
        rw [hOHe] at this
        exact this
      action_mem_openSubgroup := fun σ hσ => hOUk σ (hMs hσ).1.1.1.2
      factorSystem_mem_openSubgroup := fun s t hs ht => hGc s t (hMs hs).2 (hMs ht).2
      ye := ye, continuous_family₂ := continuous_family₂, cuspParam_one := cuspParam_one
      hkeep := fun e σ hσ => hOk e σ (Set.mem_iInter.1 (hMs hσ).1.2 e) }
  exact ⟨D.gm_Y hEx, D.cappedArithmeticAction hEx D.gm_ht, D.cappedQuotientProjection, D.gm_cap hEx D.gm_ht, hm, e1, D.atCusp_capped_quotient⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM

end
