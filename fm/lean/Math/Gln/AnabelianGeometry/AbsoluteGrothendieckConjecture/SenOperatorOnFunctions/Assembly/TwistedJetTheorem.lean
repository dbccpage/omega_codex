import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.TwistedJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.InvarianceStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConjugatorsNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.CoverLemmas
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem top_inv_pol {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (N : Subgroup F)
    (hN : IsOpen (N : Set F)) (e : F → ℂ_[p]) (he : ∀ v ∈ N, ∀ y, e (v * y) = e y) : e ∈ Pol p N 1 := by
  refine ⟨IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_), ?_⟩
  · have : ∀ᶠ z in 𝓝 y, z * y⁻¹ ∈ N :=
      (continuous_id.mul continuous_const).continuousAt.eventually_mem (hN.mem_nhds (by simp))
    exact this.mono fun z hz => by simpa using he _ hz y
  · intro l hl h1 y
    match l, h1 with
    | [v], _ => simp [dif, he v (hl v (by simp))]

theorem hodgeTateJetsOfOpenSubgroup_of_polynomialFunctionsSpan (hE : AuxiliaryIntermediateStatement p) (hA : AlgebraicStep p) (hN : SenOperatorEquivariance p) (hWt : WeightVectorIsEigenvector p) (hS : EigenSpanSpannedByWeightVectors p)
    (hF : PolyDifferenceFiniteDim p) (hQ : BidegreeSpaceBasicProperties p) (hY : PolynomialFunctionStatement p) (hI : InvarianceStep p) (h3 : P3_Cut p) : HodgeTateJetsOfOpenSubgroup p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc V hVo ψ hψ
  classical
  have hp2 : p ≠ 2 := hM.1.1
  have hAct : isJointlyContinuousAction p H0 F ρ := hM.1.2.2.2.2.1
  have hC := senOnFunctions_setting_holds p H0 F ρ g n α β x hM hW c hc
  obtain ⟨T, hT⟩ := hE hp2 F (ac p ρ)
  obtain ⟨T', hT'⟩ := hE hp2 _ (diagonalInertiaAction p ρ)
  set N := (ψ.ker.map V.subtype).normalCore with hNdef
  have hNo : IsOpen (N : Set F) := AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.isOpen_normalCore_of_isOpen₄ _
    (hVo.isOpenEmbedding_subtypeVal.isOpenMap _ (hψ.1.isOpen_fiber 1))
  have hNn : N.Normal := Subgroup.normalCore_normal _
  have hNk : ∀ v ∈ N, ∃ h : v ∈ V, ψ ⟨v, h⟩ = 1 := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := Subgroup.normalCore_le _ hv
    exact ⟨u.2, hu⟩
  have hNV : N ≤ V := fun v hv => (hNk v hv).1
  set ψc : V → ℂ_[p] := fun v => (ψ v : ℂ_[p]) with hψc
  have hψ1 : ∀ v : V, (v : F) ∈ N → ψ v = 1 := fun v hv => (hNk v hv).2
  have hJ : ∀ j f, IsTwistedJetFunctional p V ψ j f → f ∈ BidegreeFunctionals p ρ N (TotalDegreeBelow j) := fun j f hf =>
    (hY H0 F ρ hC N hNn hNo j f).1.1 ⟨hf.1, hf.2.1,
      fun u hu v hv w hw => hf.2.2.1 u (hNV hu) v (hNV hv) w (hNV hw), fun l hl h1 y => by
        obtain ⟨l', h2, h4⟩ := exists_dif_eq_twistedDifference p V ψc N hNV (fun v hv => by simp [hψc, hψ1 v hv]) l hl
        rw [h4]; exact hf.2.2.2 l' (h2.trans h1) y⟩
  have polarization_condition := (hQ H0 F ρ hC N hNn hNo).2.2.2.2.2.2.2.2.1
  have hP := h3 H0 F ρ g n α β x hM hW c hc T hT N hNn hNo
  refine ⟨fun j => ?_, fun H k f hHo hH hf0 hf hw => ?_⟩
  swap
  · have e := hWt hp2 F _ T hT f ((hF H0 F ρ hC T hT N hNn hNo 2).1 f (polarization_condition 1 (hJ 1 f hf))).1 H k hHo
      fun σ hσ y => by rw [ac, dif_pos (hH hσ)]; exact hw ⟨σ, hH hσ⟩ hσ y
    have := hP 1 f (hJ 1 f hf)
    rw [fallingFactorial_apply_eigenvector T _ _ f e, smul_eq_zero] at this
    have := this.resolve_right hf0
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, mul_eq_zero,
      sub_eq_zero] at this
    exact this.imp (fun h => by exact_mod_cast h) fun h => by exact_mod_cast h
  have lin := fun l => twistedDifference_sub_mul p ψc l
  have lin0 : ∀ l, twistedDifference ψc l (fun _ => 0) = 0 := fun l => by simpa using lin l 1 (fun _ => 0) (fun _ => 0)
  let S : Submodule ℂ_[p] (F → ℂ_[p]) :=
    { carrier := {f | IsTwistedJetFunctional p V ψ j f}
      zero_mem' := ⟨continuous_const, rfl, by simp, fun l _ y => by simpa using lin0 l⟩
      add_mem' := fun {f f'} h h' => ⟨h.1.add h'.1, by simp [h.2.1, h'.2.1], fun u hu v hv w hw y => by
        simp only [Pi.add_apply]
        linear_combination h.2.2.1 u hu v hv w hw y + h'.2.2.1 u hu v hv w hw y, fun l hl y => by
        have := lin l (-1) (fun z : V => f (z * y) - f z) (fun z : V => f' (z * y) - f' z)
        rw [h.2.2.2 l hl y, h'.2.2.2 l hl y, mul_zero, sub_zero] at this
        rw [← this]; congr 1; funext z; simp only [Pi.add_apply]; ring⟩
      smul_mem' := fun a f h => ⟨h.1.const_smul a, by simp [h.2.1], fun u hu v hv w hw y => by
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination a * h.2.2.1 u hu v hv w hw y, fun l hl y => by
        have := lin l (-a) (fun _ => 0) (fun z : V => f (z * y) - f z)
        rw [h.2.2.2 l hl y, lin0, mul_zero, sub_zero] at this
        rw [← this]; congr 1; funext z; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩ }
  obtain ⟨hfn, S1, hS1, hS1e⟩ := hF H0 F ρ hC T hT N hNn hNo (j + 1)
  have hP1 : ∀ f ∈ S, f ∈ Pol p N (j + 1) := fun f hf => polarization_condition j (hJ j f hf)
  have hfd : FiniteDimensional ℂ_[p] S := Submodule.finiteDimensional_of_le (S₂ := S1) fun f hf => by
    have := hP1 f hf
    rw [← hS1e] at this
    exact this
  have hinv : ∀ m : V → ℂ_[p], (∀ u v : V, (u : F) ∈ N → m (u * v) = m v) →
      xt p V 1 m ∈ Fn p (ac p ρ) ∧ T (xt p V 1 m) = 0 := fun m hm => by
    have h1 : ∀ v ∈ N, ∀ y, xt p V 1 m (v * y) = xt p V 1 m y := fun v hv y => by
      by_cases hy : y ∈ V
      · have := hm ⟨v, hNV hv⟩ ⟨y, hy⟩ hv
        simpa [xt, hy, V.mul_mem (hNV hv) hy] using this
      · have : v * y ∉ V := fun h => hy ((V.mul_mem_cancel_left (hNV hv)).1 h)
        simp [xt, hy, this]
    exact ⟨((hF H0 F ρ hC T hT N hNn hNo 1).1 _ (top_inv_pol p N hNo _ h1)).1,
      hI H0 F ρ hC T hT N hNn hNo _ h1⟩
  obtain ⟨hχ, hχ0⟩ := hinv 1 fun _ _ _ => rfl
  obtain ⟨hψF, hψ0⟩ := hinv ψc fun u v hu => by simp [hψc, hψ1 u hu]
  have hTS : ∀ f ∈ S, T f ∈ S := fun f hf =>
    isTwistedJetFunctional_senOperator p ρ hp2 hA hN T hT T' hT' V ψ hχ hχ0 hψF hψ0 j f hf (hfn f (hP1 f hf)).1
      (hfn f (hP1 f hf)).2.1.1 ((hfn f (hP1 f hf)).2.2 hf.2.1)
  obtain ⟨U0, hU0o, hU01, hU0⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_loc_triv p ρ hAct N hNo
  obtain ⟨H1, h1o, h10, h1U⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.exists_openSubgroup_inertia_subset p hM.1.2.1 U0 hU0o hU01
  obtain ⟨m, hm⟩ := hψ.2
  obtain ⟨H', hH'o, hH', hsp⟩ := hS hp2 F (ac p ρ) T hT S (H1 ⊓ AbsoluteGrothendieck.FreeProPHodgeTateWeights.cyclotomicLevelKer p (m + 1))
    (by rw [Subgroup.coe_inf]; exact h1o.inter (AbsoluteGrothendieck.FreeProPHodgeTateWeights.cyclotomicLevelKer_open p _)) hfd
    (fun f hf => (hfn f (hP1 f hf)).1) (fun σ hσ f hf => by
      have h0 := h10 hσ.1
      have hz := hU0 ⟨σ, h0⟩ (h1U ⟨σ, h0⟩ hσ.1)
      have hk := AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.mulAut_mem_iff_of_inv_mul_mem hNV (ρ ⟨σ, h0⟩) hz
      simp only [ac, dif_pos h0]
      let r : V →* V := ((ρ ⟨σ, h0⟩).toMonoidHom.comp V.subtype).codRestrict V fun v => (hk v).2 v.2
      have hr : ∀ v : V, σ⁻¹ • ψc (r v) = ψc v := fun v => by
        have e : r v = v * ⟨(v : F)⁻¹ * ρ ⟨σ, h0⟩ v, hNV (hz v)⟩ := Subtype.ext (by simp [r])
        rw [e, hψc]
        simp only [map_mul, hψ1 ⟨_, hNV (hz v)⟩ (hz v), mul_one]
        refine AbsoluteGrothendieck.FreeProPHodgeTateWeights.smul_root_eq_of_mem_cyclotomicLevelKer p m _ (Subgroup.inv_mem _ hσ.2) _ ?_
        rw [pow_succ, pow_mul, ← Units.val_pow_eq_pow_val, hm, Units.val_one, one_pow]
      have hcs : Continuous fun z : ℂ_[p] => σ⁻¹ • z :=
        (AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ⁻¹)
          fun z => sub_isom _ σ⁻¹ z).continuous
      refine ⟨hcs.comp (hf.1.comp (hAct.comp (continuous_const.prodMk continuous_id))),
        by simp only [map_one, hf.2.1, inertia_smul_zero], fun u hu v hv w hw y => ?_, fun l hl y => ?_⟩
      · simp only [map_mul, ← inertia_smul_sub₃]
        rw [hf.2.2.1 _ ((hk u).2 hu) _ ((hk v).2 hv) _ ((hk w).2 hw)]
      · have := twistedDifference_galois_smul p V ψc σ⁻¹ r hr l fun z : V => f (z * ρ ⟨σ, h0⟩ y) - f z
        rw [hf.2.2.2 _ (by simp [hl]), inertia_smul_zero] at this
        rw [← this]; congr 1; funext z
        simp [r, inertia_smul_sub₃])
    ((semisimpleFallingFactorialCriterion_holds ℂ_[p] _ T (j + 1)).2 S hTS fun f hf => hP j f (hJ j f hf))
  refine ⟨H', hH'o, (hH'.trans inf_le_left).trans h10, fun f hf => Submodule.span_mono ?_ (hsp f hf)⟩
  rintro f' ⟨h1, k, hk⟩
  refine ⟨h1, k, fun σ hσ y => ?_⟩
  have := hk σ hσ y
  rwa [ac, dif_pos σ.2] at this
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
