import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.CrossedMapFiniteness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.NormalSubgroupCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Du
  AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Matrix MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cycleJetsHodgeTate_holds : CycleJetsHodgeTate p := by
  intro B c hn hA hHT V hV hVo hN R h b act ab D U hb hP hab hD j
  have hPF : ProP p c.F := c.hyp.1.2.2.1
  have hAct : isJointlyContinuousAction p B.H0 c.F c.ρ := c.hyp.1.2.2.2.2.1
  have : CompactSpace V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hVo).isCompact
  have hPV : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hPF hVo
  obtain ⟨g, m, α, β, y, hM, hC, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p c.F c.g c.n c.α c.β c.x hPF c.hyp.2.1 V hVo
    ⟨0, by omega⟩
  let s : Gen g (m + 1) → V := Sum.elim α (Sum.elim β y)
  have hs : Pres p s := pres_of_markSys α β y hM
  obtain ⟨t, ey, H2, hey, hey1, hH2, ht, hsN, hT⟩ := exists_cusps_galois_cyclotomic c.hyp hn hA V hV hVo hN hM hC
  have hψ : ∀ v : V, (v : c.F) ∈ Up.L0.Rad c.x → groupLikeCharacter hP v = 1 := fun v hv => Units.ext (by
    rw [groupLikeCharacter_val, hab _ hv, (BinomialCharacter.binomialCharacterProperties_holds p h).2.1, Units.val_one])
  have hω : ∀ v : V, (v : c.F) ∈ Up.L0.Rad c.x → (groupLikeCharacter hP)⁻¹ v = 1 := fun v hv => by
    rw [MonoidHom.inv_apply, hψ v hv, inv_one]
  have hNσ : ∀ σ : B.H0, ∀ r ∈ Up.L0.Rad c.x, c.ρ σ r ∈ Up.L0.Rad c.x := fun σ r hr => by
    rw [← c.pr_ker, c.pr_eq, (c.pr_ker r).2 hr, map_one]
  have hkill : ∀ φ, IsCoc (groupLikeCharacter hP)⁻¹ φ → (∀ e, φ (s (gx e)) = 0) →
      ∀ v : V, (v : c.F) ∈ Up.L0.Rad c.x → φ v = 0 := by
    intro φ hφ h0 v hv
    have h1 : φ 1 = 0 := by simpa using hφ.2 1 1
    let K : Subgroup V :=
      { carrier := {v | φ v = 0}
        one_mem' := h1
        mul_mem' := fun {a b} ha hb => by
          show φ (a * b) = 0
          rw [hφ.2, ha, hb, mul_zero, add_zero]
        inv_mem' := fun {a} ha => by
          have := hφ.2 a⁻¹ a
          rw [inv_mul_cancel, h1, ha, mul_zero, add_zero] at this
          exact this.symm }
    refine mem_of_mem_rad_of_conj_cusps_mem c.x V hVo hN y hC K (isClosed_eq hφ.1 continuous_const) (fun e w => ?_) v hv
    have h2 := hφ.2 w w⁻¹
    have h3 : φ (y e) = 0 := h0 e
    show φ (w * y e * w⁻¹) = 0
    rw [hφ.2, hφ.2, h3, map_mul, hω _ (hsN e), mul_zero, add_zero, mul_one, ← h2, mul_inv_cancel, h1]
  obtain ⟨H1, hH1, -, hS⟩ := crossedMap_coeff_mem_WS c hHT V hV hVo hN (groupLikeCharacter hP)⁻¹ (fun v => constantCoeff_groupLike _) hω j
  have hH : H1 ⊓ H2 ⊓ act.G ≤ act.G := inf_le_right
  have hS' := fun f hf J hJ => WS_antitone_subgroup _ (H' := H1 ⊓ H2 ⊓ act.G) (inf_le_left.trans inf_le_left) (hS f hf J hJ)
  obtain ⟨f0, c0, hf0, hf1, hf2⟩ := exists_crossedMap_extension V (Up.L0.Rad c.x) hVo hN (groupLikeCharacter hP)⁻¹ (continuous_inv_character_val hP)
    (fun v => ((groupLikeCharacter hP)⁻¹ v : padicIntMvPowerSeries p h) - 1)
    ⟨(continuous_inv_character_val hP).sub continuous_const, fun v w => by simp only [map_mul, Units.val_mul]; ring⟩
    (fun v hv => ⟨hω v hv, by simp only [hω v hv, Units.val_one, sub_self]⟩) (fun _ : Unit => 1)
    (fun _ _ _ => rfl) fun _ => 0
  have hc0 : c0 = 0 := by simpa [hf0.2.2 1 (one_mem _)] using hf2 ()
  have hE := lowOrderFunctionals_le_span_weight hP hH f0 (fun v => by rw [hf1, hc0, zero_mul, add_zero]) (hS' f0 hf0)
  have : Finite (c.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  let _ : Fintype (c.F ⧸ V) := Fintype.ofFinite _
  obtain ⟨k, hk⟩ := crossedMaps_finitely_generated (N := Up.L0.Rad c.x) hb hP hD
  have hex : ∀ (σ : padicInertiaSubgroup p) (f : {f // isCrossedMap V (Up.L0.Rad c.x) (groupLikeCharacter hP)⁻¹ f}),
      ∃ f' : {f // isCrossedMap V (Up.L0.Rad c.x) (groupLikeCharacter hP)⁻¹ f}, ∀ hσ : σ ∈ act.G,
        f'.1 = fun y => inertiaCyclotomicCharVal p σ • openActionSubst p act σ (f.1 (c.ρ (⟨σ, hP.1 hσ⟩ : B.H0)⁻¹ y)) := by
    intro σ f
    by_cases hσ : σ ∈ act.G
    · exact ⟨⟨_, isCrossedMap_galois_twist hAct hP hNσ ⟨σ, hP.1 hσ⟩ hσ (inertiaCyclotomicCharVal p σ) f.2⟩, fun _ => rfl⟩
    · exact ⟨f, fun hh => absurd hh hσ⟩
  choose bY hbY using hex
  have hev := crossedMap_coeff_eval_mem_WS hE hS' k hk bY fun σ hσ f y => by
    rw [hbY σ f (hH hσ), actionExtendById_of_mem _ (hP.1 (hH hσ))]
    simp
  let Γ : {f // isCrossedMap V (Up.L0.Rad c.x) (groupLikeCharacter hP)⁻¹ f} →
      {m : Fin R → padicIntMvPowerSeries p h // dZ p (fun r => ab (b r)) m = 0} :=
    fun f => ⟨_, G_cyc hPV hb hP hD hs hψ hsN t f.2⟩
  have hon : ∀ z, ∃ f, Γ f = z := fun z => by
    obtain ⟨f, hf, hz⟩ := crossedMapCycle_surjective hVo hN hPV hb hP hD hs hM.1 hψ hsN t ht hkill z.1 z.2
    exact ⟨⟨f, hf⟩, Subtype.ext hz⟩
  have hnat : ∀ σ ∈ H1 ⊓ H2 ⊓ act.G, ∀ f, (Γ (bY σ f)).1 = auxiliaryActionDatum p act U σ (Γ f).1 := fun σ hσ f => by
    show crossedMapCycle _ D s t (bY σ f).1 = _
    rw [hbY σ f (hH hσ)]
    exact crossedMapCycle_equivariant hAct hPV hP hD hs hM.1 hψ hsN hNσ t ey hey hey1 ⟨σ, hP.1 (hH hσ)⟩ (hH hσ)
      (hT _ hσ.1.2) f.2
  have hac : ∀ σ ∈ H1 ⊓ H2 ⊓ act.G, ∀ z, (acZ p act U (fun r => ab (b r)) σ z).1 = auxiliaryActionDatum p act U σ z.1 := by
    intro σ hσ z
    obtain ⟨f, rfl⟩ := hon z
    rw [acZ, dif_pos (hnat σ hσ f ▸ (Γ (bY σ f)).2)]
  have key := le_span_weight_functions_of_descent bY (acZ p act U fun r => ab (b r)) (H1 ⊓ H2 ⊓ act.G) Γ
    (fun σ hσ f => Subtype.ext ((hnat σ hσ f).trans (hac σ hσ _).symm)) (coeffFunctionSpan j Subtype.val) (finiteDimensional_coeffFunctions _ _)
    (fun σ hσ => smul_comp_mem_coeffFunctions _ _ _ fun r I hI => by
      simp only [hac σ hσ]
      exact coeff_omv_mem_coeffFunctions _ act U σ r I hI)
    (fun φ _ h0 => funext fun z => by
      obtain ⟨f, rfl⟩ := hon z
      exact h0 f)
    (comp_mem_of_mem_coeffFunctions _ Γ _ fun r I hI => coeff_crossed_map_cycle_mem (groupLikeCharacter hP) t Subtype.val _ hev r I hI)
  refine ⟨H1 ⊓ H2 ⊓ act.G, (hH1.inter hH2).inter act.G_open, hH, fun r I hI => ?_⟩
  refine Submodule.span_mono ?_ (key (Submodule.subset_span ⟨r, I, hI, rfl⟩))
  rintro φ ⟨-, k, hk⟩
  exact ⟨k, trivial, hk⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
