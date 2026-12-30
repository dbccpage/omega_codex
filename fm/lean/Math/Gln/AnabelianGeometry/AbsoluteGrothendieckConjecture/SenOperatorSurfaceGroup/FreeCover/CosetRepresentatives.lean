import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.ColumnGroupStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface Polynomial Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem exists_finite_rightCoset_representatives {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
    [CompactSpace Ph] (W : Subgroup Ph) (hW : IsOpen (W : Set Ph)) :
    ∃ (m : ℕ) (ts : Fin m → Ph), ∀ u : Ph, ∃ t, u * (ts t)⁻¹ ∈ W := by
  have hfin : Finite (Ph ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  obtain ⟨m, ⟨eq⟩⟩ := Finite.exists_equiv_fin (Ph ⧸ W)
  refine ⟨m, fun t => (Quotient.out (eq.symm t))⁻¹, fun u => ⟨eq (QuotientGroup.mk u⁻¹), ?_⟩⟩
  have h1 : (QuotientGroup.mk (Quotient.out (eq.symm (eq (QuotientGroup.mk u⁻¹)))) : Ph ⧸ W) =
      QuotientGroup.mk u⁻¹ := by
    rw [Equiv.symm_apply_apply]
    exact QuotientGroup.out_eq' _
  rw [QuotientGroup.eq] at h1
  have h2 := W.inv_mem h1
  simpa [_root_.mul_inv_rev] using h2

theorem columnGroupStatement_of_annihilator_of_lift (hA : ColAnn_Cut p) (hL : ColLift_Cut p) : ColGrp2_Cut p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e V d gt H a U n Th hU ψ hψ hψn
  have hpr : Continuous pr := hU.1.2.2.1
  have hker : ∀ v : Ph, pr v = 1 ↔ v ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen := hU.1.2.2.2.2.2.1
  have hAct : Continuous fun q : H0 × Ph => ρt q.1 q.2 := hU.1.2.2.2.2.2.2.1
  have hVo' : IsOpen (V : Set F) := hU.2.1
  have hVo : IsOpen ((V.comap pr : Subgroup Ph) : Set Ph) := hVo'.preimage hpr
  have hIsChar : IsPPowerOrderChar p (V.comap pr) (ψ.comp (comapProjection pr V)) :=
    ⟨hψ.comp_continuous (continuous_comapProjection hpr V), n, fun v => hψn _⟩
  obtain ⟨m, ts, hts⟩ := exists_finite_rightCoset_representatives (V.comap pr) hVo
  have hx1 : pr (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen) = 1 :=
    (hker _).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl))
  have hxmem : ∀ t, ts t * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x gen * (ts t)⁻¹ ∈ V.comap pr := fun t => by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, hx1, mul_one, mul_inv_cancel]
    exact V.one_mem
  set xs : Fin m → V.comap pr := fun t => ⟨_, hxmem t⟩ with hxsdef
  obtain ⟨Hl, hHlo, hlift⟩ := hL H0 F ρ hG Ph g gen pr ρt e V d gt H a U n Th hU ψ hψ hψn
    m ts xs (fun t => rfl)
  obtain ⟨-, -, hF, hHo, hHH0, hK, hMod, hA3a, hA3U, -⟩ := hU
  obtain ⟨ha1, hac⟩ := mod_cong p hMod n
  set Hz := torsionPointFixingSubgroup p H a n ha1 hMod.2.1
  have hHzH : Hz ≤ H := torsionPointFixingSubgroup_le p H a n ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hHo n ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a n σ := torsionPointFixingSubgroup_fixes p H a n ha1 hMod.2.1
  have hH2o : IsOpen ((Hl ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hHlo.inter hHzo
  have hcoord := fun l : Fin d => ((free_basis_exists_homs p Ph (V.comap pr) d gt hVo hF).2.1
    (fun i => if i = l then (1 : ℤ_[p]) else 0)).exists
  choose f hf hfg using hcoord
  have hex := ((free_basis_exists_homs p) Ph (V.comap pr) d gt hVo hF).2.2 _ hIsChar
  set ψc : PPowerTorsionChars p (V.comap pr) n := ⟨ψ.comp (comapProjection pr V), hIsChar.1, fun v => hψn _⟩
  refine ⟨m, xs, Hl ⊓ Hz, hH2o, fun φ hφ => hA _ Ph g gen pr hpr hker V hVo' ψ hψ m ts hts xs
    (fun t => rfl) φ hφ, fun σ hσ φ hφ φ' hφ' hrow t => ?_⟩
  have hσH : σ ∈ H := hHzH hσ.2
  set σ' : H0 := ⟨σ, hHH0 hσH⟩
  have hcσ : Continuous fun u : Ph => ρt σ' u := hAct.comp (continuous_const.prodMk continuous_id)
  have hψinv := char_action_eq_of_matrixCongrOneModPow p ρt hF n ψc σ' (hK σ' hσH) hcσ f hf hfg (a σ)
    (fun l i => hA3a σ' hσH (f l) (hf l) i) (hHzF σ hσ.2).2
  set φσ : V.comap pr → ℂ_[p] := fun v => φ ⟨ρt σ' (v : Ph), (hK σ' hσH (v : Ph)).2 v.2⟩
  have hφσ : φσ ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)) := by
    refine ⟨hφ.1.comp ((hcσ.comp continuous_subtype_val).subtype_mk _), fun v w => ?_⟩
    have hm : (⟨ρt σ' ((v * w : V.comap pr) : Ph), (hK σ' hσH _).2 (v * w).2⟩ : V.comap pr) =
        ⟨ρt σ' (v : Ph), (hK σ' hσH (v : Ph)).2 v.2⟩ * ⟨ρt σ' (w : Ph), (hK σ' hσH (w : Ph)).2 w.2⟩ :=
      Subtype.ext (by simp)
    show φ _ = φ _ + _ * φ _
    rw [hm, hφ.2]
    congr 2
    exact hψinv v _
  have heq : φ' = φσ := (hex fun j => φ' (gt j)).unique ⟨hφ', fun _ => rfl⟩ ⟨hφσ, fun j => by
    rw [hrow j]
    exact hA3U σ' hσH _ hIsChar φ hφ j⟩
  rw [heq]
  exact hlift σ' hσ.1 φ hφ t _

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
