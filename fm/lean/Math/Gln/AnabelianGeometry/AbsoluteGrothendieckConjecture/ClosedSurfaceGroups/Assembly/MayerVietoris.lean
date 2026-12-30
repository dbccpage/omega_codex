import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.MayerVietoris.VertexGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroMain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.Reachability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence
namespace AbsoluteGrothendieck.ClosedSurfaceGroups.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.SenWeightsSurfaceGroups AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂ Topology Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mayer_vietoris_closed_group : MayerVietorisClosed p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ g A B hMH hS _ k r z D o t a a' gv nv α' β' y hG hkk hz hv V H kk φ hVo hHo
    hHH0 hφne hEig
  by_contra hk
  have hk0 : kk ≠ 0 := fun h => hk (Or.inl h)
  have hk1 : kk ≠ 1 := fun h => hk (Or.inr h)
  obtain ⟨hp, hH0, hP, -, hA, -⟩ := hMH
  have hGD := hG.1
  have hGB := hG.2.2.1
  apply hφne
  have hv' : ∀ v, ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F)
      (ρ1 : H1 →* MulAut (D v)), TwistOn p ρ (D v) H1 h f ρ1 ∧
        MarkedGaloisHypotheses p H1 (D v) ρ1 (α' v) (β' v) (y v) ∧ OnlyWeightsZeroOne p ρ1 := by
    intro v
    obtain ⟨H1, h, f, ρ1, hT, hMv, hW⟩ := hv v
    refine ⟨H1, h, f, ρ1, hT, hMv, ?_⟩
    rcases hW with h0 | hW
    · have : CompactSpace (D v) := isCompact_iff_compactSpace.1 (hGD v).1.isCompact
      exact AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.TopG.genusZeroWeightsZeroOne_holds p H1 (D v) ρ1 (gv v) (nv v) (α' v) (β' v) (y v) hMv h0
    · exact hW
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : F → ℂ_[p], ∀ x (h : x ∈ V), Φ x = φ ⟨x, h⟩ :=
    ⟨fun x => if h : x ∈ V then φ ⟨x, h⟩ else 0, fun x h => dif_pos h⟩
  have hΦadd : ∀ x ∈ V, ∀ y ∈ V, Φ (x * y) = Φ x + Φ y := fun x hx y hy => by
    rw [hΦ _ (V.mul_mem hx hy), hΦ x hx, hΦ y hy, ← hEig.1.2]
    rfl
  have hΦ0 : ∀ v g, ∀ d ∈ V, g⁻¹ * d * g ∈ D v → Φ d = 0 := by
    intro v g d hd hdD
    obtain ⟨H1, h, f, ρ1, hT, hMv, hW⟩ := hv' v
    obtain ⟨fe, hfe, hfe1⟩ := mv_loc_of p ρ hp hA (D v) (hGD v).1 (α' v) (β' v) (y v) H1 h f ρ1
      hMv.1.2.1 hT hMv.1.2.2.1 hMv.2.1 hMv.1.2.2.2.2.1 hMv.2.2
    obtain ⟨H2, hH2o, -, hH2p⟩ := mv_sub p hH0 (hfe.1 g V hVo)
    rw [hΦ d hd]
    refine mv_vert p ρ (D v) H1 h f ρ1 hT hW V hVo H kk hk0 hk1 φ hEig g (H ⊓ H2 ⊓ H1)
      ((hHo.inter hH2o).inter hMv.1.2.1) inf_le_right (inf_le_left.trans inf_le_left)
      (fun σ hσ => ?_) ⟨d, hd⟩ hdD
    have h3 := hH2p ⟨σ, h σ.2⟩ hσ.1.2
    rwa [hfe1] at h3
  let K : Subgroup F :=
    { carrier := {τ | τ ∈ V ∧ Φ τ = 0}
      one_mem' := ⟨V.one_mem, mv_add_one V Φ hΦadd⟩
      mul_mem' := fun ha hb => ⟨V.mul_mem ha.1 hb.1, by
        rw [hΦadd _ ha.1 _ hb.1, ha.2, hb.2, add_zero]⟩
      inv_mem' := fun ha => ⟨V.inv_mem ha.1, by
        rw [mv_add_inv V Φ hΦadd ha.1, ha.2, neg_zero]⟩ }
  have hKc : IsClosed (K : Set F) := by
    have hVc : IsClosed (V : Set F) := V.isClosed_of_isOpen hVo
    have e : (K : Set F) = Subtype.val '' (φ ⁻¹' {0}) := by
      ext τ
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨τ, h1⟩, (hΦ τ h1).symm.trans h2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u.2, (hΦ _ u.2).trans hu⟩
    rw [e]
    exact hVc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage hEig.1.1)
  let s : Fin k := ⟨0, hkk⟩
  have hVK : V ≤ K := by
    refine AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.tree_vertices_reachable p F 0 k r _ z D o t a a' gv nv α' β' y hP hG V K (o s, 1) hVo hKc (fun τ hτ hE => ?_)
    obtain ⟨H2, hH2o, -, hH2p⟩ := mv_core p ρ hH0 hp hA z D o t a a' gv nv α' β' y
      (fun v => (hGD v).1) hGB
      (fun s u hu => (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).2.2.2.1 F g A B hP hS (z s) u (hz s) hu)
      (fun v => by
        obtain ⟨H1, h, f, ρ1, hT, hMv, -⟩ := hv v
        exact ⟨H1, h, f, ρ1, hMv.1.2.1, hT, hMv.1.2.2.1, hMv.2.1, hMv.1.2.2.2.2.1, hMv.2.2⟩)
      V hVo Φ hΦadd hΦ0 (o s, 1) τ hτ hE
    refine ⟨hτ, ?_⟩
    rw [hΦ τ hτ]
    refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two hp) (H ⊓ H2) (hHo.inter hH2o) (-kk) (neg_ne_zero.2 hk0) _
      (fun σ hσ => ?_)
    obtain ⟨m1, m2⟩ := hH2p ⟨σ, hHH0 hσ.1⟩ hσ.2
    have e := hEig.2 ⟨σ, hHH0 hσ.1⟩ hσ.1 ⟨τ, hτ⟩ m1
    have e0 : φ ⟨ρ ⟨σ, hHH0 hσ.1⟩ τ, m1⟩ = φ ⟨τ, hτ⟩ := by rw [← hΦ _ m1, m2, hΦ τ hτ]
    have e1 : φ ⟨τ, hτ⟩ = cyclotomicCharPow p σ kk * σ • φ ⟨τ, hτ⟩ := e0.symm.trans e
    calc σ • φ ⟨τ, hτ⟩ = (cyclotomicCharPow p σ (-kk) * cyclotomicCharPow p σ kk) * σ • φ ⟨τ, hτ⟩ := by
          rw [chiPow_add, neg_add_cancel, chiPow_zero, one_mul]
      _ = cyclotomicCharPow p σ (-kk) * φ ⟨τ, hτ⟩ := by rw [mul_assoc, ← e1]
  funext u
  exact (hΦ _ u.2).symm.trans (hVK u.2).2
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.Top
