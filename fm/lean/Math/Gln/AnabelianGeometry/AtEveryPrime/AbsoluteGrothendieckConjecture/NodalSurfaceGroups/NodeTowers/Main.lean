import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.HomomorphismExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.SemidirectProduct
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.TwoForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodeTowers.CurveTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime ArithAtEveryPrime)
open AbsoluteGrothendieck.ClosedSurfaceTowers.N (FinitelyRamifiedPretowerAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_place_vertex_tower_mv_atEveryPrime {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} [IsTopologicalGroup (galoisSemidirect A.ρ1)] [CompactSpace (galoisSemidirect A.ρ1)]
    [T2Space (galoisSemidirect A.ρ1)] [TotallyDisconnectedSpace (galoisSemidirect A.ρ1)] {k : ℕ} (G : CuspidalGraphOfGroups (galoisSemidirectRight A.ρ1).ker k 0)
    {ε : ℕ → Qb p} {C : Cvs G} {u : Fin (G.r + 1) → ℤ_[p]ˣ} (v : Fin (G.r + 1))
    (hD : IsClosed (G.D v : Set (galoisSemidirectRight A.ρ1).ker)) (h1 : IsOpen (E1 G : Set (galoisSemidirect A.ρ1)))
    (h2 : (VertexStabiliser₂ G v).map (galoisSemidirectRight A.ρ1) = (E1 G).map (galoisSemidirectRight A.ρ1) ∧
      VertexStabiliser₂ G v ⊓ (galoisSemidirectRight A.ρ1).ker = (G.D v).map (galoisSemidirectRight A.ρ1).ker.subtype) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε u)
    (c : FlagAtVertex G v) : ∃ (T : FinitelyRamifiedPretowerAtEveryPrime A) (O : Place (Qb p) T.KK) (t : G.D v),
      (∀ d : G.D v, (semidirectKernelEquiv A.ρ1).symm d ∈ T.D) ∧ T.MapsTowerPlaceTo ((semidirectKernelEquiv A.ρ1).symm (t * yAt G v c * t⁻¹ : G.D v)) O O := by
  have : CompactSpace A.G1 := isCompact_iff_compactSpace.1 (A.G1.isClosed_of_isOpen A.G1_open).isCompact
  have : CompactSpace (galoisSemidirectRight A.ρ1).ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p _ (sr_cont A.ρ1)
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hD.isCompact
  have hin : ∀ e : VertexStabiliser₂ G v, galoisSemidirectRight A.ρ1 e = 1 → ∃ d : G.D v, inc G v d = e := fun e he => by
    have k1 : (e : galoisSemidirect A.ρ1) ∈ VertexStabiliser₂ G v ⊓ (galoisSemidirectRight A.ρ1).ker := ⟨e.2, he⟩
    rw [h2.2] at k1
    obtain ⟨d, hd, k2⟩ := k1
    exact ⟨⟨d, hd⟩, Subtype.ext k2⟩
  have hcl : IsClosed (VertexStabiliser₂ G v : Set (galoisSemidirect A.ρ1)) := ((E1 G).isClosed_of_isOpen h1).inter
    (SmoothCurveNoNode.VertexCurve.isClosed_normalizer_of_isClosed₂ _ (hD.isCompact.image continuous_subtype_val).isClosed)
  have hop : IsOpen ((A.G1.subtype.comp ((galoisSemidirectRight A.ρ1).comp (VertexStabiliser₂ G v).subtype)).range : Set (padicAbsGaloisGroup p)) := by
    have k1 : IsOpenMap (galoisSemidirectRight A.ρ1) :=
      (galoisSemidirectRight A.ρ1).isOpenMap_of_sigmaCompact (fun σ => ⟨semidirectMk A.ρ1 1 σ, rfl⟩) (sr_cont A.ρ1)
    have k2 : IsOpen (((VertexStabiliser₂ G v).map (galoisSemidirectRight A.ρ1) : Subgroup A.G1) : Set A.G1) := by
      rw [h2.1]
      exact k1 _ h1
    have k3 := A.G1_open.isOpenEmbedding_subtypeVal.isOpenMap _ k2
    convert k3 using 1
    ext σ
    exact ⟨fun ⟨e, he⟩ => ⟨_, ⟨e, e.2, rfl⟩, he⟩, fun ⟨_, ⟨e, he, rfl⟩, hσ⟩ => ⟨⟨e, he⟩, hσ⟩⟩
  obtain ⟨T, hT0, hT⟩ := exists_curveTower_cusp_fixes_place_atEveryPrime (ProPCurveIsomorphisms.place_stabilisers_holds p) (C v) (G.ev v) hε (hC v) hcl hop hin fun d => d.1.2
  obtain ⟨O, t, ht⟩ := hT c
  exact ⟨T, O, t, fun d => hT0 _ d (congrArg Subtype.val ((semidirectKernelEquiv A.ρ1).apply_symm_apply d)),
    ht _ (congrArg Subtype.val ((semidirectKernelEquiv A.ρ1).apply_symm_apply _))⟩

theorem tow_of_atEveryPrime (h : NodalTheoremClosedAtEveryPrime p) : ClosedSurfaceTowers.N.NodalStatementAtEveryPrime p := by
  intro X A hns
  have hp : 2 ≤ p := X.hyp.1.1
  obtain ⟨_, _, _, _, a, b, hs, hy⟩ := tw_hyp_atEveryPrime A
  obtain ⟨ε, hε⟩ := ((ProPCurveIsomorphisms.isomorphism_hypotheses_hold_atEveryPrime p).grp (Qb p) (RatFunc (Qb p)) (AlgebraicClosure (RatFunc (Qb p))) ∅).1
  have hN : HasNode (galoisSemidirectRight A.ρ1) := by
    by_contra hn
    exact hns ((SmoothCurveNoNode.ProcyclicGroupTheory.noStableClassFormsEquivalent_holds p A.G1 A.G1 (galoisSemidirect A.ρ1) X.F (galoisSemidirectRight A.ρ1) (semidirectKernelEquiv A.ρ1) A.ρ1 0 (ClosedSurfaceTowers.nil X.F)
      hy.2.1 hs).1 fun c h1 _ h2 => hn ⟨c, h1, h2⟩)
  obtain ⟨k, G, hk, hG, -, -, hnat, h1, -, h2, C, u, hC⟩ :=
    h hp A.G1 (galoisSemidirect A.ρ1) (galoisSemidirectRight A.ρ1) X.g a b ε hy hN hε
  have : CompactSpace (galoisSemidirectRight A.ρ1).ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p _ hy.2.1
  obtain ⟨b0⟩ : Nonempty (GraphFlag k 0) := ⟨Sum.inl (⟨0, hk⟩, true)⟩
  obtain ⟨hD, hM, hz⟩ := hG.1.1 (G.vx b0)
  obtain ⟨T, O, t, hT, hO⟩ := exists_place_vertex_tower_mv_atEveryPrime G (G.vx b0) hD h1 (h2 _) hε hC ⟨b0, rfl⟩
  obtain ⟨d0, hd0, hc⟩ := hz ((G.ev _).symm ⟨b0, rfl⟩)
  rw [Equiv.apply_symm_apply] at hc
  obtain ⟨U, d, m, hU, m0, m1, hl⟩ := exists_open_hom_surfaceGroup_values_at_cusp_conjugates_atEveryPrime hp hy.2.2.2.1 ⟨_, a, b, hy.2.2.2.2.1⟩ hD hM
    (c := (G.ev _).symm ⟨b0, rfl⟩) (s := t * (⟨d0, hd0⟩ : G.D (G.vx b0))⁻¹)
    (y := t * yAt G (G.vx b0) ⟨b0, rfl⟩ * t⁻¹) (by
      refine Eq.trans ?_ (CrossedProductTowers.CP.cyc_conj_eq ((t : (galoisSemidirectRight A.ρ1).ker) * d0⁻¹) hc).symm
      congr 1
      show (t : (galoisSemidirectRight A.ρ1).ker) * G.y b0 * (t : (galoisSemidirectRight A.ρ1).ker)⁻¹ = _
      group)
  refine ⟨T, U.comap (semidirectKernelEquiv A.ρ1).toMonoidHom, ?_⟩
  have hU' : IsOpen ((U.comap (semidirectKernelEquiv A.ρ1).toMonoidHom : Subgroup X.F) : Set X.F) := hU.preimage (continuous_semidirectKernelEquiv A.ρ1)
  have key := tw_two_atEveryPrime T (fun c : GraphFlag k 0 => (semidirectKernelEquiv A.ρ1).symm (G.y c)) (m := m) hU' hO (hT d) (fun σ => by
    obtain ⟨I, f, -, hb⟩ := hnat (semidirectMk A.ρ1 1 σ)
    obtain ⟨d1, -, hw⟩ := hb b0
    have k1 := padicPower_map (semidirectKernelEquiv A.ρ1).symm.toMonoidHom (continuous_semidirectKernelEquiv_symm A.ρ1) hw
    have k2 : (semidirectKernelEquiv A.ρ1).symm (MulAut.conjNormal (semidirectMk A.ρ1 1 σ) (G.y b0)) =
        A.ρ1 σ ((semidirectKernelEquiv A.ρ1).symm (G.y b0)) := by
      have := semidirect_conjNormal_kerEmbedding A.ρ1 (semidirectMk A.ρ1 1 σ) ((semidirectKernelEquiv A.ρ1).symm (G.y b0))
      rw [MulEquiv.apply_symm_apply] at this
      rw [this, MulEquiv.symm_apply_apply]
      show 1 * A.ρ1 σ _ * 1⁻¹ = _
      rw [one_mul, inv_one, mul_one]
    refine ⟨I.τ b0, A.ρ1 σ ((semidirectKernelEquiv A.ρ1).symm t) * (semidirectKernelEquiv A.ρ1).symm (f (G.vx b0) * d1), ?_⟩
    have k3 : ((t * yAt G (G.vx b0) ⟨b0, rfl⟩ * t⁻¹ : G.D (G.vx b0)) : (galoisSemidirectRight A.ρ1).ker) =
      t * G.y b0 * (t : (galoisSemidirectRight A.ρ1).ker)⁻¹ := rfl
    rw [MulEquiv.coe_toMonoidHom, map_mul, map_mul, map_inv, k2] at k1
    convert k1 using 1
    · rfl
    · rw [k3, map_mul _ _ (_⁻¹), map_mul _ _ (G.y b0), map_inv, map_mul _ _ (_⁻¹), map_inv, map_mul (A.ρ1 σ)]
      group)
    (by simpa [Subgroup.mem_comap] using m0) (by simpa [Subgroup.mem_comap] using m1) (fun r0 r1 => by
      obtain ⟨L, c1, c2, c3⟩ := hl r0 r1
      exact ⟨_, tw_hom (semidirectKernelEquiv A.ρ1).toMonoidHom (continuous_semidirectKernelEquiv A.ρ1) c1, by simpa using c2, by simpa using c3⟩)
  exact ⟨key.1, hU', key.2⟩

end

end AbsoluteGrothendieck.NodalSurfaceGroup.NodeTowers
