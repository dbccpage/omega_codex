import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.NodalFibre
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.NodalFibreConstruction


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

theorem fibreOfStableClass_of_vertexCurveExists_atEveryPrime : ExtensionDictionaryAtEveryPrime → NoStableClassDictionaryAtEveryPrime → VertexCurveExistsAtEveryPrime → SU → FibreOfStableClassAtEveryPrime := by
  intro hDI hDN hVX hSU p _ Y Z φ hE hφ hW hH hN X t ht
  obtain ⟨c1, c2, hP, hS, hw, hh⟩ := hDI p Y Z φ hE hφ
  have hπ : Continuous Z.pr.rangeRestrict := Z.con.2.2.subtype_mk _
  have hC : NodalSurfaceGroup.IsCyclotomicSurfaceExtension p Z.pr.rangeRestrict (tp (φ ∘ Y.a)) (tp (φ ∘ Y.b)) :=
    ⟨hE.2, hπ, Z.pr.rangeRestrict_surjective, hP, hS, fun e => (hh e).1 (hH e), hw.1 hW⟩
  have : CompactSpace Z.pr.rangeRestrict.ker := Function.Surjective.compactSpace c1 φ.surjective
  have hn : NodalSurfaceGroup.HasNode Z.pr.rangeRestrict := by
    by_contra h
    exact hN ((hDN p Y Z φ hE hφ).2 fun c hc _ h' => h ⟨c, hc, h'⟩)
  obtain ⟨k, G, -, hG, -, hNo, -, -, -, -, C, u, hCr⟩ := NodalSurfaceGroup.nodalTheoremClosed_holds_atEveryPrime p Y.odd _ _ _ _ _ _ X.ζ hC hn X.ep
  choose w w1 w2 w3 w4 using (NodalSurfaceGroup.nodal_malnormality p _ _ _ _ hP hS).2.2.1
  have hD : ∀ v (c : MarkedGraphOfGroups.FlagAtVertex G v) a, w (G.y c.1) a ∈ G.D v := fun v c a => by
    have h1 : Cyc (G.y c.1) ≤ G.D v :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 (MarkedGraphOfGroups.yAt G v c).2) (hG.1.1 v).1
    exact h1 (w3 _ ▸ ⟨a, rfl⟩)
  let y : ∀ v, MarkedGraphOfGroups.FlagAtVertex G v → Multiplicative ℤ_[p] →* G.D v := fun v c => (w (G.y c.1)).codRestrict _ (hD v c)
  have hy : ∀ v c, Continuous (y v c) ∧ Function.Injective (y v c) := fun v c =>
    ⟨(w1 _).subtype_mk _, fun a b h => w4 _ (NodalSurfaceGroup.flag_generator_maximal_procyclic hG.1 hG.2.1 c.1).1 (congrArg Subtype.val h)⟩
  have hy1 : ∀ v, (fun c => y v c (.ofAdd 1)) = MarkedGraphOfGroups.yAt G v := fun v => funext fun c => Subtype.ext (w2 _)
  obtain ⟨S, h, -⟩ := exists_fibre_of_vertex_curves_atEveryPrime Z X t ht G.r k (fun v => G.D v) (fun v => MarkedGraphOfGroups.VertexStabiliser₂ G v) (MarkedGraphOfGroups.FlagAtVertex G)
    (fun v => φ.symm.toMonoidHom.comp (G.D v).subtype) (fun v => (MarkedGraphOfGroups.VertexStabiliser₂ G v).subtype) (MarkedGraphOfGroups.inc G) (fun v => MarkedGraphOfGroups.prj _ (MarkedGraphOfGroups.VertexStabiliser₂ G v)) G.gv u
    (fun b => ⟨G.vx (.inl b), .inl b, rfl⟩) y (fun i => φ.symm (G.t i))
    (fun v => ⟨c2.comp continuous_subtype_val, φ.symm.injective.comp Subtype.val_injective⟩)
    (fun v => ⟨continuous_subtype_val, fun d => by
      have := hφ (φ.symm d.1)
      rw [MulEquiv.apply_symm_apply] at this
      exact this, fun _ => rfl⟩)
    ⟨fun b b' h => Sum.inl_injective (congrArg (fun c : Σ v, MarkedGraphOfGroups.FlagAtVertex G v => c.2.1) h), by
      rintro ⟨v, b | j, rfl⟩
      · exact ⟨b, rfl⟩
      · exact j.elim0⟩ hy
    (fun v => by
      have := NodalSurfaceGroup.compactSpace_vertexGroup hC hG v
      have := NodalSurfaceGroup.compactSpace_vertexStabiliser_atEveryPrime (NodalSurfaceGroup.nodal_stabiliser_theorem_atEveryPrime p) Y.odd hC hG hNo v
      exact hVX p X (G.D v) (MarkedGraphOfGroups.VertexStabiliser₂ G v) (MarkedGraphOfGroups.FlagAtVertex G v) (C v) _ _ (y v) (u v) (G.gv v) (fun c => (hy v c).1)
        (NodalSurfaceGroup.curveHypotheses_vertexStabiliser_atEveryPrime (NodalSurfaceGroup.nodal_stabiliser_theorem_atEveryPrime p) Y.odd hC hG hNo v).2.2.2.1 (by rw [hy1]; exact hCr v) Y.odd t ht)
    (fun i a => by
      have h1 : MarkedGraphOfGroups.IsPadicPower₄ p _ a.toAdd _ := MarkedGraphOfGroups.padicPower_conj (G.t i) ⟨w (G.y (.inl (i, false))), w1 _, w2 _, rfl⟩
      have h2 : MarkedGraphOfGroups.IsPadicPower₄ p _ a.toAdd _ := MarkedGraphOfGroups.padicPower_inv_inv ⟨w (G.y (.inl (i, true))), w1 _, w2 _, rfl⟩
      rw [eq_inv_of_mul_eq_one_left (hG.1.2.1 i)] at h1
      have h3 := congrArg φ.symm (mul_eq_one_iff_eq_inv.2 (MarkedGraphOfGroups.padicPower_unique h1 h2))
      rw [map_mul, map_mul, map_mul, map_inv, map_one] at h3
      exact h3)
    (fun ψ h1 h2 h3 v v' q q' => by
      have := hG.2.2.1 (fun v f => ψ v (φ.symm f)) (fun v => (h1 v).comp_continuous c2)
        (fun v f d hd => by rw [map_mul]; exact h2 v _ ⟨d, hd⟩) (fun i f => by rw [map_mul]; exact h3 i _) v v' (φ q) (φ q')
      simpa only [MulEquiv.symm_apply_apply] using this)
    hG.2.2.2.1
    (fun v => by
      rw [← Nat.card_congr (G.ev v), Nat.card_eq_fintype_card, Fintype.card_fin]
      exact (hG.1.1 v).2.1.2.1)
    (fun σ h1 h2 => by
      obtain ⟨ψ, a1, a2, a3⟩ := hSU p _ k G hP hG.1 hG.2.2.2.2.1 (fun i f => σ i (φ.symm f)) (fun i => (h1 i).comp_continuous c2)
        (fun i f => by
          rw [map_mul, show G.c i = w (G.y (.inl (i, true))) (.ofAdd 1) from (w2 _).symm]
          exact h2 i _ _)
      refine ⟨fun v q => ψ v (φ q), fun v => (a1 v).comp_continuous c1, fun v q d => ?_, fun i q => ?_⟩
      · show ψ v (φ (q * φ.symm d.1)) = _
        rw [map_mul, MulEquiv.apply_symm_apply]
        exact a2 v _ _ d.2
      · have := a3 i (φ q)
        rw [MulEquiv.symm_apply_apply] at this
        show ψ _ (φ (q * φ.symm (G.t i))) - _ = _
        rw [map_mul, MulEquiv.apply_symm_apply]
        exact this)
  exact ⟨S, h⟩

end ProPGrothendieck.SurfaceActionWeightCriterion
