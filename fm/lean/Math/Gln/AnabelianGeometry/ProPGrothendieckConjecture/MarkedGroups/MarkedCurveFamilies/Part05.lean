import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.BaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.PointLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts (Qb)
theorem outerCentraliserCriterion_of (hyy : ProPGrothendieck.SurfaceGroupOuterActions.K.Y.MotionAndWeightsConsequence) (ky : ProPGrothendieck.MarkedSurfaceGroups.ExistsCurveFibreOfWeights) (ls : ProPGrothendieck.MarkedSurfaceGroups.ClosedGroupLawOverCoverings) (gy : ProPGrothendieck.MarkedSurfaceGroups.GeometricOfCurveFibre) (tn : ProPGrothendieck.MarkedSurfaceGroups.CentraliserOfOpenImageMotion) (ry : ProPGrothendieck.MarkedSurfaceGroups.SmoothFibreLevelRigidity) (gt : ProPGrothendieck.MarkedSurfaceGroups.TowerOfFamily) (x4 : ProPGrothendieck.MarkedSurfaceGroups.X4) (hby : ProPGrothendieck.MarkedSurfaceGroups.MarkedGroupOverPadics) (rl : ProPGrothendieck.MarkedSurfaceGroups.SmallConstantMapsActOnLevels) (dl : ProPGrothendieck.MarkedSurfaceGroups.DL) : ProPGrothendieck.MarkedSurfaceGroups.OuterCentraliserCriterion := by
  intro p _ M E E' _ _ _ _ _ _ _ _ _ _ _ j' κ' W j κ m a b c ⟨cl, ov, mo⟩ sp
  obtain ⟨W₀, f, cn, s₀, h₀, hf⟩ := x4 p M.Y E' j' κ' W a b c sp cl
  have : CharZero W₀.K := (algebraMap W₀.K W₀.k).charZero
  have : CharZero W₀.N := charZero_of_injective_algebraMap (algebraMap W₀.K W₀.N).injective
  have : CharZero W.N := charZero_of_injective_ringHom f.injective
  have hy : OuterCentraliserHypotheses κ W₀ j m := by
    refine ⟨h₀, ?_, SurfaceGroupOuterActions.K.Y.markedAction_mono ?_ mo⟩
    · convert ov using 2 with e
      exact .symm <| CurvesBelowTowersStatements.chi_eq p f (W₀.Φ (m e)).toRingEquiv (W.Φ (m e)).toRingEquiv fun z => (hf z).2 _
    · exact Set.image_mono fun e o z u => f.injective (((hf z).2 _).trans (o _ ((hf z).1 u)))
  obtain ⟨ι, hι⟩ := (emb p W₀.k W₀.K s₀).2 cn
  obtain ⟨Z, V, i₀, y, h⟩ := OpenSubgroupCriterionThirdCase.BC_of_B0 OpenSubgroupCriterionThirdCase.pointLifting_B0 p M.Y E' j' κ' W₀ a b c ι hι
  have := charZero_ambient_field V
  obtain ⟨E₂, _, _, _, _, _, j₂, κ₂, m₂, o₂, le, mo₂⟩ := hby p M E E' j' κ' W₀ j κ m a b c hy ι Z V i₀ y h
  obtain ⟨w, nc⟩ := hyy p M Z E₂ j₂ κ₂ m₂ o₂ V mo₂
  obtain ⟨x, fy⟩ := ky p M Z E₂ j₂ κ₂ m₂ o₂ V w nc
  have lo := (decompositionGroupConj_holds p _ Z V x).1
  have sπ : Function.Surjective (V.π.comp m₂) := fun s => by
    obtain ⟨z, rfl⟩ := V.con.2.1 s
    obtain ⟨d, e, rfl⟩ := o₂.2.2.2.2.2.2.1 z
    exact ⟨e, by rw [map_mul, show V.π (Z.j d) = 1 from V.con.2.2.ge ⟨d, rfl⟩, one_mul]; rfl⟩
  obtain ⟨T, Φ, t1, t2, t3, t4, t5⟩ := gt p V.Ω M.Q M.Y.odd (m_emb V) V.F E₂ j₂ (V.π.comp m₂) κ₂ (ls p _ Z V x).1 ⟨o₂.1, o₂.2.1, V.con.1.comp o₂.2.2.1,
    by rw [MonoidHom.range_eq_top.2 sπ]; exact isOpen_univ, by rw [← MonoidHom.comap_ker, V.con.2.2, o₂.2.2.2.2.2.2.2], o₂.2.2.2.1⟩ _ (gy p M Z E₂ j₂ κ₂ m₂ o₂ V x fy)
  refine ⟨⟨V.Ω, _, _, _, T, m_emb V, t1, t2⟩, ?_⟩
  intro l R E₁ _ _ _ _ _ _ j₁ κ₁ m₁ kp lv Ω _ _ _ i
  obtain ⟨N, hN⟩ := ry p M Z E₂ j₂ κ₂ m₂ o₂ _ l lo fy fun e => by
    obtain ⟨e', q⟩ := le ⟨e, rfl⟩
    exact q ▸ kp e'
  obtain ⟨T', B', C, u, v, r⟩ := dl p M E E' j' κ' W₀ j κ m a b c hy ι Z V i₀ y h l R E₁ j₁ κ₁ m₁ kp lv
    (rl p M E E' j' κ' W₀ j κ m a b c hy ι Z V i₀ y E₂ j₂ κ₂ m₂ T Φ h o₂ t1 t2 t3 t4 t5 l R E₁ j₁ κ₁ m₁ kp lv ⟨N, fun U k v τ q co => hN k v τ q
      (tn p M Z E₂ j₂ κ₂ m₂ o₂ (Subgroup.isOpen_mono (Subgroup.map_le_range _ _) lo.2.2.1) mo₂ U k v τ q co)⟩) Ω (i.comp f)
  exact ⟨T', B', C, u, v, fun s e n q k => r s e n q fun z => (k (f z)).trans (congrArg i ((hf z).2 _).symm)⟩
end ProPGrothendieck.MarkedSurfaceGroups
