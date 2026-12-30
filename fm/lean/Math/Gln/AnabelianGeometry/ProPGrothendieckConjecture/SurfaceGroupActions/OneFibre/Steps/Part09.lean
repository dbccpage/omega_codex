import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem XN_of_X2_BC_CF_DN_RD_RG_DS : X2 → BaseChangeOfConstants → BranchedCoverFamilyProperty → DecompositionGroupCriterion → PadicEmbeddingReduction → BranchedCoverRigidity → ConstantEmbeddingProperty → FibreMainStatement := by
  intro x2 bc cf dn rd rg ds p _ Y E _ _ _ _ _ _ j κ W a b c sp T B fi Ω _ _ _ i
  obtain ⟨W₀, f, T₀, B₀, cn, s₀, f₀, hf⟩ := x2 p Y E j κ W a b c sp T B fi
  obtain ⟨ι, hι⟩ := (emb p W₀.k W₀.K s₀).2 cn
  obtain ⟨Z, V, i₀, y, h⟩ := bc p Y E j κ W₀ a b c ι hι
  have : CharZero V.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) V.Ω).injective
  obtain ⟨U, J, hJ⟩ := bcx_holds _ _ Y.Q ι T₀
  have o := cf p Y E j κ W₀ a b c ι Z V i₀ y T₀ B₀ U J h f₀ hJ
  obtain ⟨n, r⟩ := rd p Y Z V y U o (dn p Y Z V y ⟨U, o⟩)
  obtain ⟨T', B', C, u, v, w⟩ := ds p Y E j κ W₀ a b c ι Z V i₀ y h n (rg p Y E j κ W₀ a b c ι Z V i₀ y T₀ B₀ U J h f₀ hJ n r) Ω (i.comp f)
  exact ⟨T', B', C, u, v, fun s e m l k => w s e m l fun z => (k (f z)).trans (congrArg i (hf e z).symm)⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
