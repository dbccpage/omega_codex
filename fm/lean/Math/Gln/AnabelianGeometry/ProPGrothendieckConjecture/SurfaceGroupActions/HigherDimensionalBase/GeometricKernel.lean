import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CurveCriterionTop

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem continuous_action_orbit (Z : Ac Y) (q : Y.Q) : Continuous fun e => Z.κ e q := by
  rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff]
  simp only [Function.comp_def, fun e q => (Z.inn e q).1]
  fun_prop
theorem hasGermIn_of_basisRelationNearIdentity_key {Z Z' : Ac Y} {A : Subgroup Z.E} {A' : Subgroup Z'.E} (c : IsClosed (A' : Set Z'.E))
    (h : Z.HoldsNearOne A fun e => ∃ e' ∈ A', Z'.pr e' = Z.pr e ∧ Z'.κ e' = Z.κ e) : HasGermIn Z A Z' A' := by
  intro U
  obtain ⟨V, h⟩ := h
  let T := ((A' ⊓ U.toSubgroup).map (Z'.pr.prod Z'.κ)).comap (Z.pr.prod Z.κ)
  have cT : IsClosed (T : Set Z.E) := by
    have : IsClosed {x : Z.E × Z'.E | (x.2 ∈ A' ∧ x.2 ∈ U) ∧ Z'.pr x.2 = Z.pr x.1 ∧ ∀ q, Z'.κ x.2 q = Z.κ x.1 q} :=
      ((c.inter U.isClosed).preimage continuous_snd).inter ((isClosed_eq (Z'.con.2.2.comp continuous_snd) (Z.con.2.2.comp continuous_fst)).inter (by
        change IsClosed {x : Z.E × Z'.E | ∀ q, Z'.κ x.2 q = Z.κ x.1 q}
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun q => isClosed_eq ((continuous_action_orbit Z' q).comp continuous_snd) ((continuous_action_orbit Z q).comp continuous_fst)))
    convert (this.isCompact.image continuous_fst).isClosed using 1
    ext e
    exact ⟨fun ⟨x, a, b⟩ => ⟨(e, x), ⟨a, congrArg Prod.fst b, DFunLike.congr_fun (congrArg Prod.snd b)⟩, rfl⟩,
      fun ⟨x, ⟨a, b, k⟩, l⟩ => l ▸ ⟨x.2, a, Prod.ext b (MulEquiv.ext k)⟩⟩
  have : (T.subgroupOf (A ⊓ V.toSubgroup)).FiniteIndex := ⟨by
    change T.relIndex _ ≠ 0
    rw [Subgroup.relIndex_comap]
    refine mt (Subgroup.relIndex_eq_zero_of_le_right (L := A'.map (Z'.pr.prod Z'.κ)) ?_) ?_
    · rintro _ ⟨e, m, rfl⟩
      obtain ⟨x, a, b, k⟩ := h e m.1 m.2
      exact ⟨x, a, Prod.ext b k⟩
    · rw [← Subgroup.relIndex_comap]
      refine mt (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _)) ?_
      rw [Subgroup.inf_relIndex_left]
      have : Finite (Z'.E ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
      have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      exact Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨S, s1, s2⟩ := isOpen_induced_iff.1 ((T.subgroupOf (A ⊓ V.toSubgroup)).isOpen_of_isClosed_of_finiteIndex (cT.preimage continuous_subtype_val))
  obtain ⟨N, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s1 (s2.ge (one_mem (T.subgroupOf (A ⊓ V.toSubgroup))))
  refine ⟨V ⊓ N.toOpenSubgroup, fun e a b => ?_⟩
  obtain ⟨x, u, v⟩ := s2.le (show (⟨e, a, b.1⟩ : (A ⊓ V.toSubgroup :)) ∈ Subtype.val ⁻¹' S from k b.2)
  exact ⟨x, u.1, u.2, congrArg Prod.fst v, congrArg Prod.snd v⟩
theorem commonOpenPartGerm_holds : CommonOpenPartGerm := by
  intro p _ Y Z A l Z' A' D φ l' _ _ _ h s _
  refine ⟨hasGermIn_of_basisRelationNearIdentity_key l'.1 ⟨.comap Z.pr Z.con.2.2 ⟨_, l'.2.2.1⟩, ?_⟩, hasGermIn_of_basisRelationNearIdentity_key l.1 ⟨⊤, fun e a _ => ?_⟩⟩
  · rintro e a ⟨x, b, k⟩
    obtain ⟨d, m, rfl⟩ := s x b
    obtain ⟨q, z⟩ := l.2.2.2 (d.1⁻¹ * e) (mul_mem (inv_mem m) a) (by rw [map_mul, map_inv, ← (h d).1, k, inv_mul_cancel])
    exact ⟨φ d * Z'.j q, mul_mem b (l'.2.1 ⟨q, rfl⟩), by rw [map_mul, (Z'.inn 1 q).2, mul_one, k], by rw [map_mul, kappa_j_eq_conj, ← z, (h d).2]; simp⟩
  · obtain ⟨d, m, rfl⟩ := s e a
    exact ⟨d, m, (h d).1.symm, (h d).2.symm⟩
end ProPGrothendieck.SurfaceActionLimitTower.M
