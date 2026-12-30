import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.RestrictedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FunctionWithOnePole

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem D2_of_LX_GP : InvariantValuationAtPoint → GeneralPointExists → D2 := by
  classical
  rintro lx gp p _ Y E _ _ _ _ _ _ j κ W - - - k Ω _ _ _ _ _ _ _ i n u tb ⟨T, B, C, fl, gB, H⟩
  obtain ⟨x, D, x1, -, -, -, x2⟩ := smallDegreeCoordinate_holds Ω _ Y.g ∅ fl.1 Set.finite_empty
  have Eo := openImage_eo_holds p Y Ω T fl x D ⟨x1, fun P u n l z m => (x2 P u n l).2.2 z m⟩
  obtain ⟨y, hy⟩ := gp k Ω n u ((D ∪ Finset.image₂ (· - ·) D D).erase 0) tb (Finset.notMem_erase _ _)
  obtain ⟨O, π, rs, ry, rc⟩ := lx k Ω n u (CoordinateIntegralClosure k u).toSubring y.toRingHom tb.1 tb.isAlgebraic_field (fun _ => Iff.rfl) fun z a e => (congrArg y (Subtype.ext e)).trans (y.commutes a)
  have un : ∀ b ∈ D ∪ Finset.image₂ (· - ·) D D, b ≠ 0 → O.valuation b = 1 := fun b m n => by
    obtain ⟨v, w, e, v0, w0⟩ := hy b (Finset.mem_erase.2 ⟨n, m⟩)
    have o : ∀ v : CoordinateIntegralClosure k u, y v ≠ 0 → O.valuation v.1 = 1 := fun v h => ((O.valuation_le_one_iff _).2 (ry v).1).eq_of_not_lt fun l => h ((ry v).2.symm.trans ((rs.ker _ (ry v).1).2 l))
    have := congrArg O.valuation e
    rwa [map_mul, o v v0, o w w0, mul_one] at this
  have mD : ∀ b ∈ D, b ∈ O := fun b m => (eq_or_ne b 0).elim (· ▸ zero_mem _) fun n => (O.valuation_le_one_iff _).1 (un b (Finset.mem_union_left _ m) n).le
  obtain ⟨R, U, r, uq, rr, rk, f0, ra⟩ := openImage_gt_holds p Y Ω T fl k O π x rs x.2 D Eo mD fun a m b m' e => by_contra fun n =>
    ((residue_eq_iff_valuation_sub_lt_one₃ rs (mD a m) (mD b m')).1 e).ne (un _ (Finset.mem_union_right _ (Finset.mem_image₂_of_mem m m')) (sub_ne_zero.2 n))
  have : CharZero U.KK := charZero_of_injective_algebraMap (algebraMap k _).injective
  have kd : ∀ d, PreservesValuationSubring₃ (T.af d) R := fun d => kp_of_unique_gs (T.af d) id (T.lin.1 d) (fun _ => Iff.rfl) ((tower_mem_fixedField_top_iff T _).1 x.2 d) uq
  obtain ⟨B0, g0, -⟩ := liftsDifferByInner_holds p k Y.Q (tp Y.a) (tp Y.b) U
  have lf : ∀ b : B0, ∃ w ∈ R, r w = b ∧ w ∈ adjoin Ω (B : Set T.KK) := fun b => by
    obtain ⟨z, z1, z2⟩ := rr.sur b
    obtain ⟨w, w1, w2, w3⟩ := exists_fixed_lift_of_fixed_residue T.lin.2 rr ⊤ z fun d _ => ⟨(kd d z).2 z1, by rw [ra d z z1, z2, (tower_mem_fixedField_top_iff U _).1 (g0 ▸ subset_adjoin _ _ b.2) d]⟩
    exact ⟨w, w1, w2.trans z2, gB.ge ((tower_mem_fixedField_top_iff T w).2 fun d => w3 d trivial)⟩
  choose l l1 l2 l3 using lf
  choose f hf using fun b => exists_finset_fixing_of_mem_adjoin _ (l3 b)
  obtain ⟨g, hg⟩ := exists_finset_fixing_of_mem_adjoin _ (gB.ge x.2)
  obtain ⟨c, hc⟩ := rc (C ∪ (g ∪ Finset.univ.biUnion f))
  refine ⟨U, B0, c, f0, g0, fun σ e _ h1 h2 => ?_⟩
  obtain ⟨s, s1, -, s2, s3⟩ := hc σ h1
  obtain ⟨τ, o⟩ := H s e trivial (fun z m => s2 z (Finset.mem_union_left _ m)) fun z => (s1 _).trans (congrArg _ (h2 z))
  have fx : ∀ a ∈ g ∪ Finset.univ.biUnion f, τ (algebraMap Ω _ a) = algebraMap Ω _ a := fun a m => (o.1 a).trans (congrArg _ (s2 a (Finset.mem_union_right _ m)))
  have k2 := kp_of_unique_gs τ s o.1 s3 (hg τ.toRingHom (fun a m => fx a (Finset.mem_union_left _ m)) o.2.2) uq
  have pc : ∀ a, algebraMap k Ω a ∈ O ∧ π (algebraMap k Ω a) = a := fun a => ⟨(ry (algebraMap k (CoordinateIntegralClosure k u) a)).1, (ry (algebraMap k (CoordinateIntegralClosure k u) a)).2.trans (y.commutes a)⟩
  obtain ⟨τ0, t0⟩ := exists_residue_ringAut_of_preserves rr τ k2
  refine ⟨τ0, fun a => ?_, fun d w => ?_, fun b m => ?_⟩
  · have := t0 _ ((((uq R).2 rfl).1 _).2 (pc a).1)
    rwa [o.1, s1, rk _ (pc _).1, rk _ (pc _).1, (pc _).2, (pc _).2] at this
  · obtain ⟨z, m, rfl⟩ := rr.sur w
    rw [← ra d z m, t0 _ ((kd d z).2 m), t0 _ m, o.2.1, ra _ _ ((k2 z).2 m)]
  · have := t0 _ (l1 ⟨b, m⟩)
    rwa [show τ (l ⟨b, m⟩) = _ from hf _ τ.toRingHom (fun a h => fx a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, h⟩))) o.2.2, l2] at this
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
