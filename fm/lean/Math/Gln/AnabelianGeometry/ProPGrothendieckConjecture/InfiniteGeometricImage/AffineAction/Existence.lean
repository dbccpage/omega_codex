import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.AutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.GradedPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.ClassStabilizer

noncomputable section
namespace ProPGrothendieck.SO.A
open Multiplicative Filter Topology ProPGrothendieck.VirtuallySolubleAction
theorem ae_of (au : S.CompactAutomorphismMultiplier) (fr : AffineActionFrame) (km : LogNilpotencyIndexExists) (cb : CyclicLogWordsPairRootsToZero) (nd : CommonNodeExists) (fx : NormalSubgroupNodeGivesNode) (fu : F.NearIdentityNodeStatement) : CyclicClassFiniteOrbit := by
  rintro p hp Y τ s q u ⟨cτ, hs, iq, rel, inf⟩
  obtain ⟨-, C, _, _, _, L, J, η, U, li, lift, LJ, cJ, cη, hη, into, iJ, hU⟩ := au p Y
  have JL : ∀ e q, J (L e q) = e * J q * e⁻¹ := fun e q => li (by ext; simp [LJ])
  have cL := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding cJ iJ JL
  have Jn : J.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, JL e q⟩⟩
  have jc : IsClosed (J.range : Set C) := (isCompact_range cJ).isClosed
  have mi : ∀ e, L e ∈ In Y ↔ e ∈ J.range := fun e => ⟨fun ⟨y, h⟩ => ⟨y, li ((LJ y).trans h)⟩, fun ⟨y, h⟩ => ⟨y, h ▸ (LJ y).symm⟩⟩
  obtain ⟨s, rfl⟩ := lift s hs.1
  choose t ht using fun z => lift (τ z) (cτ.comp (.prodMk_right z))
  have ct : Continuous t := into _ t fun y => by simp only [ht]; exact cτ.comp (.prodMk_left y)
  obtain ⟨t, rfl⟩ : ∃ T : Multiplicative ℤ_[p] →* C, ⇑T = t := ⟨.mk' t fun _ _ => li (by simp [ht]), rfl⟩
  obtain rfl : L.comp t = τ := MonoidHom.ext ht
  let π := QuotientGroup.mk' J.range
  have r1 : ∀ z, π s * π (t (ofAdd z)) * (π s)⁻¹ = π (t (ofAdd (q * z))) := fun z => PadicInt.denseRange_natCast.induction_on z
    (isClosed_eq (((QuotientGroup.continuous_mk.comp ct).const_mul _).mul_const _) (QuotientGroup.continuous_mk.comp (ct.comp (continuous_const_mul _)))) fun n => by
      have : π s * π (t (ofAdd 1)) * (π s)⁻¹ = π (t (ofAdd q.1)) := mul_inv_eq_one.1 ((QuotientGroup.eq_one_iff (s * t (ofAdd 1) * s⁻¹ * (t (ofAdd q.1))⁻¹)).2 ((mi _).1 (by simpa using rel)))
      rw [mul_comm q.1, ← nsmul_eq_mul, ← nsmul_one n, ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, map_pow, map_pow, ← conj_pow, this]
  have r2 : ∀ (n : ℕ) z, π (s ^ n) * π (t (ofAdd z)) * (π (s ^ n))⁻¹ = π (t (ofAdd ((q ^ n).1 * z))) := fun n => n.rec (by simp) fun n i z => by
    rw [pow_succ, pow_succ, Units.val_mul, mul_assoc (q ^ n).1, ← i, ← r1, map_mul]; group
  have pw : ∀ (V : OpenSubgroup C) e, ∃ n ≠ 0, e ^ (n : ℕ) ∈ V := fun V e => have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
    (V.toSubgroup.exists_pow_mem_of_index_ne_zero V.toSubgroup.index_ne_zero_of_finite e).imp fun n h => ⟨h.1.ne', h.2.2⟩
  have sm : ∀ e ∈ U, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (L e) := fun e m => by simpa using hU 1 e m
  obtain ⟨a, a0, ha⟩ := pw U s
  obtain ⟨b, b0, hb⟩ := pw U (t (ofAdd 1))
  have n0 : a * (p - 1) ≠ 0 := mul_ne_zero a0 (by have := hp.out.two_le; omega)
  let t' := t.comp (powMonoidHom b)
  have e1 : L.comp t' (ofAdd 1) = L (t (ofAdd 1) ^ b) := congrArg L (map_pow t _ b)
  have tp : IsInfiniteTwistedPairMultiplier (L.comp t') (L s ^ (a * (p - 1))) (q ^ (a * (p - 1))) (u ^ (a * (p - 1))) := ⟨cτ.comp ((continuous_pow b).prodMap continuous_id), SO.C.hasMultiplier_pow hs _, fun o => iq (o.of_pow n0), by
    simpa using (mi _).2 ((QuotientGroup.eq_one_iff (s ^ (a * (p - 1)) * t' (ofAdd 1) * (s ^ (a * (p - 1)))⁻¹ * (t' (ofAdd (q ^ (a * (p - 1))).1))⁻¹)).1 (mul_inv_eq_one.2 ((r2 _ (b • 1)).trans (congrArg (π <| t <| ofAdd ·) (by simp [mul_comm]))))),
    fun n o => by rw [e1, map_pow, ← pow_mul]; exact inf _ (mul_ne_zero b0 o)⟩
  have ap := fun {T} (h : ForallAutomorphismPairWithLogs T) => h p Y _ _ _ _ tp (by rw [← map_pow, pow_mul]; exact sm _ (pow_mem ha _)) (e1 ▸ sm _ hb) (by
    rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero, pow_mul, Units.val_pow_eq_pow_val, map_pow]
    exact ZMod.pow_card_sub_one_eq_one ((q ^ a).isUnit.map _).ne_zero)
  obtain ⟨-, h1, vu, -⟩ := ap fr
  obtain ⟨k, k0, mx⟩ := ap km
  rw [e1] at h1 vu mx
  have c1 : ∀ e, Continuous (L e) := fun e => cL.comp (.prodMk_right e)
  replace h1 : _ ∈ η.ker := (hη _ 1).1 h1.2
  obtain ⟨x, hx⟩ := nd p Y _ k (by rintro _ ⟨n, rfl⟩; simp only [← map_zpow]; exact ⟨sm _ (zpow_mem hb n), c1 _, (hη _ 1).2 (zpow_mem h1 n)⟩) vu k0 mx (e1 ▸ ap cb k k0 (e1 ▸ mx))
  have st : ∀ x e, HoldsForPowersOnAllLayers p (.zpowers (L e)) x → ∃ n ≠ 0, ∀ m, ∃ g, L (e ^ (n * m : ℕ)) x ∈ (Subgroup.zpowers (g * x * g⁻¹)).topologicalClosure := fun x e h => by
    obtain ⟨N, hN⟩ := fu p Y x
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : C))
      (P := fun e y => (L e y)⁻¹ * y ∈ N) fun y _ => ((cL.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one))
    obtain ⟨n, o⟩ := pw V.toOpenSubgroup e
    exact ⟨n, o.1, fun m => hN _ (c1 _) (fun y => interior_subset (hV (pow_mul e n m ▸ pow_mem o.2 m :)) y trivial)
      (H.nd_of_relIndex_ne_zero (by rw [Subgroup.relIndex_eq_one.2 (by rw [map_pow]; exact Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers ..))]; exact one_ne_zero) h)⟩
  replace hx := hx _ (Subgroup.mem_zpowers _)
  obtain ⟨c, c0, hc⟩ := st x _ hx
  obtain ⟨T, cT, nT, hT⟩ := F.lc_st ({ E := C, j := J, κ := L, pr := 1, con := ⟨cJ, iJ, continuous_const⟩, inn := fun e q => ⟨JL e q, rfl⟩ } : SurfaceActionWeightCriterion.Ac Y) hx.1
  let G := ((π.comp t).comp (powMonoidHom (b * c))).range.comap π
  have cG : IsClosed (G : Set C) := (isCompact_range (QuotientGroup.continuous_mk.comp (ct.comp (continuous_pow _)))).isClosed.preimage QuotientGroup.continuous_mk
  have jG : ∀ y, J y ∈ G := fun y => ⟨1, (map_one _).trans ((QuotientGroup.eq_one_iff (N := J.range) _).2 ⟨y, rfl⟩).symm⟩
  have le : ∀ K : Subgroup C, IsClosed (K : Set C) → J.range ≤ K → (t (ofAdd 1) ^ b) ^ c ∈ K → G ≤ K := fun K a j m e ⟨z, o⟩ => by
    rw [← mul_inv_cancel_left (t (z ^ (b * c))) e]
    refine mul_mem (PadicInt.denseRange_natCast.induction_on (p := fun z => t (ofAdd z ^ (b * c)) ∈ K) z.toAdd (a.preimage (ct.comp (continuous_pow _))) fun n => ?_) (j (QuotientGroup.eq.1 o))
    rw [← nsmul_one n, ofAdd_nsmul, ← pow_mul, mul_comm n, pow_mul, pow_mul, map_pow, map_pow, map_pow]
    exact pow_mem m n
  have nm : ∀ e, e ∈ Subgroup.normalizer (G : Set C) ↔ ∀ g ∈ G, e * g * e⁻¹ ∈ G ∧ e⁻¹ * g * e ∈ G := fun e => ⟨fun h g m => ⟨(h g).1 m, (h _).2 (by simpa [mul_assoc] using m)⟩, fun h g => ⟨fun m => (h g m).1, fun m => by simpa [mul_assoc] using (h _ m).2⟩⟩
  obtain ⟨y, hy⟩ := fx p Y _ _ (compactness_condition_map cJ iJ JL cG jG) (compactness_condition_map cJ iJ JL (D := Subgroup.normalizer (G : Set C)) (by
      simp only [show (Subgroup.normalizer (G : Set C) : Set C) = {e | _} from Set.ext nm, Set.ofPred_forall]
      exact isClosed_biInter fun g _ => (cG.preimage (by fun_prop)).inter (cG.preimage (by fun_prop))) fun y => G.le_normalizer (jG y)) (Subgroup.map_mono G.le_normalizer) (Subgroup.le_normalizer_map L) (by_contra fun z => by
      obtain ⟨n, o, -, w, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero z (a := L (t (ofAdd 1 ^ (b * c)))) ⟨_, ⟨_, rfl⟩, rfl⟩
      rw [map_pow, map_pow, ← pow_mul] at w
      exact inf _ (mul_ne_zero (mul_ne_zero b0 c0) o.ne') w) (by
      rintro _ ⟨e, m, rfl⟩ v o
      rw [← (hη _ _).1 o.2, show η e = 1 from le η.ker (isClosed_singleton.preimage cη) (by rintro _ ⟨y, rfl⟩; exact (hη _ 1).1 (LJ y ▸ (SO.C.hasMultiplier_conj_one y).2)) (pow_mem h1 c) m]
      exact .one) x (H.nd_of_relIndex_ne_zero (by
      rw [Subgroup.relIndex_eq_one.2 (Subgroup.map_mono (le T cT (by rintro _ ⟨y, rfl⟩; exact hT _ y (show L (J y) x ∈ _ by rw [LJ]; exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))) (mul_one c ▸ (hc 1).elim (hT _))))]; exact one_ne_zero) nT)
  have f := fun e (m : e ∈ Subgroup.normalizer (G : Set C)) => st y e (H.nd_of_relIndex_ne_zero (by rw [Subgroup.relIndex_eq_one.2 (Subgroup.zpowers_le.2 (Subgroup.mem_map_of_mem L m))]; exact one_ne_zero) hy)
  have r3 : ∀ z : ℤ_[p], π s * π (t (ofAdd z ^ (b * c))) * (π s)⁻¹ = π (t (ofAdd (q * z) ^ (b * c))) := fun z => by simp only [map_pow, ← r1, conj_pow]
  obtain ⟨n, o, hn⟩ := f s ((nm _).2 fun g ⟨z, e⟩ => ⟨⟨_, (r3 z.toAdd).symm.trans (congrArg (π s * · * (π s)⁻¹) e)⟩, ofAdd (q⁻¹.1 * z.toAdd), by
    have := r3 (q⁻¹.1 * z.toAdd)
    rw [Units.mul_inv_cancel_left, show π (t (ofAdd z.toAdd ^ (b * c))) = π g from e] at this
    rw [map_mul π, map_mul π, map_inv π, ← this]; simp [mul_assoc]⟩)
  obtain ⟨m, w, hm⟩ := f (t (ofAdd 1)) ((nm _).2 fun g ⟨z, e⟩ => by
    replace e : π (t (z ^ (b * c))) = π g := e
    refine ⟨⟨z, ?_⟩, z, ?_⟩ <;> (rw [map_mul π, map_mul π, ← e, ← map_inv t]; simp only [← map_mul]; exact congrArg (π <| t ·) (by simp)))
  refine ⟨y, hy.1, n * m, mul_ne_zero o w, ?_⟩
  rintro _ (rfl | rfl)
  exacts [map_pow L s _ ▸ hn m, by rw [mul_comm]; exact map_pow L _ _ ▸ hm n]
end ProPGrothendieck.SO.A
