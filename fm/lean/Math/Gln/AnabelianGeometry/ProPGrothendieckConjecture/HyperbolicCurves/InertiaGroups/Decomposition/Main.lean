import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.InertiaGroups.Decomposition.NormalizesInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.InertiaGroups.Decomposition.SmallElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves.NonabelianLevel

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Subgroup Filter Topology
set_option linter.unusedVariables false in
theorem inertiaElementCriterion_of_closedAbelianProcyclic (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (ig : InfiniteImageOnCompletedLevel) (sv : PowerSurvivesOnCompletedLevel) (ac2 : ClosedAbelianProcyclic) (yb : StableClassOverGaloisExtension) : InertiaElementCriterion := by
  rintro p _ K Ω E _ _ _ _ _ L C _ _ _ _ j p2 g cv jc js jk ⟨a, ha, b, hb, ab⟩ iu _ ⟨x, hx, rfl⟩
  have := cv.2.2.2.1
  have := hs_gal L
  have := Ge_normal₃ L
  have := js.compactSpace jc
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out] at jk
  have k1 : ∀ s : ProPGrothendieck.Ge L, s ∈ NuS L C {p} ↔ j s = 1 := fun s => by rw [← mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective, ← jk]; rfl
  refine ⟨fun ⟨V, v, t, i, e⟩ => ?_, fun ⟨U, hU⟩ => by_contra fun no => ?_⟩
  · obtain ⟨U, hU⟩ := exists_openSubgroup_of_eventually_nhds_one₂ (eventually_exists_mul_preserves_place cv v)
    refine ⟨⟨U.toSubgroup.map j, hs_map j jc (by rw [j.range_eq_top.2 js]; exact isOpen_univ) _ U.isOpen⟩, ?_⟩
    rintro _ ⟨s, m, rfl⟩
    obtain ⟨d, d1, d2⟩ := hU s m
    have t1 := FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V t fun y => (ProPGroupsOfCurves.mem_valuationSubring_iff_map_mem V t i y).symm
    refine ⟨_, mem_map_of_mem j d1, ?_⟩
    simpa only [map_mul, map_inv, e] using map_mem_topologicalClosure_zpowers j jc (le_topologicalClosure _ (mem_zpowers _)) (conj_inertia_mem_topologicalClosure_zpowers V.valuation (fun y m => i y ((V.valuation_le_one_iff y).1 m))
      (fun k => k.rec (fun _ => rfl) fun k ih y => by rw [pow_succ', AlgEquiv.mul_apply, t1, ih])
      (fun n n0 => FinitelyGeneratedFields.valuation_eq_one_of_mem_of_inv_mem₉ V (Nat.cast_ne_zero.2 n0) (natCast_mem V _) (v.2 _ (isAlgebraic_natCast n).inv)) (FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V _ d2))
  have na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p} := ⟨⟨a, ha⟩, ⟨b, hb⟩, fun m => ab (by simpa [mul_inv_eq_iff_eq_mul] using (k1 _).1 m)⟩
  obtain ⟨M, le, fM, fx, nM, iM⟩ := ig p {p} K Ω L C p2 rfl g cv.1 cv.2.1 cv.2.2.2.2 na iu
  obtain ⟨M', k, u, le', fM', fx', ue, un⟩ := sv p {p} K Ω L C p2 rfl g cv.1 cv.2.1 cv.2.2.2.2 na ⟨x, hx⟩
    (fun V v t i m => no ⟨V, v, t, i, by simpa [mul_inv_eq_one] using (k1 _).1 m⟩) M le fM fx
  have := hs_alg le
  have := hs_alg le'
  have := hs_gal M'
  have tr : ∀ (M : IntermediateField K Ω) [Algebra.IsAlgebraic M Ω], Algebra.trdeg K M = 1 := fun M _ => by rw [hs_tr, ← hs_tr L, cv.2.1]
  obtain ⟨nM', iM', -⟩ := sm p {p} K Ω M ∅ p2 rfl g fM (tr M) Set.finite_empty nM M' le' ∅ fM' (fun _ => id) Set.finite_empty
  obtain ⟨-, -, -, kl, -⟩ := kl_main p {p} K Ω L M' (le.trans le') C _ cv.1 fM' cv.2.1 cv.2.2.2.2 rfl
  let i := hsC (M1 := L) (M2 := M') 1 (le.trans le')
  have ic : Continuous i := hsC_cont _ _
  obtain ⟨H, cH, hH⟩ := exists_isClosed_conj_mem_closure_zpowers (j x)
  obtain ⟨W, oW, hW⟩ := klO (L := L) fM'
  have ev := eventually_exists_mem_inf_mul_inv_mem (ProPGrothendieck.Ge L) (H.comap j) W (isClosed_Ge L) (cH.preimage jc) oW (by
    filter_upwards [(U.isOpen.preimage jc).mem_nhds (U.toSubgroup.comap j).one_mem] with s m
    obtain ⟨_, ⟨d, d1, rfl⟩, q⟩ := hU _ m
    exact ⟨d, d1, (hH _).2 (by rwa [map_mul])⟩)
  rw [← map_one i] at ev
  obtain ⟨U', hU'⟩ := exists_openSubgroup_of_eventually_nhds_one₂ (ic.continuousAt.eventually ev)
  refine un ((mem_map_iff_mem (ProPGrothendieck.Ge M').subtype_injective).1 (yb p {p} K Ω M' ∅ p2 rfl g fM' (tr M') Set.finite_empty nM' rfl (iM' iM) U' u u.2 fun s m => ?_))
  obtain ⟨σ, ⟨s1, s2⟩, s3⟩ := hU' s m
  obtain ⟨σ, rfl⟩ : ∃ τ, i τ = σ := ⟨hsU σ (hW σ s1), rfl⟩
  refine ⟨σ * s⁻¹, (hs_mem _).2 ((hs_mem _).1 s3), ?_⟩
  have e : j.comp i u = j x ^ k := by rw [← map_pow]; exact congrArg j (AlgEquiv.ext ue)
  have q := pow_mem_topologicalClosure_zpowers_pow k ((hH _).1 s2)
  rw [conj_pow, ← e] at q
  obtain ⟨w, w1, w2⟩ := mem_map_topologicalClosure_zpowers (j.comp i) (jc.comp ic) q
  obtain ⟨n, n1, n2⟩ := jk.le (show j (i (w⁻¹ * (σ * u.1 * σ⁻¹))) = 1 by simpa [inv_mul_eq_one] using w2)
  have n3 : ∀ y, n.1 y = (w⁻¹ * (σ * u.1 * σ⁻¹)) y := fun y => DFunLike.congr_fun n2 y
  rw [inv_mul_cancel_right, ← mul_inv_cancel_left w (σ * u.1 * σ⁻¹)]
  refine mul_mem (topologicalClosure_mono le_sup_left w1) (le_topologicalClosure _ (mem_sup_right ⟨⟨_, (hs_mem _).2 fun y m => (n3 y).symm.trans ((hs_mem _).1 n.2 y m)⟩, ?_, rfl⟩))
  exact mem_sInf.2 fun A h => mem_sInf.1 ((kl _ n n3).2 rfl fx' n1) A ⟨h.1, h.2.1, h.2.2.1, fun V v _ => h.2.2.2 V v id⟩
end ProPGrothendieck.HyperbolicCurves
