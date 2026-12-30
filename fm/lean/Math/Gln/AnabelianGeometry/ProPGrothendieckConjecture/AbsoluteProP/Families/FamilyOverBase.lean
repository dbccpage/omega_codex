import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.DecompositionGroupSection

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField
open ProPGrothendieck.SurfaceActionWeightCriterion (PreservesValuationSubring₃)
theorem kp_of_valuation_sub_lt_one {F : Type} [Field F] {V : ValuationSubring F} (s : F →+* F) (h : ∀ x ∈ V, V.valuation (s x - x) < 1) : PreservesValuationSubring₃ s V := fun z => by
  refine ⟨fun m => by_contra fun n => ?_, fun m => by simpa using V.add_mem _ _ ((V.valuation_le_one_iff _).1 (h z m).le) m⟩
  have z0 : z ≠ 0 := fun e => n (e ▸ V.zero_mem)
  have a : V.valuation z⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (V.valuation_le_one_iff _).1 n))
  have b := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel] at b
  have := mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 m) zero_le b
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ z0, map_one, map_one] at this
  exact this.false
theorem mem_and_not_valuation_sub_lt_one_of_valuation_eq_one {K F : Type} [Field K] [Field F] [Algebra K F] {V : ValuationSubring F} (v : IsPlaceTrivialOnConstants K V) {t : F} {S : Finset K} (n : S.Nonempty)
    (h : (V.comap (algebraMap K⟮t⟯ F)).valuation (aeval (AdjoinSimple.gen K t) (pb S)) = 1) : t ∈ V ∧ ∀ b ∈ S, ¬ V.valuation (t - algebraMap K F b) < 1 := by
  classical
  have e : algebraMap K⟮t⟯ F (aeval (AdjoinSimple.gen K t) (pb S)) = ∏ b ∈ S, (t - algebraMap K F b) := by
    rw [← aeval_algebraMap_apply]
    simp [pb]
  generalize aeval (AdjoinSimple.gen K t) (pb S) = z at h e
  have a : algebraMap K⟮t⟯ F z ∈ V := (ValuationSubring.valuation_le_one_iff (V.comap (algebraMap K⟮t⟯ F)) _).1 h.le
  have b : algebraMap K⟮t⟯ F z⁻¹ ∈ V := (ValuationSubring.valuation_le_one_iff (V.comap (algebraMap K⟮t⟯ F)) _).1 (by rw [map_inv₀, h, inv_one])
  have c : 0 < V.valuation (algebraMap K⟮t⟯ F z) := (Valuation.pos_iff _).2 ((_root_.map_ne_zero _).2 fun l => by simp [l] at h)
  rw [map_inv₀, ← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ c, e, map_prod] at b
  rw [← V.valuation_le_one_iff, e, map_prod] at a
  have k : ∀ b : K, algebraMap K F b ∈ V := fun b => v.2 _ (isAlgebraic_algebraMap b)
  have m : t ∈ V := by_contra fun m => by
    have l : 1 < V.valuation t := not_le.1 (mt (V.valuation_le_one_iff _).1 m)
    rw [Finset.prod_congr rfl fun b _ => V.valuation.map_sub_eq_of_lt_left (((V.valuation_le_one_iff _).2 (k b)).trans_lt l), Finset.prod_const] at a
    exact a.not_gt (one_lt_pow₀ l n.card_pos.ne')
  refine ⟨m, fun x u l => b.not_gt ?_⟩
  rw [← Finset.prod_erase_mul _ _ u]
  exact mul_lt_one_of_nonneg_of_lt_one_right (Finset.prod_le_one' fun y _ => (V.valuation_le_one_iff _).2 (sub_mem m (k y))) zero_le l
theorem curveFamilyGroupExists_of (l1 : L1) (bu : BU) (_ : NormalClosedSubgroupCover) (m1 : M1) (_ : HyperbolicCurveGaloisComparison) (wt : TrivialOnFrattiniQuotient) (fa : GenericCurveGroupExists) : CurveFamilyGroupExists := by
  intro p _ k _ _ _ S e ι q p2 S2 ov
  obtain ⟨M, _, _, _, π, πc, πs, gq, fr, fm⟩ := fa p k S e ι q p2 S2 ov
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 S2
  have rt : ∀ a ∈ S, (pb S).IsRoot a := fun a m => by rw [pb, IsRoot, eval_prod]; exact Finset.prod_eq_zero m (by simp)
  obtain ⟨_, ⟨C, ⟨-, d1, -, al, -⟩, -⟩, jc, js, -⟩ := m1 p k (pb S) a b p2 ⟨e.toRingHom⟩ (monic_prod_of_monic _ _ fun b _ => monic_X_sub_C b).ne_zero ab (rt a ha) (rt b hb)
  have ge : ∀ s ∈ Ge k⟮tt k⟯, q (mq p _ s) = 1 := fun s m => ov.2.2.2.2.1.ge ⟨s, m, rfl⟩
  have := al.isIntegral
  have : T2Space (Au k) := krullTopology_t2
  have qc : IsClosed (π.ker : Set M) := isClosed_eq πc continuous_const
  let H : Subgroup M := ((RootsOfUnityFixer p p).comap q).comap ((mq p _).comp π)
  have hc : IsClosed (H : Set M) := ((l1 p).2.2.2.2 _ (.inr ⟨p, rfl⟩)).2.preimage (ov.1.comp (jc.comp πc))
  have w := wt p M π.ker H inferInstance qc gq.1 fr
  refine ⟨M, _, _, (mq p _).comp π, π.ker, inferInstance, ?_, fun K _ _ e' x V ι' q' u1 u2 u3 u4 => (fm K e' x V ι' q' u1 u2 u3 u4).imp fun i h G s hG hs g => ?_⟩
  swap
  · obtain ⟨v1, c, v2, v3⟩ := hs.2 g
    obtain ⟨y, rfl⟩ := πs c
    obtain ⟨y', v4, v5⟩ := h y v2 (by rw [v3, v1, ← hG]; exact g.2)
    exact ⟨y, y', v3, by rw [v4, v3, v1], v5⟩
  rw [← map_comap_eq_self_of_surjective (f := (mq p (pb S)).comp π) (js.comp πs) ((RootsOfUnityFixer p p).comap q), ← ((bu p M H hc).2.2.2.2.2.2 _ _ (jc.comp πc)).1, comap_map_eq]
  refine sup_le (w.trans le_sup_right) fun y hy => ?_
  have : ProPGrothendieck.MeasureValuedCocycles.Pf M := {}
  obtain ⟨E, _, _, _, ρ, -, ρk⟩ := ProPGrothendieck.CuspidalExtension.exists_profinite_quotient_ker_eq (π.ker ⊔ centralizer π.ker) inferInstance (by
    rw [normal_mul]
    exact (qc.isCompact.mul (Set.isClosed_centralizer _).isCompact).isClosed)
  obtain ⟨g, gc, hg⟩ := exists_continuous_factor_of_ker_le₃ π ρ.toMonoidHom πc πs ρ.continuous (le_sup_left.trans ρk.ge)
  have bot : ProPResidual₃ p ((Ge k⟮tt k⟯).map g) ≤ ⊥ := by
    refine ((bu p E (H.map ρ.toMonoidHom) (hc.isCompact.image ρ.continuous).isClosed).2.2.2.2.1 _ ?_).1.trans ?_
    · rintro _ ⟨s, m, rfl⟩
      obtain ⟨y, rfl⟩ := πs s
      exact ⟨y, show q (mq p _ (π y)) ∈ RootsOfUnityFixer p p from ge _ m ▸ one_mem _, (hg y).symm⟩
    · rw [← ((bu p M H hc).2.2.2.2.2.2 _ _ ρ.continuous).1, le_bot_iff, Subgroup.map_eq_bot_iff, ρk]
      exact w.trans le_sup_right
  obtain ⟨s, m, hs⟩ := normalCore_le _ ((QuotientGroup.eq_one_iff _).1 hy)
  refine ρk.le ((hg y).symm.trans (bot ⟨g.subgroupMap _ s, mem_sInf.2 fun U ⟨u1, u2, u3⟩ => mem_sInf.1 m (U.comap (g.subgroupMap _)) ⟨u1.comap _,
    u2.preimage ((gc.comp continuous_subtype_val).subtype_mk _), by rwa [index_comap_of_surjective _ (g.subgroupMap_surjective _)], fun V v n σ i => ?_⟩, congrArg g hs⟩))
  obtain ⟨z, hz⟩ := πs σ.1
  suffices g σ.1 = 1 from mem_comap.2 ((show g.subgroupMap _ σ = 1 from Subtype.ext this) ▸ one_mem U)
  rw [← hz, hg]
  refine ρk.ge ?_
  obtain ⟨t1, t2⟩ := mem_and_not_valuation_sub_lt_one_of_valuation_eq_one v ⟨a, ha⟩ (not_not.1 n)
  obtain ⟨c, hc⟩ := ProPGrothendieck.HyperbolicCurves.exists_valuation_sub_algebraicClosure_lt_one d1 v _ t1
  obtain ⟨x, hx⟩ := (ov.2.1 c).2 (mem_algebraicClosure_iff.1 c.2)
  let _ : Algebra k (Qb p) := e.toRingHom.toAlgebra
  have ac : ∀ x, x ∈ Set.range (algebraMap (Qb p) (RatFuncAlgebraicClosure₃ (Qb p))) ↔ IsAlgebraic (Qb p) x := fun x => ⟨fun ⟨z, h⟩ => h ▸ isAlgebraic_algebraMap z,
    fun h => minpoly.mem_range_of_degree_eq_one (Qb p) x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))⟩
  have fx : ∀ (s : Au (Qb p)) z, s (algebraMap (Qb p) _ z) = algebraMap (Qb p) _ z := fun s z => s.commutes (algebraMap (Qb p) _ z)
  obtain ⟨j, hj⟩ := fm (Qb p) (.id _) x V (algebraMap _ _) 1 rfl (fun ⟨b, m, l⟩ => t2 b m (by rwa [← ov.2.2.1, l, RingHom.id_apply, hx])) ⟨v, by rwa [RingHom.id_apply, hx]⟩
    ⟨continuous_const, ac, fun _ => rfl, fun s z => (fx s z).symm, le_antisymm (fun u _ => by
      obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective _ u
      exact ⟨s, (_root_.mem_fixingSubgroup_iff _).2 fun y m => ((ac y).2 m).elim fun z h => h ▸ fx s z, rfl⟩) fun _ _ => rfl,
      le_antisymm (fun _ ⟨_, h⟩ => h ▸ one_mem _) fun u m => ⟨1, AlgEquiv.ext fun z => ((_root_.mem_fixingSubgroup_iff _).1 m z ⟨z, rfl⟩).symm⟩⟩
  obtain ⟨y', -, h⟩ := hj z (hz ▸ kp_of_valuation_sub_lt_one σ.1.toRingEquiv.toRingHom i) (by rw [hz, ge _ σ.2]; exact one_mem _)
  obtain ⟨u, hu⟩ := j.surjective ⟨y', rfl⟩
  rw [← mul_inv_cancel_left u.1 z]
  refine mul_mem_sup u.2 (mem_centralizer_iff.2 fun v m => ?_)
  have := congrArg Subtype.val (j.injective (a₂ := u * ⟨v, m⟩ * u⁻¹) (Subtype.ext ((h ⟨v, m⟩ ⟨_, π.normal_ker.conj_mem v m z⟩ rfl).trans (by rw [map_mul, map_mul, map_inv, hu]; rfl))))
  replace this : z * v * z⁻¹ = u.1 * v * u.1⁻¹ := this
  rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 this]
  group
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
