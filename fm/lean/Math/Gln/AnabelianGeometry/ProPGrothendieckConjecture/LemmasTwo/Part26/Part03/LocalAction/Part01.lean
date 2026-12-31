import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.LocalAction.Statement

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M M' : IntermediateField (Qb p) X.Ω} {Y : ClosedProPSurfaceGroup p} {h : ProPGrothendieck.Ge M →* Y.Q} {h' : ProPGrothendieck.Ge M' →* Y.Q} (G : IsProPCurveGroup p ∅ h)
include G
theorem eventually_inv_mul_mem_of_conj (N : OpenSubgroup Y.Q) : ∀ᶠ γ in fixingFiniteSetFilter X.Ω, ∀ u v : ProPGrothendieck.Ge M, (∀ z, v.1 (γ z) = γ (u.1 z)) → (h u)⁻¹ * h v ∈ N := by
  have := G.1.2.2.2.1
  obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset {γ | h ⟨γ, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M γ⟩ ∈ N}).1 ((N.isOpen.preimage (G.2.1.comp (continuous_id.subtype_mk _))).mem_nhds (show h 1 ∈ N by simp))
  have o : ∀ z : X.Ω, ∀ᶠ s in fixingFiniteSetFilter X.Ω, ∀ γ : X.Ω ≃ₐ[M] X.Ω, s (γ z) = γ z := fun z => ⟨((minpoly M z).rootSet_finite X.Ω).toFinset, fun s m γ => m _ (by
    rw [Set.Finite.mem_toFinset, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])⟩
  refine ((eventually_all_finset T).2 fun z _ => o z).mono fun s d u v b => ?_
  rw [← map_inv, ← map_mul]
  refine hT (u⁻¹ * v).1 fun z m => u.1.symm_apply_eq.2 ?_
  have := b z
  rwa [d z m, show s z = z from d z m 1] at this
theorem fz_le_of_conj (G' : IsProPCurveGroup p ∅ h') (H : ∀ᶠ s in fixingFiniteSetFilter X.Ω, (∀ c : ℚ_[p], s (algebraMap (Qb p) _ (algebraMap _ _ c)) = algebraMap (Qb p) _ (algebraMap _ _ c)) → ∃ d : Y.Q, ActsByRelation h s fun y z => ActsByRelation h' s fun y' z' => y = y' → z = d * z' * d⁻¹)
    (O : OpenSubgroup Y.Q) : HodgeTateWeightZeroPart p h' O.toSubgroup ≤ HodgeTateWeightZeroPart p h O.toSubgroup := Submodule.span_mono (by
  rintro l ⟨c1, c2, S, K⟩
  have := eventually_mem_open_of_iInter_closed_subset (F := fixingFiniteSetFilter X.Ω) (t := fun i : OpenNormalSubgroup Y.Q × Y.Q => {d | i.2⁻¹ * (d * i.2 * d⁻¹) ∈ i.1}) (W := ⋃ q : Subgroup.center Y.Q, (· * q.1) ⁻¹' O) (P := fun s d => ActsByRelation h s fun y z => ActsByRelation h' s fun y' z' => y = y' → z = d * z' * d⁻¹)
    (fun i => i.1.isClosed.preimage (f := fun d => i.2⁻¹ * (d * i.2 * d⁻¹)) (by fun_prop)) (isOpen_iUnion fun q => O.isOpen.preimage (continuous_mul_const _)) (fun d m => Set.mem_iUnion.2 ⟨⟨d⁻¹, inv_mem (Subgroup.mem_center_iff.2 fun y => by_contra fun n => by
      obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y⁻¹ * (d * y * d⁻¹))) fun e => n (eq_mul_inv_iff_mul_eq.1 (inv_mul_eq_one.1 (Set.mem_singleton_iff.1 e).symm))
      exact hN (m (N, y)) rfl)⟩, by simp⟩) fun ⟨N, y⟩ => ((eventually_inv_mul_mem_of_conj G N.toOpenSubgroup).and (eventually_inv_mul_mem_of_conj G' N.toOpenSubgroup)).mono fun s c d x => by
      obtain ⟨u, rfl⟩ := G.2.2.1 y
      obtain ⟨u', e⟩ := G'.2.2.1 (h u)
      obtain ⟨v, a, b⟩ := x u
      obtain ⟨v', a', b⟩ := b u'
      have := N.toSubgroup.mul_mem (c.1 u v a) (N.2.conj_mem _ (inv_mem (c.2 u' v' a')) d)
      rwa [b e.symm, e, show ∀ y z : Y.Q, y⁻¹ * (d * z * d⁻¹) * (d * (y⁻¹ * z)⁻¹ * d⁻¹) = y⁻¹ * (d * y * d⁻¹) from fun _ _ => by group] at this
  obtain ⟨T, t⟩ := (H.and this).and (show ∀ᶠ s in fixingFiniteSetFilter X.Ω, ∀ z ∈ S, s z = z from ⟨S, fun _ a => a⟩)
  refine ⟨c1, c2, T, fun s hs σ cσ hσ u v a b o ha hb => ?_⟩
  obtain ⟨⟨t1, t2⟩, t3⟩ := t s.toRingEquiv hs
  obtain ⟨d, x⟩ := t1 fun x => by rw [← IsScalarTower.algebraMap_apply]; exact s.commutes x
  obtain ⟨q, m⟩ := Set.mem_iUnion.1 (t2 d x)
  obtain ⟨u', e⟩ := G'.2.2.1 (h u)
  obtain ⟨v', f, g⟩ := e2_u x o u'
  let w : O.toSubgroup := ⟨_, m⟩
  refine .trans ?_ (K s t3 σ cσ hσ u' v' a (w⁻¹ * b * w) f (e.trans ha) ?_)
  · exact add_left_cancel (((add_comm _ _).trans (c2 b w).symm).trans ((congrArg l (by group)).trans (c2 w _)))
  show _ = (d * q)⁻¹ * b * (d * q)
  rw [← hb, g e.symm, show ∀ z : Y.Q, (d * q)⁻¹ * (d * z * d⁻¹) * (d * q) = q.1⁻¹ * (z * q) from fun _ => by group, Subgroup.mem_center_iff.1 q.2, inv_mul_cancel_left])
end
theorem local_action_lemma_holds : MoA := by
  intro p _ Ω _ _ _ Y M M' h h' G G' H
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have := G.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let X : ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans G.1.2.1, ζ := ζ, ep := hζ }
  have e (O : OpenSubgroup Y.Q) : HodgeTateWeightZeroPart p h O.toSubgroup = HodgeTateWeightZeroPart p h' O.toSubgroup := (fz_le_of_conj (X := X) G' G (H.imp fun T a s b c => (a s b c).elim fun d x => ⟨d⁻¹, fun u' => let ⟨_, _, y⟩ := x 1; (y u').imp fun v' f => ⟨f.1, fun u => (x u).imp fun v g =>
    ⟨g.1, fun o => by rw [e2_u (X := X) g.2 f.1 o.symm]; group⟩⟩⟩) O).antisymm (fz_le_of_conj (X := X) G G' H O)
  exact (SurfaceActionLimitTower.GeometricIsomorphismCriterion.l_head.1 p Ω Y.Q Y.g Y.a Y.b M M' h h' Y.odd Y.sf G G').1 e
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
