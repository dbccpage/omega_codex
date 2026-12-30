import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Analyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Orbits.TranslationBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (EventuallyMatrixRelation SenExponentialRelation isBasePointData exp_conj_mul_eq_mul_exp map_smul_bc_mul nv_preimage_coe_iff)
section
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] (r : Γ →* padicAbsGaloisGroup p) (B : Subgroup Γ) (In : Γ → Prop)
variable {X : Fr p} {E : Type} [Group E] [TopologicalSpace E] (pr : E →* X.E) (π : E →* Γ) (rb : X.E →* padicAbsGaloisGroup p)
structure isFrameBelow₂ : Prop extends isBasePointData r B In where
  c1 : Continuous pr
  c2 : Continuous π
  c3 : Continuous rb
  sj : Function.Surjective pr
  op : IsOpenMap π
  cm : ∀ e, rb (pr e) = r (π e)
  chi : ∀ x, X.χ x = padicCyclotomicChar (rb x)
  geo : ∀ x ∈ X.G, rb x = 1
  inj : ∀ x, X.κ x = 1 → rb x = 1 → x = 1
  ine : ∀ e, In (π e) → ∃ q, X.κ (pr e) = X.κ (X.j q)
variable {n : Type} [Fintype n] [DecidableEq n]
variable {ρ : X.E →* Matrix n n ℚ_[p]}
theorem exists_openNormal_bounded_commute (h : IsVirtuallyOuterRep ρ) : ∃ U : OpenNormalSubgroup X.E, ∀ x ∈ U, (∀ i j, ‖ρ x i j‖ ≤ 1) ∧ (∀ q, X.κ x = X.κ (X.j q) → ρ x = 1) ∧ ∀ q, Commute (ρ (X.j q)) (ρ x) := by
  have f : (Set.range (ρ ∘ X.j)).Finite := IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).2 fun q => by
    have : Tendsto (q⁻¹ * ·) (nhds q) (nhds 1) := (continuous_const_mul q⁻¹).tendsto' _ _ (by simp)
    filter_upwards [this h.2.2] with y m
    have m : ρ (X.j (q⁻¹ * y)) = 1 := m
    simpa [← map_mul] using congrArg (ρ (X.j q) * ·) m)
  obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ρ ⁻¹' ((Set.range (ρ ∘ X.j) \ {1})ᶜ ∩ ⋂ i, ⋂ j, {A | A i j ∈ Metric.closedBall 0 1}))
    ((((f.subset Set.sdiff_subset).isClosed.isOpen_compl).inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (continuous_id.matrix_elem i j))).preimage h.1) (by
      simp only [Set.mem_preimage, map_one, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨by simp, fun i j => by by_cases e : i = j <;> simp [one_apply, e]⟩)
  have a : ∀ x ∈ U, ∀ q, X.κ x = X.κ (X.j q) → ρ x = 1 := fun x m q e => by
    have : ρ ((X.j q)⁻¹ * x) = 1 := h.2.1 (show X.κ _ = 1 by simp [e])
    by_contra o
    exact (k m).1 ⟨⟨q, by simpa [← map_mul] using (congrArg (ρ (X.j q) * ·) this).symm⟩, o⟩
  refine ⟨U, fun x m => ⟨fun i j => by simpa using Set.mem_iInter₂.1 (k m).2 i j, a x m, fun q => ?_⟩⟩
  obtain ⟨q', w⟩ := X.inn.1.conj_mem _ ⟨q, rfl⟩ x
  have := a (x * (X.j q * x⁻¹ * (X.j q)⁻¹)) (mul_mem m (U.isNormal'.conj_mem _ (inv_mem m) _)) (q' * q⁻¹) (by rw [map_mul X.j, w, map_inv]; simp [mul_assoc])
  simpa [← map_mul, mul_assoc, Commute, SemiconjBy] using (congrArg (· * ρ (X.j q * x)) this).symm
theorem proP_of_compact_faithful_action {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] (i : K →* X.E) (c : Continuous i) (h : ∀ e, X.κ (i e) = 1 → e = 1) : ProP p K := fun N o n => by
  have : Nonempty (OpenNormalSubgroup X.Q) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  obtain ⟨M, m⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (o.isClosed_compl.isCompact) (fun M : OpenNormalSubgroup X.Q => ⋂ x, {e | x⁻¹ * X.κ (i e) x ∈ M})
    (fun M => isClosed_iInter fun x => M.isClosed.preimage (continuous_const.mul (X.con.2.2.comp (c.prodMk continuous_const))))
    (Set.eq_empty_of_forall_notMem fun e ⟨a, b⟩ => a (h e (MulEquiv.ext fun x => by
      by_contra k
      obtain ⟨M, m⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {x⁻¹ * X.κ (i e) x}ᶜ) isOpen_compl_singleton fun l => k (inv_mul_eq_one.1 (Eq.symm l)).symm
      exact m (Set.mem_iInter₂.1 b M x) rfl) ▸ one_mem N))
    fun M M' => ⟨M ⊓ M', Set.iInter_mono fun _ _ a => a.1, Set.iInter_mono fun _ _ a => a.2⟩
  have := N.quotient_finite_of_isOpen o
  refine IsPGroup.iff_card.1 (show IsPGroup p (K ⧸ N) from QuotientGroup.mk_surjective.forall.2 fun e => (exists_pow_action_trivial_mod an_holds₄ M (i e)).imp fun k a => (QuotientGroup.eq_one_iff (e ^ p ^ k)).2 ?_)
  by_contra b
  exact m.le ⟨b, Set.mem_iInter.2 fun x => by simpa only [Set.mem_ofPred, map_pow i] using a x⟩
variable {r B In pr π rb} [IsTopologicalGroup E] [CompactSpace E] (D : isFrameBelow₂ r B In pr π rb)
include D
theorem eval_eq_of_isHiggsFieldIndependent₂ (h : IsVirtuallyOuterRep ρ) : ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
    EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ g Ξ, EventuallyMatrixRelation {e | g⁻¹ * π e * g ∈ B} (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Ξ) →
    ∀ Φ, IsHiggsFieldIndependent (Set.range (ρ ∘ X.j)) Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2 := by
  obtain ⟨U, k⟩ := exists_openNormal_bounded_commute h
  have o : IsOpen (U.toSubgroup.comap pr : Set E) := U.isOpen.preimage D.c1
  have : CompactSpace (U.toSubgroup.comap pr) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  obtain ⟨Θ, a, b, c⟩ := D.fp (U.toSubgroup.comap pr) n (π.comp (Subgroup.subtype _)) (ρ.comp (pr.comp (Subgroup.subtype _))) (D.c2.comp continuous_subtype_val)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact D.op _ o) (h.1.comp (D.c1.comp continuous_subtype_val)) (fun e => (k _ e.2).1)
    fun e m => (D.ine e m).elim (k _ e.2).2.1
  exact ⟨Θ, (nv_preimage_coe_iff _ o _ _ _ _).1 a, fun w P e => (nv_preimage_coe_iff _ o _ _ _ _).1 (b w P e), fun g Ξ e Φ l => c g Ξ ((nv_preimage_coe_iff _ o _ _ _ _).2 e) Φ
    fun T θ u v => l T θ u (by rintro _ ⟨q, rfl⟩; exact v _ fun e => (k _ e.2).2.2 q)⟩
omit [IsTopologicalGroup E] in
theorem exists_open_inertia_continuous_section : ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B := by
  let E' := (B.comap π).map pr ⊓ (padicInertiaSubgroup p).comap rb
  have : CompactSpace E' := isCompact_iff_compactSpace.1 (((D.cl.preimage D.c2).isCompact.image D.c1).inter_right ((padicInertiaSubgroup_closed p).preimage D.c3))
  let f : E' →* padicInertiaSubgroup p := (rb.comp E'.subtype).codRestrict _ fun x => x.2.2
  have o : IsOpen (f.range : Set (padicInertiaSubgroup p)) := Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
    filter_upwards [continuous_subtype_val.tendsto' (1 : padicInertiaSubgroup p) 1 rfl (D.nb _ (D.op.isOpen_range.mem_nhds ⟨1, map_one π⟩))]
    rintro t ⟨_, ⟨e, rfl⟩, a, b⟩
    exact ⟨⟨pr e, ⟨e, a, rfl⟩, show rb _ ∈ _ by rw [D.cm, b]; exact t.2⟩, Subtype.ext ((D.cm e).trans b)⟩)
  have cf : Continuous f.rangeRestrict := ((D.c3.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have : CompactSpace f.rangeRestrict.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage cf).isCompact
  obtain ⟨s, a, b⟩ := InertiaProjectiveLifting.inertiaProjectiveProP_holds p f.range E' f.rangeRestrict o cf f.rangeRestrict_surjective (proP_of_compact_faithful_action (E'.subtype.comp (Subgroup.subtype _)) (continuous_subtype_val.comp continuous_subtype_val)
    fun e k => Subtype.ext (Subtype.ext (D.inj _ k (congrArg (·.1.1) e.2))))
  exact ⟨_, E'.subtype.comp s, o, continuous_subtype_val.comp a, fun t => ⟨congrArg (·.1.1) (b t), (s t).2.1.imp fun e k => k.symm⟩⟩
omit [CompactSpace E] [IsTopologicalGroup E] in
theorem isSenOperator_comp_section₂ (h : IsVirtuallyOuterRep ρ) {H : Subgroup (padicInertiaSubgroup p)} {s : H →* X.E} (c : Continuous s) (hs : ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) {Θ}
    (v : EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Θ)) : IsSenOperator (ρ.comp s) Θ := by
  obtain ⟨U, k⟩ := exists_openNormal_bounded_commute h
  obtain ⟨P, v⟩ := v
  have u : (U : Set X.E) ∈ nhds 1 := U.isOpen.mem_nhds (one_mem _)
  have := D.op.image_mem_nhds (v.and (D.c1.tendsto' 1 1 (map_one _) u))
  rw [map_one] at this
  refine ⟨P, ?_⟩
  filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).tendsto' (1 : H) 1 rfl (D.nb _ this), c.tendsto' 1 1 (map_one _) u]
  rintro t ⟨_, ⟨e', ⟨a1, a2⟩, rfl⟩, a3, a4⟩ m
  obtain ⟨b1, e, b2, b3⟩ := hs t
  have a4 : r (π e') = t.1.1 := a4
  obtain ⟨q, w⟩ := D.ine (e'⁻¹ * e) (D.bi _ (by simpa using mul_mem (inv_mem a3) b3) (by simp [a4, ← D.cm e, b2, b1]))
  have z := (k _ (by simpa [b2] using mul_mem (inv_mem a2) m)).2.1 q w
  have z : ρ (s t) = ρ (pr e') := by simpa [← map_mul, b2] using congrArg (ρ (pr e') * ·) z
  have := a1 a3
  simp only [Function.comp, a4, ← z] at this
  exact this
theorem exists_section_operators_diagonal_weights (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E) (o : IsOpen (H : Set (padicInertiaSubgroup p))) (c : Continuous s) (hs : ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) :
    ∃ Θ, IsInertiaSectionWithSenOperators₂ s Θ ∧ IsRigidFamily₃ Θ ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : X.E →* Matrix n n ℚ_[p]), IsVirtuallyOuterRep ρ →
    ∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ n ρ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) → EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i := by
  obtain ⟨Θ, a, b⟩ := se_holds₂ p H X.odd o
  have x : ∀ t, X.χ (s t) = cH t := fun t => by rw [D.chi, (hs t).1]; rfl
  refine ⟨fun ι _ _ ρ => Θ ι (ρ.comp s), ⟨o, c, x, ⟨fun ρ e => a.1 _ fun t => by rw [← x, ← e]; rfl, fun ι κ _ _ _ _ ρ ρ' u v => ⟨fun A e => (a.2 ι κ _ _ (u.comp c) (v.comp c)).1 A
    (c.tendsto' 1 1 (map_one _) e), fun r e => (a.2 ι κ _ _ (u.comp c) (v.comp c)).2 _ fun t => e _⟩⟩, fun ι _ _ ρ u => ((b ι _ (u.comp c)).1 _).2 rfl⟩, fun ι _ _ ρ Φ h l y m => ?_, fun ι _ _ ρ h => ?_⟩ <;>
    obtain ⟨T, t1, t2, t3⟩ := eval_eq_of_isHiggsFieldIndependent₂ D h <;> obtain rfl := ((b ι _ (h.1.comp c)).1 _).1 (isSenOperator_comp_section₂ D h c hs t1)
  · obtain ⟨e, rfl⟩ := D.sj y
    refine t3 (π e) _ ?_ Φ l
    obtain ⟨P, t1⟩ := t1
    let u : GL ι ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ).toHomUnits (pr e)
    refine ⟨u * P, ?_⟩
    filter_upwards [Continuous.tendsto' (f := fun y => e⁻¹ * y * e) (by fun_prop) 1 1 (by simp) t1] with y k k' l l1 l2
    have r1 : r (π (e⁻¹ * y * e)) = r (π y) := by simp [← D.cm e, D.geo _ m]
    have := k (by simpa using k') l l1
    simp only [Function.comp, r1] at this l2 ⊢
    have f := exp_conj_mul_eq_mul_exp u (zC p l • Θ ι (ρ.comp s))
    rw [mul_smul_comm, smul_mul_assoc] at f
    rw [Units.val_mul, ← mul_assoc]
    erw [f, map_smul_bc_mul]
    rw [mul_assoc, ← this l2, ← mul_assoc, ← mul_assoc]
    congr 1
    change _ = bc (ρ (pr e)) * _
    simp [bc, ← Matrix.map_mul, ← map_mul, mul_assoc]
  · exact t2
end
theorem genusZero_PT_holds : SectionOperators := fun _ _ _ _ _ _ _ _ _ _ _ r B In pr π rb ⟨a, b, c, d, e, f, g, h, i, j, _, k⟩ =>
  have D : isFrameBelow₂ r B In pr π rb := ⟨a, b, c, d, e, f, g, h, fun _ m => i m, j, k⟩
  ⟨exists_open_inertia_continuous_section D, exists_section_operators_diagonal_weights D⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
