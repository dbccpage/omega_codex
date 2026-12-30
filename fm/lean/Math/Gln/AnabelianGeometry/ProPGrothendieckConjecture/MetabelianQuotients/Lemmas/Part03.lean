import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {p : ℕ} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem Dr_le_comap_closure_commutator (i : Ge L →* Q) (hc : Continuous i) (hn : MaxProPUnramifiedKernel L ∅ p ≤ i.ker) {N : Subgroup (Ge L)} {H : Subgroup Q} (h : N ≤ H.comap i) :
    ClosedCommutatorInCompleteCurve p N ≤ ⁅H, H⁆.topologicalClosure.comap i :=
  Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.commutator_le.2 fun a ha b hb => Subgroup.le_topologicalClosure _ (by
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (h ha) (h hb))) (hn.trans (Subgroup.ker_le_comap _ _)))
    ((Subgroup.isClosed_topologicalClosure _).preimage hc)
end

theorem exists_proP_group_surface_or_comm (p : ℕ) [Fact p.Prime] {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]
    [IsAlgClosed Ω] (hA : Algebra.IsAlgebraic M Ω) (hι : Nonempty (k →+* Qb p)) {n : ℕ} (hG : IsFunctionFieldOfGenus k M n) :
    ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (a b : Fin n → Q) (π : (Ω ≃ₐ[M] Ω) →* Q),
      CurveSurfaceGroup.Grp p (∅ : Finset (Place k M)) π ∧ (IsProPSurfaceGroup p a b ∨ ∀ u v : Q, u * v = v * u) := by
  obtain ⟨_, _, _, rfl⟩ := hG
  have : IsAlgClosure M Ω := ⟨inferInstance, hA⟩
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π, hπ⟩, hP⟩ := CurveSurfaceGroup.curveGroupExists_holds p k M Ω ∅
  obtain ⟨a, b, x, hab⟩ := pk p k M Ω Q π ∅ hι hπ
  refine ⟨Q, _, _, ‹_›, ‹_›, a, b, π, hπ, ?_⟩
  by_cases h2 : 2 ≤ FunctionFieldAdelesRiemannRoch.gen k M
  · exact .inl (isProPSurfaceGroup_of_presentation_no_punctures (x := x) h2 hab)
  by_cases h0 : FunctionFieldAdelesRiemannRoch.gen k M = 0
  · exact .inr (comm_of_genus_zero_of_punctures_le_two (hP Q π hπ).1 hab h0 (by simp))
  · exact .inr (comm_of_genus_le_one_of_punctures_trivial (hP Q π hπ).1 hab (by omega) fun c => c.elim0)

theorem exists_surface_group_maxProPUnramified_quotient (p : ℕ) [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {L : IntermediateField K Ω} (cv : Cv L ∅)
    (ab : ∃ x y : Ge L, x * y * x⁻¹ * y⁻¹ ∉ MaxProPUnramifiedKernel L ∅ p) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) :
    ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (g : ℕ) (a b : Fin g → Q)
      (i : Ge L →* Q), IsProPSurfaceGroup p a b ∧ IsStableUnramifiedProPQuotient L ∅ p i ∧ i.ker = MaxProPUnramifiedKernel L ∅ p := by
  obtain ⟨⟨n, hn⟩, hA, -, -, ψ, S, -, hψ, -, hS0, hN⟩ := geometricGroup_comparison p K Ω L ∅ cv
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => (hS0 V).1 hV
  obtain ⟨Q, _, _, _, _, a, b, π, hπ, hab⟩ := exists_proP_group_surface_or_comm p hA hι hn
  let i : Ge L →* Q := π.comp ψ.symm.toMonoidHom
  have hi : i.ker = MaxProPUnramifiedKernel L ∅ p := Subgroup.ext fun s => by
    refine (hπ.2.2 (ψ.symm s)).trans ((hN _).symm.trans ?_)
    rw [ψ.apply_symm_apply]
  refine ⟨Q, _, _, ‹_›, ‹_›, _, a, b, i, hab.resolve_right fun e => ?_,
    ⟨hπ.1.comp hψ, hπ.2.1.comp ψ.symm.surjective, hi.ge, hi ▸ (prp_holds p K Ω L ∅ cv).1⟩, hi⟩
  obtain ⟨u, v, huv⟩ := ab
  refine huv (hi.le ?_)
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, e (i u) (i v)]
  group

theorem sourceTargetTowersExist_holds : SourceTargetTowersExist := by
  intro p _ K Ω E _ _ _ _ _ L L' C _ _ _ _ N φ j _ _ p2 cv cv' ab jc js jk φc φs φn cmp hι
  obtain ⟨_, -, -, -, hU⟩ := restrictionToConstantsOpenSurjective_holds K Ω L C cv
  obtain ⟨_, cl, -⟩ := restrictionToConstantsOpenSurjective_holds K Ω L' ∅ cv'
  have : CompactSpace (Ge L') := isCompact_iff_compactSpace.1 cl.isCompact
  have jn : ∀ s : Ge L', j s.1 = 1 ↔ s ∈ ClosedCommutatorInCompleteCurve p (ClosedCommutatorInCompleteCurve p N) := fun s => by
    rw [← MonoidHom.mem_ker, jk]
    exact Subgroup.mem_map_iff_mem (Ge L').subtype_injective
  have eq : (Ge L').map j = (Ge L).map φ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs⟩ := φs (j t)
      exact ⟨s, (hm_mem s).2 fun x hx => (cmp s t hs x hx).trans ((hm_mem t).1 ht x hx), hs⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨t, ht⟩ := js (φ s)
      exact ⟨t, (hm_mem t).2 fun x hx => (cmp s t ht.symm x hx).symm.trans ((hm_mem s).1 hs x hx), ht⟩
  have q1 := qt_hmH_of_trivial_on_Nu p C φ φc φn
  let h' : Ge L' →* (Ge L).map φ := (j.comp (Ge L').subtype).codRestrict _ fun s => eq.le ⟨s, s.2, rfl⟩
  have hk : h'.ker = ClosedCommutatorInCompleteCurve p (ClosedCommutatorInCompleteCurve p N) := Subgroup.ext fun s => Subtype.ext_iff.trans (jn s)
  have q2 : IsStableUnramifiedProPQuotient L' ∅ p h' := ⟨(jc.comp continuous_subtype_val).subtype_mk _, fun d => by
      obtain ⟨t, ht, e⟩ := eq.ge d.2
      exact ⟨⟨t, ht⟩, Subtype.ext e⟩, (le_sup_right.trans (Subgroup.le_topologicalClosure _)).trans hk.ge, by
    rw [hk, ← jk]
    infer_instance⟩
  obtain ⟨_, _, -⟩ := (prp_holds p K Ω L C cv).2 _ _ q1
  obtain ⟨⟨T, e, r⟩, r1⟩ := rep_holds_curveGroupHom p K Ω L C cv _ _ q1
  obtain ⟨⟨T', e', r'⟩, r2⟩ := rep_holds_curveGroupHom p K Ω L' ∅ cv' _ _ q2
  have R' : hmR j _ T' e' := ⟨fun x => (r'.1 x).trans ⟨fun a s hs h1 => a ⟨s, hs⟩ (Subtype.ext h1),
    fun a s hs => a s s.2 (congrArg Subtype.val hs)⟩, fun s hs d hd z => (Subtype.ext hd : h' ⟨s, hs⟩ = d) ▸ r'.2 _ z, fun d => eq.ge d.2⟩
  refine ⟨eq, ‹_›, ‹_›, T, e, T', e', isFieldOfKernel_of_represents_tower r, R', tower_stable_of_small_constants_lift p (isFieldOfKernel_of_represents_tower r) R' φc jc js cmp hU, ?_, (r1 T e r).1, (r2 T' e' r').1⟩
  obtain ⟨Q, _, _, _, _, g, a, b, i, sf, q3, hi⟩ := exists_surface_group_maxProPUnramified_quotient p cv' ab hι
  obtain ⟨_, _, sg⟩ := surfaceQuotientIsProfinite_holds p K Ω Q L' ∅ g a b i p2 cv' sf q3
  obtain ⟨⟨U, u, ru⟩, -⟩ := rep_holds_curveGroupHom p K Ω L' ∅ cv' _ _ q3
  obtain ⟨q, c1, c2⟩ := hs_via (MonoidHom.id Q) i h' continuous_id q3.1 q2.1 q3.2.1 (hi.le.trans q2.2.2.1)
  have c3 : ∀ s, q (i s) = h' s := fun s => c2 _ s rfl
  obtain ⟨w, hw⟩ := exists_ringHom_factor_of_mem_range u.toRingHom e'.toRingHom fun z => (ru.1 _).2 fun s hs => (r'.1 _).1 ⟨z, rfl⟩ s (q2.2.2.1 (hi.le hs))
  have hw' : ∀ z, u (w z) = e' z := hw
  have ui := u.toRingHom.injective
  refine ⟨Q, _, _, ‹_›, ‹_›, ‹_›, ‹_›, g, _, _, q, U, ⟨w, fun c => ui ((hw _).trans ((e'.commutes c).trans (u.commutes c).symm))⟩, sg,
    (genusOverAlgebraicClosure_holds p K Ω Q L' ∅ g a b i p2 cv' sf q3 hι U u ru).2 hi, c1, fun d => ?_, fun v hv => ?_, fun v z => ?_, fun y => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := q2.2.1 d
    exact ⟨_, c3 s⟩
  · obtain ⟨s, rfl⟩ := q3.2.1 v
    refine Dr_le_comap_closure_commutator i q3.1 hi.ge (Dr_le_comap_closure_commutator i q3.1 hi.ge fun n hn => ?_) (hk.le ((c3 s).symm.trans hv))
    exact ⟨n, ⟨n, hn, rfl⟩, congrArg Subtype.val (c3 n).symm⟩
  · obtain ⟨s, rfl⟩ := q3.2.1 v
    refine ui ((hw' _).trans (Eq.trans ?_ (ru.2 s _).symm))
    rw [c3, r'.2]
    exact congrArg s.1 (hw' z).symm
  · rintro ⟨z, rfl⟩ v hv
    obtain ⟨s, rfl⟩ := q3.2.1 v
    exact ui ((ru.2 s _).trans ((r'.1 _).1 ⟨z, (hw' z).symm⟩ s ((c3 s).symm.trans hv)))
  · obtain ⟨z, hz⟩ := (r'.1 (u y)).2 fun s hs => (ru.2 s y).symm.trans (congrArg u (h _ ((c3 s).trans hs)))
    exact ⟨z, ui ((hw' z).trans hz)⟩
end ProPGrothendieck.MetabelianQuotients
