import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.CompleteCurvesBijective
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CompleteCurvesBijective.DegreeTwoDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CompleteCurvesBijective.ConstantDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.SourceGroup.Conjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part04

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CurvesBelowTowersStatements
section
variable {p : ℕ} [Fact p.Prime] {K Ω P Q : Type} [Field K] [Field Ω] [Algebra K Ω] {L L' : IntermediateField K Ω}
theorem sup_algebraicClosure_eq_restrictScalars : L ⊔ algebraicClosure K Ω = (GeometricFunctionField L).restrictScalars K := by rw [GeometricFunctionField, restrictScalars_adjoin_eq_sup, adjoin_self, sup_comm]
theorem relfinrank_adjoin_sup_eq_finrank (x : GeometricFunctionField L) : (adjoin K {x.1} ⊔ algebraicClosure K Ω).relfinrank (L ⊔ algebraicClosure K Ω) = Module.finrank (algebraicClosure K Ω)⟮x⟯ (GeometricFunctionField L) := by
  rw [← relfinrank_top_right, ← relfinrank_map_map _ _ (GeometricFunctionField L).val, adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, sup_comm, sup_algebraicClosure_eq_restrictScalars,
    ← restrictScalars_adjoin_eq_sup]
  rfl
variable [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Group P] [TopologicalSpace P] {h : ProPGrothendieck.Ge L →* P}
theorem exists_mulEquiv_gk_comp (G : GaloisHomCondition p ∅ h) : ∃ ψ : ProPGrothendieck.Ge (GeometricFunctionField L) ≃* ProPGrothendieck.Ge L, GaloisHomCondition p ∅ (h.comp ψ.toMonoidHom) ∧ ∀ u x, (ψ u).1 x = u.1 x := by
  obtain ⟨M, D, ψ, ⟨a, b, c, d, -⟩, f, e, -⟩ := exists_curve_over_algebraicClosure_nu_iff p G.1
  have := G.1.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  obtain rfl : M = GeometricFunctionField L := IntermediateField.ext fun x => by
    rw [(geometricGroup_comparison p K Ω L ∅ G.1).2.2.1, ψ.surjective.forall]
    refine ⟨fun m u => (e u x).trans (u.1.commutes ⟨x, m⟩), fun m => ?_⟩
    obtain ⟨t, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := M) x).2 fun u => (e ⟨u, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M u⟩ x).symm.trans (m _))
    exact t.2
  refine ⟨ψ, ⟨⟨a, b, c, d, Set.finite_empty⟩, G.2.1.comp f, G.2.2.1.comp ψ.surjective, Subgroup.ext fun u => ?_⟩, e⟩
  rw [mem_nu_iff_map_mem_nu ψ f (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := ψ.toEquiv) f) e (C := ∅) (D := ∅) fun _ _ => Iff.rfl, ← G.2.2.2]
  rfl
omit [Group P] [TopologicalSpace P] in
theorem descent_from_closed_constants {E : P → Q → Prop} {h : ProPGrothendieck.Ge L → P} {h' : ProPGrothendieck.Ge L' → Q} (cv : Cv L ∅) (cv' : Cv L' ∅) {ψ : ProPGrothendieck.Ge (GeometricFunctionField L) ≃* ProPGrothendieck.Ge L} {ψ' : ProPGrothendieck.Ge (GeometricFunctionField L') ≃* ProPGrothendieck.Ge L'}
    (e : ∀ u x, (ψ u).1 x = u.1 x) (e' : ∀ u x, (ψ' u).1 x = u.1 x) (H : UdU E (h ∘ ψ) (h' ∘ ψ'))
    (I : ∀ (a : Ω ≃ₐ[L] Ω) (b : Ω ≃ₐ[L'] Ω), (∀ x, IsAlgebraic K x → a x = b x) → ∀ u v u' v', v.1 = a * u.1 * a⁻¹ → v'.1 = b * u'.1 * b⁻¹ → E (h u) (h' u') → E (h v) (h' v')) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ z : L', θ z = f z) ∧ ∀ (u : ProPGrothendieck.Ge L) (v : ProPGrothendieck.Ge L'), (∀ x, u.1 (θ x) = θ (v.1 x)) → E (h u) (h' v) := by
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero L
  obtain ⟨θ, ⟨m, g⟩, un⟩ := H
  have h1 : ∀ x, IsAlgebraic K x → θ x = x := fun x hx => θ.commutes ⟨x, mem_algebraicClosure_iff.2 hx⟩
  replace g : ∀ (u : ProPGrothendieck.Ge L) (v : ProPGrothendieck.Ge L'), (∀ x, u.1 (θ x) = θ (v.1 x)) → E (h u) (h' v) :=
    ψ.surjective.forall.2 fun u => ψ'.surjective.forall.2 fun v o => g u v fun x => by rw [← e, ← e', o]
  replace un : ∀ η : Ω ≃+* Ω, (∀ x, IsAlgebraic K x → η x = x) → (∀ z ∈ L', η z ∈ GeometricFunctionField L) → (∀ (u : ProPGrothendieck.Ge L) (v : ProPGrothendieck.Ge L'), (∀ x, u.1 (η x) = η (v.1 x)) → E (h u) (h' v)) →
      ∀ z ∈ L', η z = θ z := fun η a b c z n =>
    let η' : Ω ≃ₐ[algebraicClosure K Ω] Ω := .ofRingEquiv (f := η) fun c => a _ (mem_algebraicClosure_iff.1 c.2)
    un η' ⟨fun y o => (adjoin_le_iff.2 b : _ ≤ (GeometricFunctionField L).comap η'.toAlgHom) o, fun u v o => c _ _ fun x => by rw [e, e']; exact o x⟩ z (subset_adjoin _ _ n)
  obtain ⟨f, hf⟩ := exists_algHom_lift_of_forall_mem_range L.val ((θ.restrictScalars K).toAlgHom.comp L'.val) fun z => mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := L) (θ z)).2 fun a => by
    obtain ⟨b, hb⟩ := (restrictionToConstantsOpenSurjective_holds K Ω L' ∅ cv').2.2.2.1 ((a.restrictScalars K).restrictNormal _)
    have ab : ∀ x, IsAlgebraic K x → a x = b x := fun x m => ((hb ⟨x, mem_algebraicClosure_iff.2 m⟩).trans ((a.restrictScalars K).restrictNormal_commutes (algebraicClosure K Ω) _)).symm
    let η := (b.symm.toRingEquiv.trans θ.toRingEquiv).trans a.toRingEquiv
    have q : ∀ x, η x = a (θ (b⁻¹ x)) := fun _ => rfl
    have q' : ∀ z ∈ L', η z = a (θ z) := fun z n => congrArg (fun y => a (θ y)) (b.symm.commutes ⟨z, n⟩)
    rw [← q' z z.2]
    refine un η (fun x n => ?_) (fun y n => q' y n ▸ ?_) (fun u v o => I a b ab ⟨_, (Ge_normal₃ L).conj_mem' _ u.2 a⟩ u ⟨_, (Ge_normal₃ L').conj_mem' _ v.2 b⟩ v (by group) (by group)
      (g _ _ fun x => a.symm_apply_eq.2 ?_)) z z.2
    · rw [q, h1 _ (isAlgebraic_algEquiv_apply _ _ n), ab _ (isAlgebraic_algEquiv_apply _ _ n)]
      exact b.apply_symm_apply x
    · exact map_mem_adjoin_of_fix_generators (S := L) (f := (a : Ω →+* Ω)) (fun c => ⟨⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply _ a (mem_algebraicClosure_iff.1 c.2))⟩, rfl⟩) (fun z n => a.commutes ⟨z, n⟩) _
        (m y (subset_adjoin _ _ n))
    · have := o (b x)
      rwa [q, show b⁻¹ (b x) = x from b.symm_apply_apply x] at this)
  replace hf : ∀ z, (f z : Ω) = θ z := hf
  refine ⟨f, ⟨θ.restrictScalars K, h1, fun z => (hf z).symm, g⟩, ?_⟩
  rintro f' ⟨η, a1, a2, a3⟩
  ext z
  rw [hf, ← a2]
  exact un η.toRingEquiv a1 (fun y n => subset_adjoin _ _ (show η y ∈ L from (a2 ⟨y, n⟩).symm ▸ (f' _).2)) a3 z z.2
omit [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Fact p.Prime] in
theorem action_conj_eq_of_faithful_set (G : GaloisHomCondition p ∅ h) {F G' : Type} {J : Ω → F} (ji : Function.Injective J) {r : G' → ProPGrothendieck.Ge L} (rs : Function.Surjective r) {c : G' → F → F} (hr : ∀ u z, J ((r u).1 z) = c u (J z))
    {Z : Set Ω} (z2 : ∀ z ∈ Z, ∀ u : ProPGrothendieck.Ge L, u.1 z ∈ Z) (z3 : ∀ u v : ProPGrothendieck.Ge L, (∀ z ∈ Z, u.1 z = v.1 z) → h u = h v) {s : Ω ≃ₐ[L] Ω} {s' : F → F} (a : ∀ z ∈ Z, J (s z) = s' (J z))
    {κ : P → P} (b : ∀ u, ∃ v, (∀ x, c v (s' x) = s' (c u x)) ∧ h (r v) = κ (h (r u))) (u v : ProPGrothendieck.Ge L) (e : v.1 = s * u.1 * s⁻¹) : h v = κ (h u) := by
  obtain ⟨u, rfl⟩ := rs u
  obtain ⟨w, b1, b2⟩ := b u
  have k := z3 (r u) ⟨_, (Ge_normal₃ L).conj_mem' _ (r w).2 s⟩ fun z m => s.eq_symm_apply.2 (ji (by
    change _ = J ((r w).1 (s z))
    rw [a _ (z2 z m _), hr, hr, a z m, b1]))
  rw [MonoidHom.eq_iff, G.2.2.2] at k
  obtain ⟨n, n1, n2⟩ := (normal_map_Nu L ∅ p).conj_mem _ ⟨_, k, rfl⟩ s
  rw [← b2, MonoidHom.eq_iff, G.2.2.2]
  suffices q : n = (r w)⁻¹ * v from q ▸ n1
  refine Subtype.ext (n2.trans ?_)
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, e]
  group
end
theorem isomorphismGeometricOverBase_holds : IsomorphismGeometricOverBase := by
  classical
  intro p _ K Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ L L' h h' φ hp sp cv cv' c1 c2 c3 d1 d2 d3 nh g mu ct inj on inv
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have G : GaloisHomCondition p ∅ h := ⟨cv, c1, c2, c3⟩
  have G' : GaloisHomCondition p ∅ h' := ⟨cv', d1, d2, d3⟩
  obtain ⟨i⟩ := (inH.emb p (algebraicClosure K Ω) K sp).1
  obtain ⟨ψ, A, e⟩ := exists_mulEquiv_gk_comp G
  obtain ⟨ψ', A', e'⟩ := exists_mulEquiv_gk_comp G'
  refine descent_from_closed_constants (E := fun x y => ∀ l, Ad' l → φ x l = l.1 y) cv cv' e e' ?_ fun a b ab u v u' v' o o' H l hl => ?_
  swap
  · obtain ⟨κ, -, k⟩ := exists_continuous_mulAut_of_galois G a
    obtain ⟨κ', c, k'⟩ := exists_continuous_mulAut_of_galois G' b
    obtain ⟨γ, hγ⟩ := inv a b κ κ' ab k k'
    obtain ⟨w, d, w1, w2, w3⟩ := hγ (h u)
    have := (additive_apply_isUnipotentPointProduct w2 hl).symm.trans (additive_apply_isUnipotentPointProduct w3 hl)
    rw [add_comm, add_right_inj, w1 l ⟨_, comp_hom_mem_Po (κ := κ'.toMonoidHom) c l⟩ rfl, H _ fun x y => (congrArg l.1 (map_mul κ' x y)).trans (hl _ _)] at this
    rw [k u v o, k' u' v' o', this]
    rfl
  have := A.1.2.2.2.1
  have := A'.1.2.2.2.1
  have d : Algebra.trdeg (algebraicClosure K Ω) Ω = 1 := (trdeg_eq_trdeg_intermediateField (GeometricFunctionField L')).trans A'.1.2.1
  have tr : Algebra.Transcendental (algebraicClosure K Ω) (GeometricFunctionField L') := trdeg_ne_zero_iff.1 (by rw [A'.1.2.1]; exact one_ne_zero)
  obtain ⟨x, hx⟩ := tr.transcendental
  obtain ⟨-, Z, z1, z2, z3⟩ := exists_countable_set_determining_hom G
  obtain ⟨-, Y, y1, y2, y3⟩ := exists_countable_set_determining_hom G'
  obtain ⟨T, hT⟩ := cv.1
  obtain ⟨T', hT'⟩ := cv'.1
  obtain ⟨X, ι, J, hJ, tx, R, fR, hR⟩ := exists_embedding_near_one_descends sp i d (x := x.1) (fun a => hx (isAlgebraic_iff.2 a)) ((z1.union y1).union (T ∪ T').countable_toSet)
  obtain ⟨r, B, rs, hr⟩ := exists_surjective_restriction_gk hJ d tx hp A
  obtain ⟨r', B', rs', hr'⟩ := exists_surjective_restriction_gk hJ d tx hp A'
  refine map_descends_along_constants hJ d tx x.2 rs hr hr' ?_
  obtain ⟨f, ⟨θ, χ, f1, f2, f3⟩, un⟩ := isomorphismGeometricOnHomology_and.1 p X.Ω P Q _ _ _ _ φ _ hp B B' (fun t o => by
    obtain ⟨j, c, -⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι (J.comp (algebraMap (GeometricFunctionField L') Ω)) hJ (adjoin (Qb p) (J '' GeometricFunctionField L')) (by rw [Set.image_eq_range]; rfl) x (AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one A'.1.2.1 x hx) tx
    obtain ⟨y, hy⟩ := exists_finrank_eq_two_of_constant_extension c (fg_top_iff.2 (essFiniteType_iff.2 A'.1.1)) o
    exact nh y (sup_algebraicClosure_eq_restrictScalars.ge y.2) ((relfinrank_adjoin_sup_eq_finrank y).trans hy)) g mu ct inj (fun _ => Iff.rfl) ⟨fR.toFinset ∪ (T ∪ T').image J, fun s' κ κ' m a b => by
    obtain ⟨s, hs⟩ := hR s' (mem_Fx_iff_forall_apply_eq.2 fun z o => m z (Finset.mem_union_left _ (fR.mem_toFinset.2 o)))
    have f : ∀ z ∈ adjoin K ((T ∪ T' : Finset Ω) : Set Ω), s z = z := ringHom_eq_on_adjoin (f := (s : Ω →+* Ω)) (g := .id Ω) s.commutes fun z y =>
      J.injective ((hs z (.inr y)).trans (m _ (Finset.mem_union_right _ (Finset.mem_image_of_mem J y))))
    exact inv (.ofRingEquiv (f := s.toRingEquiv) fun z => f z ((hT.ge.trans (adjoin.mono _ _ _ (by simp))) z.2))
      (.ofRingEquiv (f := s.toRingEquiv) fun z => f z ((hT'.ge.trans (adjoin.mono _ _ _ (by simp))) z.2)) κ κ' (fun _ _ => rfl)
      (action_conj_eq_of_faithful_set G J.injective (ψ.surjective.comp rs) (c := fun u => u.1) (fun u z => (congrArg J (e _ z)).trans (hr u z)) z2 z3 (fun z y => hs z (.inl (.inl y))) a)
      (action_conj_eq_of_faithful_set G' J.injective (ψ'.surjective.comp rs') (c := fun u => u.1) (fun u z => (congrArg J (e' _ z)).trans (hr' u z)) y2 y3 (fun z y => hs z (.inl (.inr y))) b)⟩ on
  refine ⟨θ, ⟨fun z m => (f1 ⟨z, m⟩).symm ▸ (f _).2, fun u v o l hl => (f3 l hl _).trans (congrArg l.1 (f2 u v o))⟩, fun η n z m => ?_⟩
  obtain ⟨ω, -, o1, o2⟩ := complete_curve_map_acts_on_groups B B' η n.1
  have := un ((η.toAlgHom.comp (IntermediateField.val _)).codRestrict (IntermediateField.toSubalgebra _) fun y => n.1 y.1 y.2) ⟨η, ω, fun _ => rfl, o1, fun l hl =>
    B.2.2.1.forall.2 fun u => (o2 u).elim fun v o => (n.2 u v o l hl).trans (congrArg l.1 (o1 u v o).symm)⟩
  rw [f1 ⟨z, m⟩, ← this]
  rfl
end ProPGrothendieck.HyperbolicCurves
