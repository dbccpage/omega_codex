import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.CompleteCurvesSurjective
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CompleteCurvesBijective.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Homomorphisms.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CurvesBelowTowersStatements
theorem surjectionGeometricOverBase_holds : SurjectionGeometricOverBase := by
  classical
  intro p _ K Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ L L' h h' φ hp sp cv cv' c1 c2 c3 d1 d2 d3 nh g mu ct inj inv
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
  obtain ⟨f, ⟨θ, χ, f1, f2, f3⟩, un⟩ := surjectionGeometricOnHomology_and.1 p X.Ω P Q _ _ _ _ φ _ hp B B' (fun t o => by
    obtain ⟨j, c, -⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι (J.comp (algebraMap (GeometricFunctionField L') Ω)) hJ (adjoin (Qb p) (J '' GeometricFunctionField L')) (by rw [Set.image_eq_range]; rfl) x (AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one A'.1.2.1 x hx) tx
    obtain ⟨y, hy⟩ := exists_finrank_eq_two_of_constant_extension c (fg_top_iff.2 (essFiniteType_iff.2 A'.1.1)) o
    exact nh y (sup_algebraicClosure_eq_restrictScalars.ge y.2) ((relfinrank_adjoin_sup_eq_finrank y).trans hy)) g mu ct inj (fun _ => Iff.rfl) ⟨fR.toFinset ∪ (T ∪ T').image J, fun s' κ κ' m a b => by
    obtain ⟨s, hs⟩ := hR s' (mem_Fx_iff_forall_apply_eq.2 fun z o => m z (Finset.mem_union_left _ (fR.mem_toFinset.2 o)))
    have f : ∀ z ∈ adjoin K ((T ∪ T' : Finset Ω) : Set Ω), s z = z := ringHom_eq_on_adjoin (f := (s : Ω →+* Ω)) (g := .id Ω) s.commutes fun z y =>
      J.injective ((hs z (.inr y)).trans (m _ (Finset.mem_union_right _ (Finset.mem_image_of_mem J y))))
    exact inv (.ofRingEquiv (f := s.toRingEquiv) fun z => f z ((hT.ge.trans (adjoin.mono _ _ _ (by simp))) z.2))
      (.ofRingEquiv (f := s.toRingEquiv) fun z => f z ((hT'.ge.trans (adjoin.mono _ _ _ (by simp))) z.2)) κ κ' (fun _ _ => rfl)
      (action_conj_eq_of_faithful_set G J.injective (ψ.surjective.comp rs) (c := fun u => u.1) (fun u z => (congrArg J (e _ z)).trans (hr u z)) z2 z3 (fun z y => hs z (.inl (.inl y))) a)
      (action_conj_eq_of_faithful_set G' J.injective (ψ'.surjective.comp rs') (c := fun u => u.1) (fun u z => (congrArg J (e' _ z)).trans (hr' u z)) y2 y3 (fun z y => hs z (.inl (.inr y))) b)⟩
  refine ⟨θ, ⟨fun z m => (f1 ⟨z, m⟩).symm ▸ (f _).2, fun u v o l hl => (f3 l hl _).trans (congrArg l.1 (f2 u v o))⟩, fun η n z m => ?_⟩
  obtain ⟨ω, -, o1, o2⟩ := complete_curve_map_acts_on_groups B B' η n.1
  have := un ((η.toAlgHom.comp (IntermediateField.val _)).codRestrict (IntermediateField.toSubalgebra _) fun y => n.1 y.1 y.2) ⟨η, ω, fun _ => rfl, o1, fun l hl =>
    B.2.2.1.forall.2 fun u => (o2 u).elim fun v o => (n.2 u v o l hl).trans (congrArg l.1 (o1 u v o).symm)⟩
  rw [f1 ⟨z, m⟩, ← this]
  rfl
end ProPGrothendieck.HyperbolicCurves
