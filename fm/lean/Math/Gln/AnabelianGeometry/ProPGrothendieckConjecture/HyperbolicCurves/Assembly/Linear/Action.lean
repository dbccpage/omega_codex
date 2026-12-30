import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.GenusZeroBijective
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CompleteCurvesBijective.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Linear.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenusZeroBijective.Uniqueness

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.CurvesBelowTowersStatements
section
variable {p : ℕ} [Fact p.Prime] {K Ω P : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)}
theorem cv_empty_of_cv (c : Cv L C) : Cv L ∅ := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, Set.finite_empty⟩
variable [CharZero K] [IsAlgClosed Ω] [Group P] [TopologicalSpace P] {h : ProPGrothendieck.Ge L →* P}
omit [Fact p.Prime] in
theorem exists_continuous_mulAut_of_conj [T2Space P] (G : GaloisHomCondition p C h) (a : Ω ≃ₐ[L] Ω) : ∃ κ : MulAut P, Continuous κ ∧ ∀ u v : ProPGrothendieck.Ge L, v.1 = a * u.1 * a⁻¹ → h v = κ (h u) := by
  have := G.1.2.2.2.1
  have := compactSpace_Ge L
  have := Ge_normal₃ L
  have H : ∀ a : Ω ≃ₐ[L] Ω, ∃ κ : P →* P, Continuous κ ∧ ∀ u v : ProPGrothendieck.Ge L, v.1 = a * u.1 * a⁻¹ → h v = κ (h u) := fun a => by
    let r : ProPGrothendieck.Ge L →* ProPGrothendieck.Ge L := (MulAut.conjNormal a).toMonoidHom
    have h1 : Continuous r := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    have le : h.ker ≤ (h.comp r).ker := fun u hu => by
      obtain ⟨n, n1, n2⟩ := (normal_map_Nu L C p).conj_mem _ ⟨_, G.2.2.2.le hu, rfl⟩ a
      obtain rfl : n = r u := Subtype.ext n2
      exact G.2.2.2.ge n1
    have e := h.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv G.2.2.1) ⟨_, le⟩
    exact ⟨_, (G.2.1.isClosedMap.isQuotientMap G.2.1 G.2.2.1).continuous_iff.2 ((G.2.1.comp h1).congr fun u => (e u).symm), fun u v o => (congrArg h (Subtype.ext o)).trans (e u).symm⟩
  choose κ c e using H
  have i : ∀ a b, b = a⁻¹ → (κ b).comp (κ a) = .id P := fun a b o => MonoidHom.ext (G.2.2.1.forall.2 fun u =>
    (congrArg (κ b) (e a u ⟨_, (Ge_normal₃ L).conj_mem _ u.2 a⟩ rfl).symm).trans (e b _ u (by rw [o]; group)).symm)
  exact ⟨(κ a).toMulEquiv (κ a⁻¹) (i _ _ rfl) (i _ _ (inv_inv a).symm), c a, e a⟩
variable [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
theorem galoisHomCondition_constant_extension (G : GaloisHomCondition p C h) : ∃ (D : _) (ψ : ProPGrothendieck.Ge (GeometricFunctionField L) ≃* ProPGrothendieck.Ge L), GaloisHomCondition p D (h.comp ψ.toMonoidHom) ∧ ∀ u x, (ψ u).1 x = u.1 x := by
  obtain ⟨M, D, ψ, cv, f, e, nu, -⟩ := exists_curve_over_algebraicClosure_nu_iff p G.1
  have := G.1.2.2.2.1
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain rfl : M = GeometricFunctionField L := IntermediateField.ext fun x => by
    rw [(geometricGroup_comparison p K Ω L C G.1).2.2.1, ψ.surjective.forall]
    refine ⟨fun m u => (e u x).trans (u.1.commutes ⟨x, m⟩), fun m => ?_⟩
    obtain ⟨t, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := M) x).2 fun u => (e ⟨u, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M u⟩ x).symm.trans (m _))
    exact t.2
  refine ⟨D, ψ, ⟨cv, G.2.1.comp f, G.2.2.1.comp ψ.surjective, Subgroup.ext fun u => ?_⟩, e⟩
  rw [nu, ← G.2.2.2]
  rfl
omit [CharZero K] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Fact p.Prime] in
theorem map_conj_eq_action_apply (G : GaloisHomCondition p C h) {F G' : Type} {J : Ω → F} (ji : Function.Injective J) {r : G' → ProPGrothendieck.Ge L} (rs : Function.Surjective r) {c : G' → F → F} (hr : ∀ u z, J ((r u).1 z) = c u (J z))
    {Z : Set Ω} (z2 : ∀ z ∈ Z, ∀ u : ProPGrothendieck.Ge L, u.1 z ∈ Z) (z3 : ∀ u v : ProPGrothendieck.Ge L, (∀ z ∈ Z, u.1 z = v.1 z) → h u = h v) {s : Ω ≃ₐ[L] Ω} {s' : F → F} (a : ∀ z ∈ Z, J (s z) = s' (J z))
    {κ : P → P} (b : ∀ u, ∃ v, (∀ x, c v (s' x) = s' (c u x)) ∧ h (r v) = κ (h (r u))) (u v : ProPGrothendieck.Ge L) (e : v.1 = s * u.1 * s⁻¹) : h v = κ (h u) := by
  obtain ⟨u, rfl⟩ := rs u
  obtain ⟨w, b1, b2⟩ := b u
  have k := z3 (r u) ⟨_, (Ge_normal₃ L).conj_mem' _ (r w).2 s⟩ fun z m => s.eq_symm_apply.2 (ji (by
    change _ = J ((r w).1 (s z))
    rw [a _ (z2 z m _), hr, hr, a z m, b1]))
  rw [MonoidHom.eq_iff, G.2.2.2] at k
  obtain ⟨n, n1, n2⟩ := (normal_map_Nu L C p).conj_mem _ ⟨_, k, rfl⟩ s
  rw [← b2, MonoidHom.eq_iff, G.2.2.2]
  suffices q : n = (r w)⁻¹ * v from q ▸ n1
  refine Subtype.ext (n2.trans ?_)
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, e]
  group
end
theorem linearAction_main : InvariantIsoFromUniqueCurveMap := by
  classical
  intro p _ K Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ L L' C C' h h' φ hp sp cv cv' c1 c2 c3 d1 d2 d3 ⟨t₀, nh⟩ g mu ct inj on inv
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have G : GaloisHomCondition p C h := ⟨cv, c1, c2, c3⟩
  have G' : GaloisHomCondition p C' h' := ⟨cv', d1, d2, d3⟩
  obtain ⟨i⟩ := (inH.emb p (algebraicClosure K Ω) K sp).1
  obtain ⟨D, ψ, A, e⟩ := galoisHomCondition_constant_extension G
  obtain ⟨D', ψ', A', e'⟩ := galoisHomCondition_constant_extension G'
  refine descent_from_closed_constants (E := fun x y => ∀ l, Ad' l → φ x l = l.1 y) (cv_empty_of_cv cv) (cv_empty_of_cv cv') e e' ?_ fun a b ab u v u' v' o o' H l hl => ?_
  swap
  · obtain ⟨κ, -, k⟩ := exists_continuous_mulAut_of_conj G a
    obtain ⟨κ', c, k'⟩ := exists_continuous_mulAut_of_conj G' b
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
  obtain ⟨E, r, B, rs, hr, -⟩ := exists_baseChange_curve_surjective_hom hJ d tx groupInvariantUnderConstantChange_holds hp A
  obtain ⟨E', r', B', rs', hr', -⟩ := exists_baseChange_curve_surjective_hom hJ d tx groupInvariantUnderConstantChange_holds hp A'
  refine map_descends_along_constants hJ d tx x.2 rs hr hr' ?_
  have hM : adjoin (Qb p) (J '' GeometricFunctionField L') = (Qb p)⟮J t₀⟯ := by
    rw [sup_algebraicClosure_eq_restrictScalars (L := L')] at nh
    have m0 : t₀ ∈ (GeometricFunctionField L').restrictScalars K := nh.le ((le_sup_left : adjoin K {t₀} ≤ adjoin K {t₀} ⊔ algebraicClosure K Ω) (mem_adjoin_simple_self K t₀))
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_simple_le_iff.2 (subset_adjoin _ _ ⟨t₀, m0, rfl⟩))
    rintro _ ⟨z, m, rfl⟩
    replace m : z ∈ adjoin K {t₀} ⊔ algebraicClosure K Ω := nh.ge (show z ∈ (GeometricFunctionField L').restrictScalars K from m)
    have q : ∀ c : algebraicClosure K Ω, J c ∈ (Qb p)⟮J t₀⟯ := fun c => by
      rw [show J c = algebraMap (Qb p) X.Ω (ι c) from hJ c]
      exact (Qb p)⟮J t₀⟯.algebraMap_mem _
    exact (sup_le (adjoin_simple_le_iff.2 (mem_adjoin_simple_self (Qb p) (J t₀))) (fun c o => q ⟨c, o⟩) :
      adjoin K {t₀} ⊔ algebraicClosure K Ω ≤ ((Qb p)⟮J t₀⟯.toSubfield.comap J).toIntermediateField fun c => q (algebraMap K _ c)) m
  obtain ⟨f, ⟨θ, χ, f1, f2, f3⟩, -⟩ := puncturedLineMapsGeometric_and_examples.1 p X.Ω P Q _ _ _ _ _ _ φ _ hp B B' ⟨_, hM⟩ g mu ct inj on (fun _ => Iff.rfl) ⟨fR.toFinset ∪ (T ∪ T').image J, fun s' κ κ' m a b => by
    obtain ⟨s, hs⟩ := hR s' (mem_Fx_iff_forall_apply_eq.2 fun z o => m z (Finset.mem_union_left _ (fR.mem_toFinset.2 o)))
    have f : ∀ z ∈ adjoin K ((T ∪ T' : Finset Ω) : Set Ω), s z = z := ringHom_eq_on_adjoin (f := (s : Ω →+* Ω)) (g := .id Ω) s.commutes fun z y =>
      J.injective ((hs z (.inr y)).trans (m _ (Finset.mem_union_right _ (Finset.mem_image_of_mem J y))))
    exact inv (.ofRingEquiv (f := s.toRingEquiv) fun z => f z ((hT.ge.trans (adjoin.mono _ _ _ (by simp))) z.2))
      (.ofRingEquiv (f := s.toRingEquiv) fun z => f z ((hT'.ge.trans (adjoin.mono _ _ _ (by simp))) z.2)) κ κ' (fun _ _ => rfl)
      (map_conj_eq_action_apply G J.injective (ψ.surjective.comp rs) (c := fun u => u.1) (fun u z => (congrArg J (e _ z)).trans (hr u z)) z2 z3 (fun z y => hs z (.inl (.inl y))) a)
      (map_conj_eq_action_apply G' J.injective (ψ'.surjective.comp rs') (c := fun u => u.1) (fun u z => (congrArg J (e' _ z)).trans (hr' u z)) y2 y3 (fun z y => hs z (.inl (.inr y))) b)⟩
  obtain ⟨l, li, la⟩ := g
  have k : UdG (fun x y => ∀ l, Ad' l → φ x l = l.1 y) ((h ∘ ψ) ∘ r) ((h' ∘ ψ') ∘ r') θ := ⟨fun z m => (f1 ⟨z, m⟩).symm ▸ (f _).2, fun u v o l hl => (f3 l hl _).trans (congrArg l.1 (f2 u v o))⟩
  exact ⟨θ, k, fun η n => punctured_line_maps_eq_of_agree_on_homs (F := fun u l => φ (h (ψ (r u))) l) hp B.1 B' hM li la k n⟩
end ProPGrothendieck.HyperbolicCurves
