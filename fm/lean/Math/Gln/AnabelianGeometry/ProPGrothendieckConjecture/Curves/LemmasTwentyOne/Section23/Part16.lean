import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.U.W
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {V V' : ValuationSubring T.KK} {d d' : Y.Q} {a b : T.KK}
theorem w2_mv : T.af d a ∈ mv T d V ↔ a ∈ V := by simp [mv]
theorem mem_translate_iff : a ∈ mv T d V ↔ T.af d⁻¹ a ∈ V := by rw [map_inv]; rfl
theorem translate_mul_eq_translate_translate : mv T (d * d') V = mv T d (mv T d' V) := SetLike.ext fun _ => by simp only [mem_translate_iff, mul_inv_rev, map_mul]; rfl
theorem w2_m1 : mv T 1 V = V := SetLike.ext fun _ => by rw [mem_translate_iff, inv_one, map_one]; rfl
theorem translate_isPlace (h : IsPlaceTrivialOnConstants (Qb p) V) (d : Y.Q) : IsPlaceTrivialOnConstants (Qb p) (mv T d V) :=
  place_of_ne_top_of_isAlgClosed (fun e => h.1 (top_unique fun _ _ => (w2_mv (d := d)).1 (e ▸ trivial))) fun c => T.lin.1 d c ▸ w2_mv.2 (place_algebraMap_mem h c)
theorem w2_lt {c : Qb p} : (mv T d V).valuation (T.af d a - algebraMap _ _ c) < 1 ↔ V.valuation (a - algebraMap _ _ c) < 1 := by
  conv_lhs => rw [← T.lin.1 d c, ← map_sub]
  simp only [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, w2_mv, map_eq_zero]
theorem w2_tr (U : OpenSubgroup Y.Q) (h : ∀ a ∈ fx (Qb p) T.af U, a ∈ V ↔ a ∈ V') : PlaceRelationOverLayer T U V V' := by
  have := tower_isGalois_fixedField_top T
  obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := extendScalars (tower_fixedField_top_le T U)) V V' (SetLike.ext fun z => h z.1 z.2)
  obtain ⟨d, m, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 U.toSubgroup U.isClosed g.toRingEquiv fun z o => g.commutes ⟨z, (tower_mem_fixedField_iff T _ z).2 o⟩
  exact ⟨d, m, SetLike.ext ((T.af d).surjective.forall.2 fun z => by rw [w2_mv, e]; exact (hg z).symm)⟩
theorem w2_st {t t'} (ab : IsUnramifiedClassBasis T t t') {U : Subgroup Y.Q} (le : t.ker ⊓ t'.ker ≤ U) (h : IsPlaceTrivialOnConstants (Qb p) V) : PlaceRelationOverLayer T U V (mv T d V) ↔ d ∈ U := by
  refine ⟨fun ⟨u, m, e⟩ => (U.mul_mem_cancel_left (inv_mem m)).1 (le (ab.2.2.2.2.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨V, h, ?_⟩)))), fun m => ⟨d, m, rfl⟩⟩
  rw [translate_mul_eq_translate_translate, ← e, ← translate_mul_eq_translate_translate, inv_mul_cancel, w2_m1]
variable {e : El T} {K : Subgroup Y.Q} (ok : e.EllipticSubgroupCondition K) {U : OpenSubgroup Y.Q} (le : K ≤ U)
variable (e) in
abbrev isMovingPointOfModel (U : Subgroup Y.Q) (a b : T.KK) : Prop := w2S e.D (algebraMap _ _ (e.f U).b) (algebraMap _ _ (e.f U).c) (algebraMap _ _ (e.f U).d) a b
include ok
theorem w2_mp {U} (s : isMovingPointOfModel e U a b) (d : Y.Q) : isMovingPointOfModel e U (T.af d a) (T.af d b) :=
  ⟨by simpa only [map_add, map_mul, map_pow, T.lin.1 d] using congrArg (T.af d) s.eq, by rw [ok.2.1, s.dx, map_mul, map_ofNat],
    by simp only [ok.2.1, s.dy, map_add, map_mul, map_pow, map_ofNat, T.lin.1 d]⟩
include le
theorem coordinates_mem_fixed : e.x U ∈ fx (Qb p) T.af U ∧ e.y U ∈ fx (Qb p) T.af U :=
  ⟨(ok.2.2 U le).1.le (subset_adjoin _ _ (.inl rfl)), (ok.2.2 U le).1.le (subset_adjoin _ _ (.inr rfl))⟩
theorem conjugate_origin_iff_notMem (h : IsPlaceTrivialOnConstants (Qb p) V) : PlaceRelationOverLayer T U e.O V ↔ e.x U ∉ V := by
  refine ⟨?_, fun n => by_contra fun o => n (mem_place_of_valuation_sub_lt_one₃ h ((ok.2.2 U le).2.2.2.2.2 V h o).1)⟩
  rintro ⟨d, m, rfl⟩
  rw [← (tower_mem_fixedField_iff T _ _).1 (coordinates_mem_fixed ok le).1 d m, w2_mv]
  exact (ok.2.2 U le).2.2.1
theorem cubic_discr_ne_zero : (e.f U).discr ≠ 0 := fun h => (ok.2.2 U le).2.1.2.1 (by
  rw [← map_zero (algebraMap (Qb p) T.KK), ← h]; simp [Cubic.discr, Cubic.map, map_ofNat])
theorem w2_S : e.y U ≠ 0 ∧ isMovingPointOfModel e U (e.x U) (e.y U) := by
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have q : e.y U ^ 2 = e.x U ^ 3 + algebraMap _ _ (e.f U).b * e.x U ^ 2 + algebraMap _ _ (e.f U).c * e.x U + algebraMap _ _ (e.f U).d := (w2_on.1 (ok.2.2 U le).2.1).2.2
  have n : e.y U ≠ 0 := fun z => (w2_i (ok.2.2 U le).2.2.1).1 (by simpa [z] using (w2_y q ok.1 (ok.2.2 U le).2.2.1).symm)
  have dx : e.D (e.x U) = 2 * e.y U := (mul_div_cancel₀ _ two_ne_zero).symm
  refine ⟨n, q, dx, mul_left_cancel₀ (mul_ne_zero two_ne_zero n) ?_⟩
  have := congrArg e.D q
  simp only [pow_succ, pow_zero, one_mul, Derivation.leibniz, map_add, Derivation.map_algebraMap, dx, smul_eq_mul] at this
  linear_combination this
omit le in
theorem w2_cs (a : T.KK) (h : e.D a = 0) : EllipticElementCondition T a := by
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  obtain ⟨n, s⟩ := w2_S ok (U := ⊤) le_top
  have := w2_alg s.eq (by rw [(ok.2.2 ⊤ le_top).1]; exact (tower_isGalois_fixedField_top T).to_normal.toIsAlgebraic)
  exact w2_ker (s.dx ▸ mul_ne_zero two_ne_zero n) h
theorem w2_ne (c : Qb p) : e.x U - algebraMap _ _ c ≠ 0 := fun z => (ok.2.2 U le).2.2.1 (sub_eq_zero.1 z ▸ place_algebraMap_mem ok.1 c)
theorem w2_T {u w : Qb p} (o : CurveTowers.U.V.LiesOnCubicCurve (e.f U) u w) {φ A} (h : φ = CurveTowers.U.V.ph (e.x U) (e.y U) (algebraMap _ _ u) (algebraMap _ _ w)) (h' : A = φ ^ 2 - e.x U - algebraMap _ _ (u + (e.f U).b)) :
    φ * (e.x U - algebraMap _ _ u) = e.y U + algebraMap _ _ w ∧ e.D φ = e.x U - A ∧ isMovingPointOfModel e U A (-e.y U - φ * (A - e.x U)) ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → (A ∉ V ↔ ¬ PlaceRelationOverLayer T U e.O V ∧ e.u U V = u ∧ e.w U V = w) := by
  have s := (w2_S ok le).2
  have q := (w2_on.1 o).2.2
  have q' := congrArg (algebraMap _ T.KK) q
  simp only [map_add, map_mul, map_pow] at q' h'
  have r : φ * (e.x U - algebraMap _ _ u) = e.y U + algebraMap _ _ w := h ▸ div_mul_cancel₀ _ (w2_ne ok le u)
  subst h'
  refine ⟨r, and_assoc.1 ⟨w2_sub s (w2_ne ok le u) r q' (e.D.map_algebraMap _) (e.D.map_algebraMap _) (e.D.map_algebraMap _), fun V v => ?_⟩⟩
  by_cases c : PlaceRelationOverLayer T U e.O V
  · simpa [c] using w2_reg ((conjugate_origin_iff_notMem ok le v).1 c) r s.eq q' (place_algebraMap_mem v _) (place_algebraMap_mem v _) (place_algebraMap_mem v _) (place_algebraMap_mem v _)
  obtain ⟨l, l'⟩ := (ok.2.2 U le).2.2.2.2.2 V v c
  obtain ⟨a1, a2⟩ := w2_pole s.eq (cubic_deriv_ne_zero_of_discr_ne_zero o.1 o.2.1) q (w2_ne ok le u) r v l l'
  rw [a2, a1, and_iff_right c]
theorem w2_pt (h : IsPlaceTrivialOnConstants (Qb p) V) (c : ¬ PlaceRelationOverLayer T U e.O V) : CurveTowers.U.V.LiesOnCubicCurve (e.f U) (e.u U V) (e.w U V) :=
  w2_on.2 ⟨rfl, cubic_discr_ne_zero ok le, w2_val (w2_S ok le).2.eq h ((ok.2.2 U le).2.2.2.2.2 V h c).1 ((ok.2.2 U le).2.2.2.2.2 V h c).2⟩
theorem w2_A (h : IsPlaceTrivialOnConstants (Qb p) V) : ∃ A B, isMovingPointOfModel e U A B ∧ A ∉ V ∧ e.D (e.φ U V) = e.x U - A := by
  by_cases c : PlaceRelationOverLayer T U e.O V
  · exact ⟨_, _, (w2_S ok le).2, (conjugate_origin_iff_notMem ok le h).1 c, by simp [El.φ, c]⟩
  obtain ⟨-, a, s, b⟩ := w2_T ok le (w2_pt ok le h c) (if_neg c : e.φ U V = _) rfl
  exact ⟨_, _, s, (b V h).2 ⟨c, rfl, rfl⟩, a⟩
omit ok le in
theorem w2_holds : W2 := by
  intro p _ Y T t t' e ab ok U le
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have s := (w2_S ok le).2
  have nd := cubic_deriv_ne_zero_of_discr_ne_zero rfl (cubic_discr_ne_zero ok le)
  have vl := (ok.2.2 U le).2.2.2.2.2
  have x0 := (ok.2.2 U le).2.2.1
  refine ⟨fun u w => ⟨fun o => ?_, ?_⟩, fun V V' v v' c c' => ⟨?_, fun ⟨a1, a2⟩ => ?_⟩, fun d => ⟨fun V v => ⟨w2_st ab le v, w2_cs ok _ ?_⟩, ?_⟩⟩
  · obtain ⟨-, -, r, b⟩ := w2_T ok le o rfl rfl
    by_contra! n
    obtain ⟨z, q⟩ := p1_con fun W v => by_contra fun m => n W v ((b W v).1 m).1 ((b W v).1 m).2.1 ((b W v).1 m).2.2
    rw [q] at r
    obtain ⟨r1, r2, r3⟩ := r
    rw [Derivation.map_algebraMap, eq_comm, mul_eq_zero, or_iff_right two_ne_zero] at r2
    rw [r2] at r1 r3
    refine nd z ((algebraMap _ T.KK).injective ?_) ((algebraMap _ T.KK).injective ?_) <;> simp only [map_add, map_mul, map_pow, map_ofNat, map_zero]
    exacts [by linear_combination -r1, r3.symm.trans (map_zero _)]
  · rintro ⟨V, v, c, rfl, rfl⟩
    exact w2_pt ok le v c
  · rintro ⟨d, m, rfl⟩
    exact ⟨place_residue_unique v (vl V v c).1 ((w2_lt (d := d)).1 (by rw [(tower_mem_fixedField_iff T _ _).1 (coordinates_mem_fixed ok le).1 d m]; exact (vl _ v' c').1)), place_residue_unique v (vl V v c).2 ((w2_lt (d := d)).1 (by rw [(tower_mem_fixedField_iff T _ _).1 (coordinates_mem_fixed ok le).2 d m]; exact (vl _ v' c').2))⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ, φ = _ := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = _ := ⟨_, rfl⟩
    obtain ⟨r, -, q, b⟩ := w2_T ok le (w2_pt ok le v c) hφ hA
    have n := (b V v).2 ⟨c, rfl, rfl⟩
    refine w2_tr U fun a m => w2_same q.eq (adjoin_le_iff.2 ?_ ((ok.2.2 U le).1.ge m)) v v' n ((b V' v').2 ⟨c', a1.symm, a2.symm⟩)
    generalize hB : -e.y U - φ * (A - e.x U) = B
    have m1 := subset_adjoin (Qb p) {A, B} (.inl rfl)
    have m2 := subset_adjoin (Qb p) {A, B} (.inr rfl)
    have k := (adjoin (Qb p) {A, B}).algebraMap_mem
    have m3 : φ ∈ adjoin (Qb p) {A, B} := by
      convert div_mem (sub_mem (k (e.w U V)) m2) (sub_mem m1 (k (e.u U V))) using 1
      rw [eq_div_iff (sub_ne_zero.2 fun z : A = algebraMap _ _ (e.u U V) => n (z ▸ place_algebraMap_mem v _))]
      linear_combination r - hB
    have m4 : e.x U ∈ adjoin (Qb p) {A, B} := by
      convert sub_mem (sub_mem (pow_mem m3 2) m1) (k (e.u U V + (e.f U).b)) using 1
      linear_combination hA
    rintro _ (rfl | rfl)
    · exact m4
    exact Set.mem_of_eq_of_mem (by linear_combination -hB) (sub_mem (neg_mem m2) (mul_mem m3 (sub_mem m1 m4)))
  · obtain ⟨A, B, a1, a2, a3⟩ := w2_A ok le v
    obtain ⟨A', B', b1, b2, b3⟩ := w2_A ok le (translate_isPlace v d)
    obtain ⟨A'', B'', c1, c2, c3⟩ := w2_A ok le (translate_isPlace ok.1 d)
    rw [map_add, map_sub, ok.2.1, a3, b3, c3, map_sub, (point_eq_of_common_pole (w2_cs ok) (w2_mp ok a1 d) b1 (translate_isPlace v d) (mt w2_mv.1 a2) b2).1, (point_eq_of_common_pole (w2_cs ok) (w2_mp ok s d) c1 (translate_isPlace ok.1 d) (mt w2_mv.1 x0) c2).1]
    ring
  rintro n _ rfl
  have v := translate_isPlace ok.1 d
  have c := mt (w2_st ab le ok.1).1 n
  have o := w2_pt ok le v c
  obtain ⟨r, -, q, b⟩ := w2_T ok le o (φ := e.φ U (mv T d e.O)) (if_neg c) rfl
  obtain ⟨a1, a2⟩ := point_eq_of_common_pole (w2_cs ok) (w2_mp ok s d) q v (mt w2_mv.1 x0) ((b _ v).2 ⟨c, rfl, rfl⟩)
  rw [← a1] at a2
  refine and_assoc.1 ⟨?_, a1, a2⟩
  obtain ⟨l, l'⟩ := vl _ (translate_isPlace ok.1 d⁻¹) (mt (w2_st ab le ok.1).1 (mt inv_mem_iff.1 n))
  rw [← w2_lt (d := d), ← translate_mul_eq_translate_translate, mul_inv_cancel, w2_m1] at l l'
  obtain ⟨b1, b2⟩ := w2_pole (φ := -e.φ U (mv T d e.O)) (w2_mp ok s d).eq nd ((neg_sq _).trans (w2_on.1 o).2.2) (fun z => x0 (w2_mv.1 (sub_eq_zero.1 z ▸ place_algebraMap_mem v _)))
    (by rw [map_neg]; linear_combination -a2 - r) ok.1 l l'
  refine b1.1 fun m => x0 ?_
  convert b2.2 m using 1
  rw [a1, map_add]; ring
end ProPGrothendieck.CurveTowers.U
