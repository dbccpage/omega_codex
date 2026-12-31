import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.ProPGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TameInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CharacterComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.RootsOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t y : X.Ω} {M M' : IntermediateField (Qb p) X.Ω} {V : X.ValuationRings}
def tripodCoordinates (t : X.Ω) : Set X.Ω := {t, t⁻¹, (t - 1)⁻¹}
def isPlaceOffPunctures (t : X.Ω) (V : X.ValuationRings) : Prop := IsPlaceTrivialOnConstants (Qb p) V ∧ ∀ x ∈ tripodCoordinates t, x ∈ V
def puncturePlaces (M : IntermediateField (Qb p) X.Ω) (t : X.Ω) : Set (ValuationSubring M) := {W | (∀ c, algebraMap (Qb p) M c ∈ W) ∧ ∃ x : M, x.1 ∈ tripodCoordinates t ∧ x ∉ W}
def isProPCoveringSubgroup (t : X.Ω) (U : Subgroup (Ge M)) : Prop := U.Normal ∧ IsOpen (U : Set (Ge M)) ∧ (∃ e, U.index = p ^ e) ∧ ∀ V, isPlaceOffPunctures t V → ∀ s : Ge M, FinitelyGeneratedFields.In V s.1 → s ∈ U
theorem comap_notMem_iff_isPlaceOffPunctures (m : t ∈ M) (v : IsPlaceTrivialOnConstants (Qb p) V) : V.comap (algebraMap M X.Ω) ∉ puncturePlaces M t ↔ isPlaceOffPunctures t V := by
  refine ⟨fun h => ⟨v, fun x hx => by_contra fun n => h ⟨fun c => v.2 _ (isAlgebraic_algebraMap c), ⟨x, ?_⟩, hx, n⟩⟩, fun h ⟨_, x, a, b⟩ => b (h.2 x a)⟩
  rcases hx with rfl | rfl | rfl
  exacts [m, inv_mem m, inv_mem (sub_mem m (one_mem _))]
theorem mem_maxProPUnramifiedKernel_iff_forall_covering (m : t ∈ M) {n : Ge M} : n ∈ MaxProPUnramifiedKernel M (puncturePlaces M t) p ↔ ∀ U, isProPCoveringSubgroup t U → n ∈ U :=
  Subgroup.mem_sInf.trans (forall_congr' fun _ => imp_congr_left (and_congr_right' (and_congr_right' (and_congr_right'
    ⟨fun h V v => h V v.1 ((comap_notMem_iff_isPlaceOffPunctures m v.1).2 v), fun h V v o => h V ((comap_notMem_iff_isPlaceOffPunctures m v).1 o)⟩))))
theorem transcendental_sub_const_and_ne_zero (h : Transcendental (Qb p) t) (a : Qb p) : Transcendental (Qb p) (t - X.c a) ∧ t ≠ 0 :=
  ⟨fun o => h (sub_add_cancel t (X.c a) ▸ o.add (isAlgebraic_algebraMap a)), fun o => h (o ▸ isAlgebraic_zero)⟩
theorem transcendental_sub_one (h : Transcendental (Qb p) t) : Transcendental (Qb p) (t - 1) := by simpa using (transcendental_sub_const_and_ne_zero h 1).1
theorem cv_adjoin_puncturePlaces (hy : Transcendental (Qb p) y) (t : X.Ω) : Cv (Qb p)⟮y⟯ (puncturePlaces _ t) := by
  have := isAlgebraic_adjoin_transcendental hy
  obtain ⟨a, b, c, d, e⟩ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental y hy
  refine ⟨a, b, c, d, ((((Set.toFinite ({t, t⁻¹, (t - 1)⁻¹} : Set X.Ω)).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset (t := {x | x.1 ∈ tripodCoordinates t ∧ x ≠ 0}) fun _ h => h.1).biUnion
    fun x hx => (rationalPointDecomposition_holds _ _ _ ∅ ⊤ ⟨a, b, c, d, e⟩).2.2 x hx.2).subset ?_⟩
  rintro W ⟨w, x, i, o⟩
  exact Set.mem_biUnion (x := x) ⟨i, fun z => o (z ▸ zero_mem _)⟩ ⟨w, fun z => o ((W.valuation_le_one_iff _).1 z.le)⟩
def restrictScalarsAut₂ (u : Ge M) : X.Au := (u.1.restrictScalars (Qb p)).restrictScalars ℚ_[p]
theorem isPlaceOffPunctures_smul (g : X.Au) (h : g t = t) (v : isPlaceOffPunctures t V) : isPlaceOffPunctures t (g • V) := ⟨Pl_Qb_iff_Pl_padic.2 (Pl_smul_valuationSubring (Pl_Qb_iff_Pl_padic.1 v.1) g), fun x hx => by
  have := (apply_mem_smul_valuationSubring_iff (s := g)).2 (v.2 x hx)
  rcases hx with rfl | rfl | rfl <;> simpa [h] using this⟩
theorem inertia_smul_of_intertwines (g : X.Au) {s s' : X.Ω → X.Ω} (e : ∀ x, s' (g x) = g (s x)) (i : FinitelyGeneratedFields.In V s) : FinitelyGeneratedFields.In (g • V) s' := g.surjective.forall.2 fun x hx => by
  rw [e, ← map_sub, valuation_smul_apply_lt_one_iff]
  exact i x (apply_mem_smul_valuationSubring_iff.1 hx)
theorem exists_rootOfUnity_mul_of_map_pow_eq {m : ℕ} (u : Ge M) (h : u.1 (y ^ p ^ m) = y ^ p ^ m) : ∃ c, c ^ p ^ m = 1 ∧ u.1 y = X.c c * y := by
  obtain rfl | z := eq_or_ne y 0
  · exact ⟨1, by simp, by simp⟩
  have b : (u.1 y / y) ^ p ^ m = 1 := by rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ z)]
  obtain ⟨c, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (IsAlgebraic.of_pow (NeZero.pos (p ^ m)) (b ▸ isAlgebraic_one))
  exact ⟨c, X.c.injective (by rw [map_pow, e, b, map_one]), by rw [e, div_mul_cancel₀ _ z]⟩
theorem geometric_fixes_const (u : Ge M) (c : Qb p) : u.1 (X.c c) = X.c c := u.1.commutes (algebraMap (Qb p) M c)
theorem pow_apply_of_eigenvector_const_mul (u : Ge M) {c : Qb p} (h : u.1 y = X.c c * y) (n : ℕ) : (u ^ n).1 y = X.c (c ^ n) * y := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ, Subgroup.coe_mul, AlgEquiv.mul_apply, h, map_mul, geometric_fixes_const, i, pow_succ, map_mul]; ring
theorem valuation_eq_one_iff_mem_and_inv_mem₁₁ (z : y ≠ 0) : V.valuation y = 1 ↔ y ∈ V ∧ y⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa)), le_antisymm_iff]
theorem inertia_fixes_root_of_valuation_eq_one {m : ℕ} (v : IsPlaceTrivialOnConstants (Qb p) V) {u : Ge M} (i : FinitelyGeneratedFields.In V u.1) (h : u.1 (y ^ p ^ m) = y ^ p ^ m) (o : V.valuation (y ^ p ^ m) = 1) : u.1 y = y := by
  obtain ⟨c, -, e⟩ := exists_rootOfUnity_mul_of_map_pow_eq u h
  rw [e, eq_one_of_inertia_apply_eq_mul (c := X.c c) v i ((pow_eq_one_iff_left (NeZero.ne (p ^ m))).1 (by rwa [← map_pow])) (isAlgebraic_algebraMap c) e, one_mul]
variable [Algebra.IsAlgebraic M X.Ω]
theorem exists_subgroup_fixing_root (m : t ∈ M) {U : Subgroup (Ge M)} (hU : isProPCoveringSubgroup t U) {k : ℕ} (h : ∀ u ∈ U, u.1 (y ^ p ^ k) = y ^ p ^ k)
    (o : ∀ V, isPlaceOffPunctures t V → V.valuation (y ^ p ^ k) = 1) : ∃ U : Subgroup (Ge M), isProPCoveringSubgroup t U ∧ ∀ u ∈ U, u.1 y = y := by
  obtain ⟨n, a, ⟨e, b⟩, c⟩ := hU
  have := compactSpace_Ge M
  let H := U ⊓ (MulAction.stabilizer (X.Ω ≃ₐ[M] X.Ω) y).comap (Ge M).subtype
  have ho : IsOpen (H : Set (Ge M)) := a.inter ((isOpen_stabilizer_algEquiv M y).preimage continuous_subtype_val)
  have := H.quotient_finite_of_isOpen ho
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  refine ⟨H.normalCore, ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen ho)),
    IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun x => ⟨e + k, ?_⟩), fun V v s i g => ?_⟩, fun u hu => (H.normalCore_le hu).2⟩
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul]
    intro g
    have q := n.conj_mem _ (b ▸ U.pow_index_mem x) g
    obtain ⟨c, c1, c2⟩ := exists_rootOfUnity_mul_of_map_pow_eq _ (h _ q)
    rw [← conj_pow]
    exact ⟨pow_mem q _, (pow_apply_of_eigenvector_const_mul _ c2 _).trans (by simp [c1])⟩
  · have v' := isPlaceOffPunctures_smul (restrictScalarsAut₂ g) (g.1.commutes ⟨t, m⟩) v
    have i' : FinitelyGeneratedFields.In _ (g * s * g⁻¹).1 := inertia_smul_of_intertwines (restrictScalarsAut₂ g) (fun x => congrArg (fun z => g.1 (s.1 z)) (g.1.symm_apply_apply x)) i
    exact ⟨c _ v' _ i', inertia_fixes_root_of_valuation_eq_one v'.1 i' (h _ (c _ v' _ i')) (o _ v')⟩
omit [Algebra.IsAlgebraic M X.Ω] in
theorem valuation_eq_one_and_valuation_sub_one_eq_one (h : Transcendental (Qb p) t) (v : isPlaceOffPunctures t V) : V.valuation t = 1 ∧ V.valuation (t - 1) = 1 :=
  ⟨(valuation_eq_one_iff_mem_and_inv_mem₁₁ (transcendental_sub_const_and_ne_zero h 0).2).2 ⟨v.2 _ (.inl rfl), v.2 _ (.inr (.inl rfl))⟩, (valuation_eq_one_iff_mem_and_inv_mem₁₁ (transcendental_sub_const_and_ne_zero (transcendental_sub_one h) 0).2).2 ⟨sub_mem (v.2 _ (.inl rfl)) (one_mem _), v.2 _ (.inr (.inr rfl))⟩⟩
theorem exists_subgroup_fixing_pow_root (h : Transcendental (Qb p) t) (m : t ∈ M) {k : ℕ} (e : y ^ p ^ k = t ∨ y ^ p ^ k = t - 1) : ∃ U : Subgroup (Ge M), isProPCoveringSubgroup t U ∧ ∀ u ∈ U, u.1 y = y :=
  exists_subgroup_fixing_root m (U := ⊤) ⟨inferInstance, isOpen_univ, ⟨0, by simp⟩, fun _ _ _ _ => trivial⟩
    (fun u _ => u.1.commutes ⟨y ^ p ^ k, e.elim (· ▸ m) (· ▸ sub_mem m (one_mem _))⟩) fun _ v => e.elim (· ▸ (valuation_eq_one_and_valuation_sub_one_eq_one h v).1) (· ▸ (valuation_eq_one_and_valuation_sub_one_eq_one h v).2)
theorem maxProPUnramifiedKernel_fixes_tripod_root (h : Transcendental (Qb p) t) (m : t ∈ M) {k : ℕ} (e : y ^ p ^ k = t ∨ y ^ p ^ k = t - 1) {n : Ge M} (o : n ∈ MaxProPUnramifiedKernel M (puncturePlaces M t) p) : n.1 y = y :=
  let ⟨U, a, b⟩ := exists_subgroup_fixing_pow_root h m e
  b n ((mem_maxProPUnramifiedKernel_iff_forall_covering m).1 o U a)
theorem proP_kernel_fixes_iterated_root (h : Transcendental (Qb p) t) (m : t ∈ M) {w : X.Ω} {k j : ℕ} (e : w ^ p ^ k = t) (f : y ^ p ^ j = w - 1) {n : Ge M} (o : n ∈ MaxProPUnramifiedKernel M (puncturePlaces M t) p) : n.1 y = y := by
  obtain ⟨U, a, b⟩ := exists_subgroup_fixing_pow_root h m (.inl e)
  obtain ⟨U, a, b⟩ := exists_subgroup_fixing_root m a (k := j) (y := y) (fun u hu => by rw [f, map_sub, map_one, b u hu]) fun V v => by
    obtain ⟨v1, v2⟩ := valuation_eq_one_and_valuation_sub_one_eq_one h v
    have w1 : w ∈ V := (V.valuation_le_one_iff _).1 ((pow_eq_one_iff_left (NeZero.ne (p ^ k))).1 (by rwa [← map_pow, e])).le
    rw [← e, ← mul_geom_sum, map_mul] at v2
    rw [f]
    exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (sub_mem w1 (one_mem _))) ((V.valuation_le_one_iff _).2 (sum_mem fun _ _ => pow_mem w1 _)) v2.ge
  exact b n ((mem_maxProPUnramifiedKernel_iff_forall_covering m).1 o U a)
theorem exists_continuous_galoisGroup_hom_of_mapsTo (g : X.Au) (h : ∀ x ∈ M', g x ∈ M) : ∃ Γ : Ge M →* Ge M', Continuous Γ ∧ ∀ u x, u.1 (g x) = g ((Γ u).1 x) := by
  let G : Ge M →* (X.Ω ≃ₐ[M'] X.Ω) := .mk' (fun u => .ofRingEquiv (f := (g⁻¹ * restrictScalarsAut₂ u * g).toRingEquiv) fun y => g.symm_apply_eq.2 (u.1.commutes ⟨_, h _ y.2⟩))
    fun u v => AlgEquiv.ext fun x => congrArg (fun z => g.symm (u.1 z)) (g.apply_symm_apply _).symm
  refine ⟨G.codRestrict _ fun u => (mem_Ge_iff_fixes_algebraic _ _).2 fun x hx => ?_, (FinitelyGeneratedFields.continuous_monoidHom_galois_of_eventually_fixes G fun x => ?_).subtype_mk _, fun u x => (g.apply_symm_apply _).symm⟩
  · obtain ⟨c, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 hx
    exact (G u).commutes (algebraMap (Qb p) M' c)
  · exact ((continuous_subtype_val.tendsto' (1 : Ge M) 1 rfl).eventually (FinitelyGeneratedFields.eventually_nhds_one_algEquiv_apply_eq (E := M) (g x))).mono fun u e => g.symm_apply_eq.2 e
omit [Algebra.IsAlgebraic M X.Ω] in
theorem map_mem_maxProPUnramifiedKernel_puncturePlaces (m : t ∈ M) (m' : t ∈ M') (g : X.Au) (h : g t = t) (Γ : Ge M →* Ge M') (c : Continuous Γ) (e : ∀ u x, u.1 (g x) = g ((Γ u).1 x))
    {n : Ge M} (o : n ∈ MaxProPUnramifiedKernel M (puncturePlaces M t) p) : Γ n ∈ MaxProPUnramifiedKernel M' (puncturePlaces M' t) p := (mem_maxProPUnramifiedKernel_iff_forall_covering m').2 fun U ⟨a, b, ⟨k, d⟩, f⟩ => (mem_maxProPUnramifiedKernel_iff_forall_covering m).1 o (U.comap Γ) ⟨a.comap _, b.preimage c,
  exists_eq_pow_of_dvd_prime_pow Fact.out (by rw [← d, Subgroup.index_comap]; exact U.relIndex_dvd_index_of_normal _), fun V v s i => f _ (isPlaceOffPunctures_smul g⁻¹ (g.symm_apply_eq.2 h.symm) v) _
    (inertia_smul_of_intertwines g⁻¹ (fun x => g.eq_symm_apply.2 ((e ..).symm.trans (congrArg s.1 (g.apply_symm_apply x)))) i)⟩
end ProPGrothendieck.HyperbolicCurves
