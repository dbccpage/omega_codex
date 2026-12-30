import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ResidueAutomorphismLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.MeasureProducts.Part01

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Multiplicative
open scoped commutatorElement
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} {V : ValuationSubring Ω} {s u : Ω ≃ₐ[ℚ⟮t⟯] Ω} {y w : Ω} {n : ℕ}
variable (p t) in
def primePowRoots : Set Ω := {y | ∃ m, y ^ p ^ m = t}
variable (p t) in
def kuB : Set Ω := {w | ∃ k, 1 - w ^ p ^ k ∈ primePowRoots p t}
theorem algEquiv_apply_adjoin_gen (s : Ω ≃ₐ[ℚ⟮t⟯] Ω) : s t = t := s.commutes (AdjoinSimple.gen ℚ t)
omit hp in
theorem apply_mem_primePowRoots (s : Ω ≃ₐ[ℚ⟮t⟯] Ω) (h : y ∈ primePowRoots p t) : s y ∈ primePowRoots p t := h.imp fun m e => by rw [← map_pow, e, algEquiv_apply_adjoin_gen]
omit hp in
theorem apply_mem_kummer_roots (s : Ω ≃ₐ[ℚ⟮t⟯] Ω) (h : y ∈ kuB p t) : s y ∈ kuB p t := h.imp fun m e => by simpa using apply_mem_primePowRoots s e
theorem isAlgebraic_rat_of_pow_eq_one (n0 : n ≠ 0) (h : y ^ n = 1) : IsAlgebraic ℚ y := IsAlgebraic.of_pow n0.bot_lt (h ▸ isAlgebraic_one)
theorem geometric_fix_rootsOfUnity (g : s ∈ Ge ℚ⟮t⟯) (m : ℕ) (c : Ω) (h : c ^ p ^ m = 1) : s c = c := (mem_Ge_iff_fixes_algebraic _ _).1 g c (isAlgebraic_rat_of_pow_eq_one (NeZero.ne _) h)
theorem map_eq_self_of_map_one_sub_eq (h : s (1 - y) = 1 - y) : s y = y := by simpa using h
theorem inertia_fixes_root_of_unit₄ (n0 : n ≠ 0) (v : IsPlaceTrivialOnConstants ℚ V) (i : FinitelyGeneratedFields.In V s) (h : s (y ^ n) = y ^ n) (o : V.valuation (y ^ n) = 1) : s y = y := by
  obtain ⟨c, c1, e⟩ := exists_rootOfUnity_apply_eq_mul₂ n0 h
  rw [e, MarkedLine.eq_one_of_inertia_apply_eq_mul v i ((pow_eq_one_iff_left n0).1 (by rwa [← map_pow])) (isAlgebraic_rat_of_pow_eq_one n0 c1) e, one_mul]
theorem inertia_fixes_primePowRoots_of_valuation_eq_one (v : IsPlaceTrivialOnConstants ℚ V) (i : FinitelyGeneratedFields.In V s) (o : V.valuation t = 1) (y : Ω) (h : y ∈ primePowRoots p t) : s y = y :=
  let ⟨_, e⟩ := h
  inertia_fixes_root_of_unit₄ (NeZero.ne _) v i (by rw [e, algEquiv_apply_adjoin_gen]) (e ▸ o)
theorem pow_eq_pow_of_inertia_moves_roots (v : IsPlaceTrivialOnConstants ℚ V) (i : FinitelyGeneratedFields.In V s) (o : V.valuation t = 1) {m : ℕ} (a : (1 - y ^ p) ^ p ^ m = t) (b : (1 - w ^ p) ^ p ^ m = t) (c : s y ≠ y) (d : s w ≠ w) : y ^ p = w ^ p := by
  have v1 : ∀ y : Ω, y ^ p ^ m = t → V.valuation y = 1 := fun y a => (pow_eq_one_iff_left (NeZero.ne (p ^ m))).1 (by rwa [← map_pow, a])
  have k : ∀ y : Ω, (1 - y ^ p) ^ p ^ m = t → s y ≠ y → V.valuation (y ^ p) < 1 := fun y a c =>
    lt_of_le_of_ne (by simpa using V.valuation.map_sub_le (map_one _).le (v1 _ a).le) (mt (inertia_fixes_root_of_unit₄ (NeZero.ne p) v i (map_eq_self_of_map_one_sub_eq (inertia_fixes_primePowRoots_of_valuation_eq_one v i o _ ⟨m, a⟩))) c)
  obtain ⟨z, z1, e⟩ := exists_rootOfUnity_mul_of_pow_eq₂ (NeZero.ne _) (a.trans b.symm)
  have := V.valuation.map_sub_lt (k _ a c) (k _ b d)
  rw [show y ^ p - w ^ p = (1 - z) * (1 - w ^ p) by linear_combination -e, map_mul, v1 _ b, mul_one] at this
  have := MarkedLine.isAlgebraic_eq_zero_of_valuation_lt_one v (isAlgebraic_one.sub (isAlgebraic_rat_of_pow_eq_one (NeZero.ne _) z1)) this
  linear_combination -e + (1 - w ^ p) * this
variable [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] (ht : Transcendental ℚ t)
include ht
theorem nt_fixes_kuB (h : s ∈ ThricePuncturedProPKernel p t) (w : Ω) (m : w ∈ kuB p t) : s w = w := by
  obtain ⟨s, h, rfl⟩ := h
  obtain ⟨k, m, a⟩ := m
  have := compactSpace_Ge ℚ⟮t⟯
  let H := (MulAction.stabilizer (Ω ≃ₐ[ℚ⟮t⟯] Ω) w).comap (Ge ℚ⟮t⟯).subtype
  have ho : IsOpen (H : Set (Ge ℚ⟮t⟯)) := (isOpen_stabilizer_algEquiv _ w).preimage continuous_subtype_val
  have := H.quotient_finite_of_isOpen ho
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  refine H.normalCore_le (Subgroup.mem_sInf.1 h _ ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen ho)),
    IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun x => ⟨m + k, ?_⟩), fun V v o s i g => ?_⟩)
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    intro g
    rw [← conj_pow, pow_add, pow_mul]
    exact pow_fix_root_of_fix_rootsOfUnity (NeZero.ne _) (geometric_fix_rootsOfUnity (Subtype.prop _) k) (map_eq_self_of_map_one_sub_eq (pow_fix_root_of_fix_rootsOfUnity (NeZero.ne _) (geometric_fix_rootsOfUnity (Subtype.prop _) m) (by rw [a, algEquiv_apply_adjoin_gen])))
  · have z : t * (1 - t) ≠ 0 := mul_ne_zero (HyperbolicCurves.transcendental_inv_and_one_sub ht).1 (HyperbolicCurves.transcendental_inv_and_one_sub (HyperbolicCurves.transcendental_inv_and_one_sub ht).2.2).1
    obtain ⟨v1, v2⟩ := HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.1 ((HyperbolicCurves.valuation_eq_one_iff_mem_and_inv_mem₁₀ (V := V) z).2 ((HyperbolicCurves.valuation_eq_one_iff_mem_and_inv_mem₁₀ fun e => z (congrArg Subtype.val e)).1 (not_not.1 o)))
    refine g.1.eq_symm_apply.1 ?_
    have b := congrArg g.1.symm a
    simp only [map_pow, map_sub, map_one, algEquiv_apply_adjoin_gen] at b
    refine inertia_fixes_root_of_unit₄ (NeZero.ne (p ^ k)) v i (map_eq_self_of_map_one_sub_eq (inertia_fixes_primePowRoots_of_valuation_eq_one v i v1 _ ⟨m, b⟩)) ?_
    generalize g.1.symm w ^ p ^ k = x at b
    have w1 : 1 - x ∈ V := mem_valuationSubring_of_pow_mem₂ (NeZero.ne _) (b ▸ (V.valuation_le_one_iff _).1 v1.le)
    rw [← b, ← mul_neg_geom_sum, map_mul, sub_sub_cancel] at v2
    exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (by simpa using sub_mem (one_mem _) w1)) ((V.valuation_le_one_iff _).2 (sum_mem fun _ _ => pow_mem w1 _)) v2.ge
theorem exists_geometric_aut_moving_root (h : y ^ p = t ∨ y ^ p = 1 - t) : ∃ s ∈ Ge ℚ⟮t⟯, s y ≠ y := by
  have k : ∀ x : Ω, Transcendental ℚ x → ℚ⟮x⟯ = ℚ⟮t⟯ → y ^ p = x → ∃ s ∈ Ge ℚ⟮t⟯, s y ≠ y := fun x a b c => by
    obtain ⟨V, v, l⟩ := (HyperbolicCurves.exists_inertia_moving_root_of_coordinate p a b).1 0
    obtain ⟨s, -, i⟩ := ((HyperbolicCurves.exists_inertia_moving_root_of_coordinate p a b).2 y c).1 V v (by simpa using l)
    exact ⟨s, s.2, i⟩
  exact h.elim (k t ht rfl) (k _ (HyperbolicCurves.transcendental_inv_and_one_sub ht).2.2 (HyperbolicCurves.adjoin_inv_and_one_sub_eq rfl).2)
omit [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] in
theorem iterate_moves_root_and_transitive_on_roots (g : s ∈ Ge ℚ⟮t⟯) (h : ∀ y, y ^ p = t → s y ≠ y) {m : ℕ} (a : y ^ p ^ (m + 1) = t) : (s ^ p ^ m) y ≠ y ∧ ∀ w, w ^ p ^ (m + 1) = t → ∃ i : ℕ, w = (s ^ i) y := by
  obtain ⟨c, c1, e⟩ := exists_rootOfUnity_apply_eq_mul₂ (a := s) (y := y) (NeZero.ne _) (by rw [a, algEquiv_apply_adjoin_gen])
  have c2 : c ^ p ^ m ≠ 1 := fun o => h (y ^ p ^ m) (by rw [← pow_mul, ← pow_succ, a]) (by rw [map_pow, e, mul_pow, o, one_mul])
  have i := pow_apply_eq_pow_mul_of_eigen (geometric_fix_rootsOfUnity g _ c c1) e
  refine ⟨fun o => c2 ((mul_eq_right₀ fun z => (HyperbolicCurves.transcendental_inv_and_one_sub ht).1 (by rw [← a, z, zero_pow (NeZero.ne _)])).1 ((i _).symm.trans o)), fun w b => ?_⟩
  obtain ⟨d, d1, rfl⟩ := exists_rootOfUnity_mul_of_pow_eq₂ (NeZero.ne _) (b.trans a.symm)
  obtain ⟨l, -, rfl⟩ := (orderOf_eq_prime_pow c2 c1 ▸ IsPrimitiveRoot.orderOf c).eq_pow_of_pow_eq_one d1
  exact ⟨l, (i l).symm⟩
omit [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] in
theorem fixes_kummer_roots_of_commute_of_fixes_primePowRoots (g : s ∈ Ge ℚ⟮t⟯) (h : ∀ y, y ^ p = t → s y ≠ y) (f : ∀ m c, c ^ p ^ m = 1 → u c = c) (a : ∀ y ∈ primePowRoots p t, u y = y) (b : ∀ w ∈ kuB p t, u (s w) = s (u w)) : ∀ w ∈ kuB p t, u w = w := by
  rintro w ⟨k, m, e⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  obtain ⟨y, e1⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (p ^ (k + m + 1)))
  obtain ⟨z, e2⟩ := IsAlgClosed.exists_pow_nat_eq (1 - y) (NeZero.pos (p ^ k))
  obtain ⟨c, c1, e3⟩ := exists_rootOfUnity_apply_eq_mul₂ (a := u) (y := z) (NeZero.ne _) (by rw [e2, map_sub, map_one, a y ⟨_, e1⟩])
  have i : ∀ i : ℕ, u ((s ^ i) z) = c * (s ^ i) z := fun i => by
    induction i with
    | zero => exact e3
    | succ i l => rw [pow_succ', AlgEquiv.mul_apply, b _ (apply_mem_kummer_roots _ ⟨k, _, by rw [e2, sub_sub_cancel, e1]⟩), l, map_mul, geometric_fix_rootsOfUnity g k c c1]
  rw [apply_eq_pow_mul_of_prod_roots (NeZero.ne (p ^ (k + 1))) (NeZero.ne _) (f k) (c := c) fun x o => ?_, pow_succ, pow_mul, c1, one_pow, one_mul]
  obtain ⟨l, r⟩ := (iterate_moves_root_and_transitive_on_roots ht g h e1).2 (1 - x ^ p ^ k) (by rw [add_right_comm, pow_add, pow_mul, o, e])
  exact apply_eq_mul_of_pow_eq (NeZero.ne _) (f k) (by rw [← map_pow, e2, map_sub, map_one, ← r, sub_sub_cancel]) (i l)
end ProPGrothendieck.FourPuncturedLine
