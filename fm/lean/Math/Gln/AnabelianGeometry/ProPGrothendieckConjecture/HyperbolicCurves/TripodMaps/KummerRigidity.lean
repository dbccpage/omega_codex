import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.ProPCoverings

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t x y : X.Ω} {M M' : IntermediateField (Qb p) X.Ω}
theorem exists_isProPCurveGroup {C} (cv : Cv M C) : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : T2Space Q) (h : Ge M →* Q), IsProPCurveGroup p C h := by
  have : (MaxProPUnramifiedKernel M C p).Normal := ⟨fun n a g => Subgroup.mem_sInf.2 fun U u => u.1.conj_mem _ (Subgroup.mem_sInf.1 a U u) g⟩
  have : IsClosed (MaxProPUnramifiedKernel M C p : Set (Ge M)) := by
    rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]
    exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.2.1
  exact ⟨Ge M ⧸ MaxProPUnramifiedKernel M C p, _, _, inferInstance, inferInstance, QuotientGroup.mk' _, cv, QuotientGroup.continuous_mk, QuotientGroup.mk_surjective, QuotientGroup.ker_mk' _⟩
theorem exists_lift_of_maxProPUnramifiedKernel_le_ker {P Q : Type} [Group P] [TopologicalSpace P] [T2Space P] [Group Q] [TopologicalSpace Q] {C} {h : Ge M →* P} (G : IsProPCurveGroup p C h) (l : Ge M →* Q) (c : Continuous l)
    (k : MaxProPUnramifiedKernel M C p ≤ l.ker) : ∃ φ : P →* Q, Continuous φ ∧ ∀ u, φ (h u) = l u := by
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  have e := h.liftOfRightInverse_comp _ (Function.rightInverse_surjInv G.2.2.1) ⟨l, G.2.2.2 ▸ k⟩
  exact ⟨_, (G.2.1.isClosedMap.isQuotientMap G.2.1 G.2.2.1).continuous_iff.2 (by rwa [← MonoidHom.coe_comp, e]), DFunLike.congr_fun e⟩
theorem exists_galois_adjoin_of_fixes_constants (s : X.Au) (a : s y = y) (b : ∀ c, s (X.c c) = X.c c) : ∃ u : Ge (Qb p)⟮y⟯, ∀ x, u.1 x = s x := by
  obtain ⟨g, e⟩ := mem_pointwiseFixer_iff_exists_algEquiv.1 (mem_Fx_insert_Cs_iff.2 ⟨a, b⟩)
  exact ⟨⟨g, (mem_Ge_iff_fixes_algebraic _ _).2 fun x hx => let ⟨c, o⟩ := isAlgebraic_Qb_iff_mem_Cs.1 hx; o ▸ (e _).trans (b c)⟩, e⟩
theorem ep_rootsOfUnity : IsCompatiblePrimitiveRootSystem₄ p fun m => X.c (X.ζ m) := IsCompatiblePrimitiveRootSystem₄.map X.c X.ep
theorem transcendental_adjoinSimple_gen (h : Transcendental (Qb p) x) : Transcendental (Qb p) (AdjoinSimple.gen (Qb p) x) := fun o => h (isAlgebraic_iff.1 o :)
theorem exists_inertia_map_root_eq_zeta_mul (h : Transcendental (Qb p) x) (a : Qb p) : ∃ (V : X.ValuationRings) (s : Ge (Qb p)⟮x⟯), IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation (x - X.c a) < 1 ∧ FinitelyGeneratedFields.In V s.1 ∧
    ∀ m r, r ^ p ^ m = x - X.c a → s.1 r = X.c (X.ζ m) * r := by
  have := isAlgebraic_adjoin_transcendental h
  have := charZero_ambientField (X := X)
  obtain ⟨⟨V, v, l⟩, k⟩ := (kummerCharactersInertiaOnLine_of_padicPowers padicPowers_holds₄ rootsOfUnity_holds p _ X.Ω _ _ _ rfl (transcendental_adjoinSimple_gen h) ep_rootsOfUnity).2.2 (X.c a) (isAlgebraic_algebraMap a)
  obtain ⟨s, i, o⟩ := (k V v l).2.1 1
  exact ⟨V, s, v, l, i, fun m r e => (o m r e).trans (by rw [((rootsOfUnity_holds p X.Ω).2 _ ep_rootsOfUnity).1])⟩
theorem isAlgebraic_of_forall_exists_fixed_root (H : ∀ (u : Ge (Qb p)⟮y⟯) m, ∃ r, r ^ p ^ m = x ∧ u.1 r = r) : IsAlgebraic (Qb p) x := by
  by_contra h
  have := isAlgebraic_adjoin_transcendental h
  have := compactSpace_Ge (Qb p)⟮x⟯
  obtain ⟨-, s, -, -, -, k⟩ := exists_inertia_map_root_eq_zeta_mul h 0
  let J := (MulAction.stabilizer (X.Ω ≃ₐ[(Qb p)⟮x⟯] X.Ω) y).comap (Ge (Qb p)⟮x⟯).subtype
  have := J.quotient_finite_of_isOpen ((isOpen_stabilizer_algEquiv _ y).preimage continuous_subtype_val)
  obtain ⟨n, n0, -, o⟩ := J.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite s
  obtain ⟨u, e⟩ := exists_galois_adjoin_of_fixes_constants (restrictScalarsAut₂ (s ^ n)) o (geometric_fixes_const _)
  obtain ⟨r, r1, r2⟩ := H u n
  have z : r ≠ 0 := fun z => (transcendental_sub_const_and_ne_zero h 0).2 (by rw [← r1, z, zero_pow (NeZero.ne _)])
  have := (pow_apply_of_eigenvector_const_mul s (k n r (by simpa using r1)) n).symm.trans ((e r).symm.trans r2)
  rw [mul_eq_right₀ z, map_eq_one_iff _ X.c.injective, (X.ep n).1.pow_eq_one_iff_dvd] at this
  exact (Nat.le_of_dvd n0 this).not_gt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
theorem exists_not_commute_on_root_sub_one (h : Transcendental (Qb p) x) : ∃ (u v : Ge (Qb p)⟮x ^ p⟯) (y : X.Ω), y ^ p ^ 1 = x - 1 ∧ u.1 (v.1 y) ≠ v.1 (u.1 y) := by
  have z := (X.ep 1).1
  have z1 := z.ne_one (by simpa using (Fact.out : p.Prime).one_lt)
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (x - 1) (NeZero.pos (p ^ 1))
  obtain ⟨V, s, v, l, i, k⟩ := exists_inertia_map_root_eq_zeta_mul h 1
  rw [map_one] at l k
  obtain ⟨g, g1, g2⟩ := exists_aut_scaling_transcendental_lift h 1 (z.ne_zero (NeZero.ne _))
  have sx : s.1 x = x := s.1.commutes (AdjoinSimple.gen _ x)
  obtain ⟨u, hu⟩ := exists_galois_adjoin_of_fixes_constants (y := x ^ p) g (by rw [map_pow, g1, mul_pow, ← map_pow, show X.ζ 1 ^ p = 1 by simpa using z.pow_eq_one]; simp) g2
  obtain ⟨w, hw⟩ := exists_galois_adjoin_of_fixes_constants (y := x ^ p) (restrictScalarsAut₂ s) ((map_pow _ _ _).trans (congrArg (· ^ p) sx)) (geometric_fixes_const _)
  have f : g y ^ p ^ 1 = X.c (X.ζ 1 - 1) + X.c (X.ζ 1) * (x - 1) := by rw [← map_pow, e, map_sub, g1, map_sub, map_one, map_one]; ring
  have c := fun a (n : a ≠ 0) => (valuation_eq_one_iff_mem_and_inv_mem₁₁ (V := V) ((map_ne_zero X.c).2 n)).2 ⟨v.2 _ (isAlgebraic_algebraMap a), v.2 _ (isAlgebraic_algebraMap a).inv⟩
  have o : V.valuation (g y ^ p ^ 1) = 1 := by
    rw [f, V.valuation.map_add_eq_of_lt_left (by rwa [map_mul, c _ (z.ne_zero (NeZero.ne _)), one_mul, c _ (sub_ne_zero.2 z1)]), c _ (sub_ne_zero.2 z1)]
  refine ⟨u, w, y, e, fun n => z1 ?_⟩
  rw [hw, hw, hu, hu, show restrictScalarsAut₂ s y = _ from k 1 y e, show restrictScalarsAut₂ s (g y) = _ from inertia_fixes_root_of_valuation_eq_one v i (by simp only [f, map_add, map_mul, geometric_fixes_const, map_sub s.1, sx, map_one]) o, map_mul, g2,
    mul_eq_right₀ fun z => by simp [z, NeZero.ne p] at o] at n
  exact (map_eq_one_iff _ X.c.injective).1 n
section
variable [Algebra.IsAlgebraic M' X.Ω] (h : Transcendental (Qb p) t) (m : t ∈ M') (g g' : X.Au) {N : ℕ} (hg : ∀ c k, c ^ p ^ k = 1 → g (X.c c) = X.c (c ^ N)) (hg' : ∀ c, g' (X.c c) = X.c c)
  (H : ∀ u : Ge (Qb p)⟮y⟯, ∃ a b : Ge M', (∀ x, u.1 (g x) = g (a.1 x)) ∧ (∀ x, u.1 (g' x) = g' (b.1 x)) ∧ a⁻¹ * b ∈ MaxProPUnramifiedKernel M' (puncturePlaces M' t) p)
include h m hg hg' H
theorem isAlgebraic_pow_div_map (e : x = t ∨ x = t - 1) : IsAlgebraic (Qb p) (g' x ^ N / g x) := isAlgebraic_of_forall_exists_fixed_root (y := y) fun u k => by
  obtain ⟨a, b, a1, b1, n⟩ := H u
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (NeZero.pos (p ^ k))
  obtain ⟨c, c1, c2⟩ := exists_rootOfUnity_mul_of_map_pow_eq a (a.1.commutes ⟨r ^ p ^ k, e.elim (· ▸ m) (· ▸ sub_mem m (one_mem _))⟩)
  have c0 : X.c c ≠ 0 := (map_ne_zero _).2 fun z => by simp [z, NeZero.ne p] at c1
  refine ⟨g' r ^ N / g r, by rw [div_pow, map_pow, map_pow, pow_right_comm], ?_⟩
  rw [map_div₀, map_pow, a1, b1, show b.1 r = a.1 r from a.1.symm_apply_eq.1 (maxProPUnramifiedKernel_fixes_tripod_root h m e n), c2, map_mul, map_mul, hg c k c1, hg', map_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ c0)]
open Polynomial in
theorem map_pow_eq_self_and_ne_two (gt : g t = t) : g' t ^ N = t ∧ N ≠ 2 := by
  obtain ⟨c, hc⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (isAlgebraic_pow_div_map h m g g' hg hg' H (.inl rfl))
  obtain ⟨d, hd⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (isAlgebraic_pow_div_map h m g g' hg hg' H (.inr rfl))
  have k : Transcendental (Qb p) (g' t) := fun a => by
    obtain ⟨e, o⟩ := isAlgebraic_Qb_iff_mem_Cs.1 a
    exact h (isAlgebraic_Qb_iff_mem_Cs.2 ⟨e, g'.injective ((hg' e).trans o)⟩)
  rw [gt, eq_div_iff (transcendental_sub_const_and_ne_zero h 0).2] at hc
  rw [map_sub, map_sub, map_one, map_one, gt, eq_div_iff (transcendental_sub_const_and_ne_zero (transcendental_sub_one h) 0).2] at hd
  have d0 : d ≠ 0 := fun z => pow_ne_zero N (transcendental_sub_const_and_ne_zero (transcendental_sub_one k) 0).2 (by rw [← hd, z, map_zero, zero_mul])
  have N0 : N ≠ 0 := fun z => h (isAlgebraic_Qb_iff_mem_Cs.2 ⟨c⁻¹, by rw [map_inv₀, inv_eq_of_mul_eq_one_right (hc.trans (by rw [z, pow_zero]))]⟩)
  have P : C c * (Polynomial.X - 1) ^ N - C d * (Polynomial.X ^ N - C c) = 0 := by_contra fun n => k ⟨_, n, by
    simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, map_one, ← hc, ← hd]
    show X.c c * _ - X.c d * (_ - X.c c) = 0
    ring⟩
  have E := fun a => congrArg (eval a) P
  simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero] at E
  obtain rfl : 1 = c := by simpa [N0, d0, sub_eq_zero] using E 1
  refine ⟨by simpa using hc.symm, ?_⟩
  rintro rfl
  have := E (-1)
  norm_num at this
end
end ProPGrothendieck.HyperbolicCurves
