import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.MeasureProducts.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MarkedLine Multiplicative
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} {V : ValuationSubring Ω}
theorem exists_root_of_unity_mul_of_pow_eq_pow {r r' : Ω} {m : ℕ} (o : m ≠ 0) (e : r' ^ m = r ^ m) : ∃ c, c ^ m = 1 ∧ IsAlgebraic ℚ c ∧ r' = c * r := by
  obtain rfl | z := eq_or_ne r 0
  · exact ⟨1, one_pow _, isAlgebraic_one, by simpa [o] using e⟩
  have : (r' / r) ^ m = 1 := by rw [div_pow, e, div_self (pow_ne_zero _ z)]
  exact ⟨_, this, .of_pow o.bot_lt (this ▸ isAlgebraic_one), (div_mul_cancel₀ _ z).symm⟩
theorem root_eq_of_pow_eq_of_valuation_sub_lt_one (v : IsPlaceTrivialOnConstants ℚ V) {r r' : Ω} {m : ℕ} (o : m ≠ 0) (e : r' ^ m = r ^ m) (u : V.valuation r = 1) (l : V.valuation (r' - r) < 1) : r' = r := by
  obtain ⟨c, -, a, rfl⟩ := exists_root_of_unity_mul_of_pow_eq_pow o e
  rw [← sub_one_mul, map_mul, u, mul_one] at l
  rw [sub_eq_zero.1 (isAlgebraic_eq_zero_of_valuation_lt_one v (a.sub isAlgebraic_one) l), one_mul]
theorem valuation_pow_sub_pow_lt_one₄ {a b : Ω} (m : ℕ) (h : b ∈ V) (l : V.valuation (a - b) < 1) : V.valuation (a ^ m - b ^ m) < 1 := by
  obtain ⟨y, u⟩ := sub_dvd_pow_sub_pow (⟨a, by simpa using add_mem ((V.valuation_le_one_iff _).1 l.le) h⟩ : V) ⟨_, h⟩ m
  rw [show a ^ m - b ^ m = (a - b) * y from congrArg Subtype.val u, map_mul]
  exact mul_lt_one_of_lt_of_le l (V.valuation_le_one y)
theorem valuation_eq_one_of_valuation_pow_eq_one {r : Ω} {m : ℕ} (o : m ≠ 0) (h : V.valuation (r ^ m) = 1) : V.valuation r = 1 := (pow_eq_one_iff_left o).1 (by rwa [← map_pow])
variable (p t) in
def shiftedRootSet (ε n : ℕ) : Set Ω := {r | (ε - r ^ p ^ n) ^ p = t}
variable (p t) in
def shiftedRootFixingSubgroup (ε n : ℕ) : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) := fixingSubgroup _ (shiftedRootSet p t ε n)
variable {ε n : ℕ}
theorem algEquiv_adjoin_simple_fixes_gen (γ : Ω ≃ₐ[ℚ⟮t⟯] Ω) : γ t = t := γ.commutes (AdjoinSimple.gen ℚ t)
omit [Fact p.Prime] in
theorem map_mem_shiftedRootSet (γ : Ω ≃ₐ[ℚ⟮t⟯] Ω) {r} (h : r ∈ shiftedRootSet p t ε n) : γ r ∈ shiftedRootSet p t ε n := by
  simpa [shiftedRootSet, algEquiv_adjoin_simple_fixes_gen] using congrArg γ h
omit [Fact p.Prime] in
theorem ra_mem {γ} : γ ∈ shiftedRootFixingSubgroup p t ε n ↔ ∀ r ∈ shiftedRootSet p t ε n, γ r = r := mem_fixingSubgroup_iff _
instance shiftedRootFixingSubgroup_normal : (shiftedRootFixingSubgroup p t ε n).Normal := ⟨fun s h g => ra_mem.2 fun r m => by simp [ra_mem.1 h _ (map_mem_shiftedRootSet g.symm m)]⟩
theorem valuation_shiftedRoot_eq_one (e : ε ≤ 1) (a : V.valuation (t * (1 - t)) = 1) {r} (h : r ∈ shiftedRootSet p t ε n) : V.valuation r = 1 ∧ V.valuation (ε - r ^ p ^ n) = 1 := by
  obtain ⟨a, b⟩ := HyperbolicCurves.valuation_mul_one_sub_eq_one_iff.1 a
  have u := valuation_eq_one_of_valuation_pow_eq_one (NeZero.ne p) (h.symm ▸ a :)
  refine ⟨valuation_eq_one_of_valuation_pow_eq_one (NeZero.ne (p ^ n)) ?_, u⟩
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 e
  · simpa using u
  have m := (V.valuation_le_one_iff _).1 u.le
  refine eq_of_le_of_not_lt ((V.valuation_le_one_iff _).2 (by simpa using sub_mem V.one_mem m)) fun l => b.not_lt ?_
  simpa only [show _ = t from h, one_pow] using valuation_pow_sub_pow_lt_one₄ (a := 1) p m (by simpa using l)
theorem pow_fixes_of_fixes_pow {s : Ω ≃ₐ[ℚ⟮t⟯] Ω} (g : s ∈ Ge ℚ⟮t⟯) {r : Ω} {m : ℕ} (o : m ≠ 0) (e : s (r ^ m) = r ^ m) : (s ^ m) r = r := by
  obtain ⟨c, c1, a, q⟩ := exists_root_of_unity_mul_of_pow_eq_pow o (map_pow s r m ▸ e)
  have : ∀ k, (s ^ k) r = c ^ k * r := Nat.rec (by simp) fun k i => by
    rw [pow_succ', AlgEquiv.mul_apply, i, map_mul, map_pow, (mem_Ge_iff_fixes_algebraic _ _).1 g c a, q, pow_succ, mul_assoc]
  rw [this, c1, one_mul]
variable [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω]
omit [IsAlgClosed Ω] in
theorem isOpen_shiftedRootFixingSubgroup : IsOpen (shiftedRootFixingSubgroup p t ε n : Set (Ω ≃ₐ[ℚ⟮t⟯] Ω)) := by
  classical
  have f : ∀ {m : ℕ}, 0 < m → ∀ a : Ω, {x | x ^ m = a}.Finite := fun {m} o a => (Polynomial.nthRoots m a).toFinset.finite_toSet.subset fun x h => by simpa [o] using h
  have : (shiftedRootSet p t ε n).Finite := (f (NeZero.pos p) t).preimage' (f := fun r : Ω => ε - r ^ p ^ n) fun b _ => (f (NeZero.pos (p ^ n)) (ε - b)).subset fun x h => eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 h.symm)
  convert this.isOpen_biInter fun r _ => stabilizer_isOpen_of_isIntegral (K := ℚ⟮t⟯) r
  ext; simp [ra_mem]
theorem nt_le_shiftedRootFixingSubgroup (e : ε ≤ 1) : ThricePuncturedProPKernel p t ≤ shiftedRootFixingSubgroup p t ε n := by
  rintro _ ⟨s, h, rfl⟩
  have o : IsOpen ((shiftedRootFixingSubgroup p t ε n).subgroupOf (Ge ℚ⟮t⟯) : Set (Ge ℚ⟮t⟯)) := isOpen_shiftedRootFixingSubgroup.preimage continuous_subtype_val
  refine Subgroup.mem_sInf.1 h ((shiftedRootFixingSubgroup p t ε n).subgroupOf _) ⟨inferInstance, o, ?_, fun V v c s i => ra_mem.2 fun r m => ?_⟩
  · have := compactSpace_Ge ℚ⟮t⟯
    have := Subgroup.quotient_finite_of_isOpen _ o
    refine IsPGroup.iff_card.1 fun g => ⟨1 + n, ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul, pow_one]
    refine ra_mem.2 fun r m => pow_fixes_of_fixes_pow (pow_mem g.2 p) (NeZero.ne _) ?_
    have := pow_fixes_of_fixes_pow g.2 (NeZero.ne p) (r := ε - r ^ p ^ n) (by rw [m, algEquiv_adjoin_simple_fixes_gen])
    rwa [map_sub, map_natCast, sub_right_inj] at this
  have c := not_not.1 c
  have z : t * (1 - t) ≠ 0 := fun z => by rw [show AdjoinSimple.gen ℚ t * (1 - AdjoinSimple.gen ℚ t) = 0 from Subtype.ext z] at c; simp at c
  obtain ⟨a, b⟩ := valuation_shiftedRoot_eq_one (V := V) e ((HyperbolicCurves.valuation_eq_one_iff_mem_and_inv_mem₁₀ z).2 ((HyperbolicCurves.valuation_eq_one_iff_mem_and_inv_mem₁₀ fun o => z (congrArg Subtype.val o)).1 c)) m
  have := root_eq_of_pow_eq_of_valuation_sub_lt_one v (NeZero.ne p) (by rw [← map_pow, m, algEquiv_adjoin_simple_fixes_gen]) b (i _ ((V.valuation_le_one_iff _).1 b.le))
  exact root_eq_of_pow_eq_of_valuation_sub_lt_one v (NeZero.ne (p ^ n)) (by simpa using this) a (i _ ((V.valuation_le_one_iff _).1 a.le))
variable {X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))} {j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E} (o : ArisesFromFunctionField X j)
include o
omit [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] in
theorem mem_geometric_iff_projection_eq_one {γ} : γ ∈ Ge ℚ⟮t⟯ ↔ X.M.π (j γ) = 1 :=
  (mem_Ge_iff_fixes_algebraic _ _).trans ⟨fun h => AlgEquiv.ext fun z => Subtype.ext ((o.2.2.2.1 γ z).trans (h _ (mem_algebraicClosure_iff.1 z.2))),
    fun h z a => (o.2.2.2.1 γ ⟨z, mem_algebraicClosure_iff.2 a⟩).symm.trans (by rw [h]; rfl)⟩
theorem mem_shiftedRootFixingSubgroup_of_mem_kernel (tr : Transcendental ℚ t) (e : ε ≤ 1) {γ} (h : j γ ∈ X.K2) : γ ∈ shiftedRootFixingSubgroup p t ε n := by
  have := hs_gal ℚ⟮t⟯
  have cl : ∀ n, IsClosed (((shiftedRootFixingSubgroup p t ε n).map j).comap X.M.j.toMonoidHom : Set X.P) := fun n =>
    (((Subgroup.isClosed_of_isOpen _ isOpen_shiftedRootFixingSubgroup).isCompact.image o.1).isClosed).preimage X.M.j.continuous
  have no := ((shiftedRootFixingSubgroup_normal (p := p) (t := t) (ε := ε) (n := 0)).map j o.2.1).comap X.M.j.toMonoidHom
  have N : X.Φ.N ≤ ((shiftedRootFixingSubgroup p t ε 0).map j).comap X.M.j.toMonoidHom := fun q m => (cl 0).closure_subset_iff.2 ((Subgroup.closure_le _).2 (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨W, w, l⟩ := (HyperbolicCurves.exists_inertia_moving_root_of_coordinate p tr rfl).1 1
    obtain ⟨q, u⟩ := o.2.2.2.2.1 1 W w (by simpa [cu] using l)
    obtain ⟨s, i, u⟩ := u.ge ⟨ofAdd 1, rfl⟩
    refine no.1 _ ?_ _
    rw [X.xy.2]
    have k : s ∈ shiftedRootFixingSubgroup p t ε 0 := ra_mem.2 fun r m => by
      have b : W.valuation (ε - r ^ p ^ 0) = 1 := valuation_eq_one_of_valuation_pow_eq_one (NeZero.ne p) (by rw [m]; simpa using W.valuation.map_one_add_of_lt l)
      simpa using root_eq_of_pow_eq_of_valuation_sub_lt_one w (NeZero.ne p) (by rw [← map_pow, m, algEquiv_adjoin_simple_fixes_gen]) b (i _ ((W.valuation_le_one_iff _).1 b.le))
    simpa [mul_assoc] using no.conj_mem' (q * X.M.S.c 1 (ofAdd 1) * q⁻¹) ⟨s, k, u⟩ q)) (free_pair_kernel_generation p _ X.Φ m)
  obtain ⟨q, m, u⟩ := h
  obtain ⟨δ, d, u'⟩ := Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a a' b b' => by
    obtain ⟨s, s1, s2⟩ := N a'
    obtain ⟨s', s3, s4⟩ := N b'
    refine ⟨⁅s, s'⁆, ra_mem.2 fun r m => ?_, by rw [map_commutatorElement, map_commutatorElement, s2, s4]⟩
    replace m := map_mem_shiftedRootSet (s' * s)⁻¹ m
    obtain ⟨r, rfl⟩ := (s' * s).surjective r
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at m
    have m' : r ^ p ^ n ∈ shiftedRootSet p t ε 0 := by simpa [shiftedRootSet] using m
    obtain ⟨c, -, c1, c2⟩ := exists_root_of_unity_mul_of_pow_eq_pow (NeZero.ne (p ^ n)) ((map_pow ..).symm.trans (ra_mem.1 s1 _ m'))
    obtain ⟨c', -, c3, c4⟩ := exists_root_of_unity_mul_of_pow_eq_pow (NeZero.ne (p ^ n)) ((map_pow ..).symm.trans (ra_mem.1 s3 _ m'))
    rw [← AlgEquiv.mul_apply, show ⁅s, s'⁆ * (s' * s) = s * s' by group, AlgEquiv.mul_apply, AlgEquiv.mul_apply, c2, c4, map_mul, map_mul, c2, c4,
      (mem_Ge_iff_fixes_algebraic _ _).1 ((mem_geometric_iff_projection_eq_one o).2 ((X.M.ex _).2 ⟨a, s2.symm⟩)) _ c3, (mem_Ge_iff_fixes_algebraic _ _).1 ((mem_geometric_iff_projection_eq_one o).2 ((X.M.ex _).2 ⟨b, s4.symm⟩)) _ c1, mul_left_comm]) (cl n) m
  simpa using mul_mem d (nt_le_shiftedRootFixingSubgroup e (o.2.2.1.le (show j (δ⁻¹ * γ) = 1 by rw [map_mul, map_inv, u', u, inv_mul_cancel])))
end ProPGrothendieck.FourPuncturedLine
