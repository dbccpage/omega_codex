import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.OpenCurves
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.UnipotentGroupLaw
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {x y z : X.Ω} {M : IntermediateField (Qb p) X.Ω} {S S' : Set X.Ω} {V : X.ValuationRings}
def polesOfSet (M : IntermediateField (Qb p) X.Ω) (S : Set X.Ω) : Set (ValuationSubring M) := {W | (∀ c, algebraMap (Qb p) M c ∈ W) ∧ ∃ z : M, z.1 ∈ S ∧ z ∉ W}
def insertInvSubNat (x : X.Ω) (n : ℕ) : Set X.Ω := insert x ((fun a : ℕ => (x - X.c a)⁻¹) '' Set.Iio n)
theorem comap_not_mem_polesOfSet_iff (m : S ⊆ M) (v : IsPlaceTrivialOnConstants (Qb p) V) : V.comap (algebraMap M X.Ω) ∉ polesOfSet M S ↔ ∀ z ∈ S, z ∈ V :=
  ⟨fun h z o => by_contra fun n => h ⟨fun c => v.2 _ (isAlgebraic_algebraMap c), ⟨z, m o⟩, o, n⟩, fun h ⟨_, z, a, b⟩ => b (h z a)⟩
theorem curve_polesOfSet_of_finite (c : Cv M ∅) (f : S.Finite) : Cv M (polesOfSet M S) := by
  refine ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, (((f.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset (t := {x | x.1 ∈ S ∧ x ≠ 0}) fun _ h => h.1).biUnion
    fun x hx => (rationalPointDecomposition_holds _ _ _ ∅ ⊤ c).2.2 x hx.2).subset ?_⟩
  rintro W ⟨w, x, i, o⟩
  exact Set.mem_biUnion (x := x) ⟨i, fun z => o (z ▸ zero_mem _)⟩ ⟨w, fun z => o ((W.valuation_le_one_iff _).1 z.le)⟩
theorem map_mem_maxProPUnramifiedKernel_polesOfSet (m : S ⊆ M) (m' : S' ⊆ S) (g : X.Au) (h : ∀ z ∈ S', g z = z) (Γ : Ge M →* Ge M) (c : Continuous Γ) (e : ∀ u x, u.1 (g x) = g ((Γ u).1 x))
    {n : Ge M} (o : n ∈ MaxProPUnramifiedKernel M (polesOfSet M S) p) : Γ n ∈ MaxProPUnramifiedKernel M (polesOfSet M S') p := Subgroup.mem_sInf.2 fun U ⟨a, b, ⟨k, d⟩, f⟩ => Subgroup.mem_sInf.1 o (U.comap Γ) ⟨a.comap _, b.preimage c,
  exists_eq_pow_of_dvd_prime_pow Fact.out (by rw [← d, Subgroup.index_comap]; exact U.relIndex_dvd_index_of_normal _), fun V v r s i =>
    have w := Pl_Qb_iff_Pl_padic.2 (Pl_smul_valuationSubring (Pl_Qb_iff_Pl_padic.1 v) g⁻¹)
    f _ w ((comap_not_mem_polesOfSet_iff (m'.trans m) w).2 fun z t => (show g⁻¹ z = z from g.symm_apply_eq.2 (h z t).symm) ▸ apply_mem_smul_valuationSubring_iff.2 ((comap_not_mem_polesOfSet_iff m v).1 r z (m' t))) _
      (inertia_smul_of_intertwines g⁻¹ (fun x => g.eq_symm_apply.2 ((e ..).symm.trans (congrArg s.1 (g.apply_symm_apply x)))) i)⟩
theorem insertInvSubNat_subset (m : x ∈ M) (n : ℕ) : insertInvSubNat x n ⊆ M := by
  rintro _ (rfl | ⟨a, -, rfl⟩)
  exacts [m, inv_mem (sub_mem m (_root_.algebraMap_mem _ _))]
theorem nat_eq_of_valuation_lt_one_of_inv_notMem (v : IsPlaceTrivialOnConstants (Qb p) V) {a b : ℕ} (l : V.valuation (x - X.c a) < 1) (o : (x - X.c b)⁻¹ ∉ V) : a = b := by
  have := V.valuation.map_sub_lt ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr o)) l
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact Nat.cast_injective (sub_eq_zero.1 ((map_eq_zero X.c).1 (isAlgebraic_eq_zero_of_valuation_lt_one v (isAlgebraic_algebraMap _) this)))
theorem exists_kummer_class_roots_sub_const {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q] {h : Ge M →* Q} {n a : ℕ} (G : IsProPCurveGroup p (polesOfSet M (insertInvSubNat x n)) h) (t : Transcendental (Qb p) x) (m : x ∈ M) (o : a < n) :
    ∃ l : MetabelianPolynomialFunctions (PadicAlgCl p) Q, Ad' l ∧ ∀ u u', l.1 (h u) = l.1 (h u') → ∀ k r, r ^ p ^ k = x - X.c a → u.1 r = u'.1 r := by
  have := G.1.2.2.2.1
  have := charZero_ambientField (X := X)
  have z := (transcendental_sub_const_and_ne_zero (transcendental_sub_const_and_ne_zero t a).1 0).2
  obtain ⟨l, l1, l2, l3⟩ := exists_kummerCharacter_trivial_on_inertia (M := M) rootsOfUnity_holds ep_rootsOfUnity _ z fun s => s.1.commutes ⟨_, sub_mem m (_root_.algebraMap_mem _ _)⟩
  obtain ⟨L, c, e⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G l l1 (maxProPUnramifiedKernel_le_ker_of_inertia_trivial l l1 fun V v r => have r := (comap_not_mem_polesOfSet_iff (insertInvSubNat_subset m n) v).1 r
    l3 V v ((valuation_eq_one_iff_mem_and_inv_mem₁₁ z).2 ⟨sub_mem (r _ (.inl rfl)) (v.2 _ (isAlgebraic_algebraMap _)), r _ (.inr ⟨a, o, rfl⟩)⟩))
  have b : ∀ s q, algebraMap ℚ_[p] (PadicAlgCl p) (L (s * q)).toAdd = algebraMap ℚ_[p] _ (L s).toAdd + algebraMap ℚ_[p] _ (L q).toAdd := fun s q => by
    rw [map_mul, toAdd_mul, PadicInt.coe_add, map_add]
  refine ⟨⟨_, mu_ad ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp (continuous_toAdd.comp c))) b⟩, b, fun u u' f k r d => ?_⟩
  have : (L (h u)).toAdd = (L (h u')).toAdd := Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective f)
  rw [e, e] at this
  rw [(l2 u _).2 rfl k r d, (l2 u' _).2 this k r d]
theorem exists_inertia_moving_prime_pow_root (h : Transcendental (Qb p) z) (a : Qb p) : ∃ (V : X.ValuationRings) (s : Ge (adjoin (Qb p) (insert y {x}))) (n : ℕ), IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation (z - X.c a) < 1 ∧ FinitelyGeneratedFields.In V s.1 ∧
    ∀ r, r ^ p ^ n = z - X.c a → s.1 r ≠ r := by
  have := isAlgebraic_adjoin_transcendental h
  have := compactSpace_Ge (Qb p)⟮z⟯
  obtain ⟨V, s, v, l, i, k⟩ := exists_inertia_map_root_eq_zeta_mul h a
  let J := (MulAction.stabilizer (X.Ω ≃ₐ[(Qb p)⟮z⟯] X.Ω) y ⊓ MulAction.stabilizer _ x).comap (Ge (Qb p)⟮z⟯).subtype
  have := J.quotient_finite_of_isOpen (((isOpen_stabilizer_algEquiv _ y).inter (isOpen_stabilizer_algEquiv _ x)).preimage continuous_subtype_val)
  obtain ⟨n, n0, -, o⟩ := J.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite s
  obtain ⟨u, e⟩ := exists_geometric_eq_ringEquiv_of_fixes (M := adjoin (Qb p) (insert y {x})) (s ^ n).1.toRingEquiv fun w m =>
    adjoin_induction (Qb p) (p := fun w _ => (s ^ n).1 w = w) (by rintro _ (rfl | rfl); exacts [o.1, o.2]) (geometric_fixes_const _)
      (fun _ _ _ _ a b => by rw [map_add, a, b]) (fun _ _ a => by rw [map_inv₀, a]) (fun _ _ _ _ a b => by rw [map_mul, a, b]) m
  have j : ∀ n : ℕ, FinitelyGeneratedFields.In V (s ^ n).1 := fun n => by
    induction n with
    | zero => exact fun _ _ => by simp
    | succ n b => 
      intro w m
      have := V.valuation.map_add_lt (b (s.1 w) (by simpa using add_mem ((V.valuation_le_one_iff _).1 (i w m).le) m)) (i w m)
      rw [pow_succ]
      exact (congrArg V.valuation (sub_add_sub_cancel _ (s.1 w) w).symm).trans_lt this
  refine ⟨V, u, n, v, l, fun w m => e w ▸ j n w m, fun r r1 r2 => ?_⟩
  have := (pow_apply_of_eigenvector_const_mul s (k n r r1) n).symm.trans ((e r).symm.trans r2)
  rw [mul_eq_right₀ fun z => (transcendental_sub_const_and_ne_zero (transcendental_sub_const_and_ne_zero h a).1 0).2 (by rw [← r1, z, zero_pow (NeZero.ne _)]), map_eq_one_iff _ X.c.injective, (X.ep n).1.pow_eq_one_iff_dvd] at this
  exact (Nat.le_of_dvd n0 this).not_gt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
theorem openTargetSurjectionExamples_holds : OpenTargetSurjectionExamples := by
  intro p hq hp
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨X, x, hx⟩ : ∃ (X : ClosedCurveField p) (w : X.Ω), Transcendental (Qb p) w := by
    obtain ⟨ζ, hζ⟩ := (rootsOfUnity_holds p (Qb p)).1
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    refine ⟨{ Ω := AlgebraicClosure (RatFunc (Qb p)), dim := ?_, ζ := ζ, ep := hζ }, _, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
    simp
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ (2 * 2 + 1) - 1) two_pos
  have gn := (notMem_adjoin_and_gn_of_sq_eq_pow_sub_one hx hy).2
  obtain ⟨-, -, -, cv, -⟩ := f2_grp hp le_rfl gn
  have ti := fun z => exists_inertia_moving_prime_pow_root (x := x) (y := y) (z := z)
  have st : ∀ g : X.Au, g x = x → ∀ w ∈ adjoin (Qb p) (insert y {x}), g w ∈ adjoin (Qb p) (insert y {x}) := fun g e w m =>
    adjoin_induction (Qb p) (p := fun w _ => g w ∈ adjoin (Qb p) (insert y {x})) (by
      rintro _ (rfl | rfl)
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((map_pow g _ _).symm.trans (by rw [hy, map_sub, map_pow, e, map_one, ← hy])) with e | e <;> rw [e]
        exacts [subset_adjoin _ _ (.inl rfl), neg_mem (subset_adjoin _ _ (.inl rfl))]
      exact e.symm ▸ subset_adjoin _ _ (.inr rfl)) (fun c => c_res_eq_apply_c g c ▸ _root_.algebraMap_mem _ _)
      (fun _ _ _ _ a b => by simpa using add_mem a b) (fun _ _ a => by simpa using inv_mem a) (fun _ _ _ _ a b => by simpa using mul_mem a b) m
  have m : x ∈ adjoin (Qb p) (insert y {x}) := subset_adjoin _ _ (.inr rfl)
  generalize adjoin (Qb p) (insert y {x}) = M at gn cv ti st m
  have := cv.2.2.2.1
  have fi : ∀ n, (insertInvSubNat x n).Finite := fun n => ((Set.finite_Iio n).image _).insert _
  obtain ⟨Q, _, _, _, _, k, G⟩ := exists_isProPCurveGroup (curve_polesOfSet_of_finite cv (fi 7))
  have rt := fun (z : X.Ω) n => IsAlgClosed.exists_pow_nat_eq z (NeZero.pos (p ^ n))
  choose V s n v1 v2 v3 v4 using fun a : ℕ => ti x hx a
  have v5 : ∀ a : ℕ, (x - X.c a)⁻¹ ∉ V a := fun a => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (v2 a)).resolve_left (transcendental_sub_const_and_ne_zero (transcendental_sub_const_and_ne_zero hx a).1 0).2
  have ty : HasLargeGenusCuspType p (polesOfSet M (insertInvSubNat x 7)) k := ⟨0, 7, Fin.elim0, fun i => V i, linearIndependent_empty_type (ι := Fin 0), (·.elim0), fun i => ⟨v1 i,
    not_not.1 fun o => v5 i ((comap_not_mem_polesOfSet_iff (insertInvSubNat_subset m 7) (v1 i)).1 o _ (.inr ⟨i, i.2, rfl⟩)), fun j u _ e => Fin.ext (nat_eq_of_valuation_lt_one_of_inv_notMem (v1 i) (v2 i) fun o => v5 j (e.le
      ((congrArg (· ∈ V i) (u.commutes ⟨_, insertInvSubNat_subset m 7 (.inr ⟨j, j.2, rfl⟩)⟩)).mpr o)))⟩, .inl ⟨by omega, le_rfl⟩⟩
  have op : k.ker ≠ MaxProPUnramifiedKernel M ∅ p ∧ ∀ t, M ≠ adjoin (Qb p) {t} := ⟨fun e => by
    obtain ⟨l, -, b⟩ := exists_kummer_class_roots_sub_const G hx m (show 0 < 7 by omega)
    obtain ⟨r, d⟩ := rt (x - X.c (0 : ℕ)) (n 0)
    exact v4 0 r d (b _ 1 (by rw [e.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 _ (v1 0) id _ (v3 0)), map_one]) _ r d), by
    rintro t rfl
    obtain ⟨_, _, _, e⟩ := gn
    rw [(w63_G0 _ _).2 ⟨AdjoinSimple.gen _ t, lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)⟩] at e
    omega⟩
  refine ⟨fun H => ?_, fun H => ?_⟩
  · obtain ⟨P, _, _, _, _, h, G'⟩ := exists_isProPCurveGroup (curve_polesOfSet_of_finite cv (fi 8))
    obtain ⟨ψ, c, f⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G' k G.2.1 fun u o => G.2.2.2.ge (map_mem_maxProPUnramifiedKernel_polesOfSet (insertInvSubNat_subset m 8) (Set.insert_subset_insert (Set.image_mono (Set.Iio_subset_Iio (by omega)))) 1 (fun _ _ => rfl)
      (.id _) continuous_id (fun _ _ => rfl) o)
    obtain ⟨l, a, b⟩ := exists_kummer_class_roots_sub_const G' hx m (show 7 < 8 by omega)
    obtain ⟨j, -, e⟩ := H p X.Ω P Q M M _ _ h k (fun q => muE (ψ q)) _ hp G' G ty (fun _ _ => mu_mu (map_mul ψ _ _).symm) (fun l => (continuous_metabelianPolynomialFunctions l).comp c)
      (fun l _ o => Subtype.ext (funext (G.2.2.1.forall.2 fun u => f u ▸ o (h u)))) (fun _ => Iff.rfl) rfl op (mu_inv G'.2.2.1 ψ id (fun _ _ => rfl) f) _ (continuous_metabelianPolynomialFunctions l) a
    obtain ⟨r, d⟩ := rt (x - X.c (7 : ℕ)) (n 7)
    refine v4 7 r d (b _ 1 ?_ _ r d)
    rw [← e, ← e, f, f, map_one, G.2.2.2.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 _ (v1 7) ((comap_not_mem_polesOfSet_iff (insertInvSubNat_subset m 7) (v1 7)).2 ?_) _ (v3 7))]
    rintro _ (rfl | ⟨a, o, rfl⟩)
    · simpa using add_mem (((V 7).valuation_le_one_iff _).1 (v2 7).le) ((v1 7).2 (X.c (7 : ℕ)) (isAlgebraic_algebraMap _))
    · exact by_contra fun t => o.ne' (nat_eq_of_valuation_lt_one_of_inv_notMem (v1 7) (v2 7) t)
  have u2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_iff.2 (by exact_mod_cast PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hq Nat.prime_two).2 hp))
  obtain ⟨σ, hσ⟩ := padicCyclotomicChar_surjective X u2.unit
  obtain ⟨g, gt, rfl⟩ := exists_apply_eq_self_and_res_eq hx σ
  have hg : ∀ a j, a ^ p ^ j = 1 → g (X.c a) = X.c (a ^ 2) := fun a j o => by
    rw [← c_res_eq_apply_c, padicCyclotomicChar_bar j a o, hσ, u2.unit_spec, ← Nat.cast_two, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ o]
  obtain ⟨Γ, c, e⟩ := exists_continuous_galoisGroup_hom_of_mapsTo g (st g gt)
  obtain ⟨Γ', -, e'⟩ := exists_continuous_galoisGroup_hom_of_mapsTo g⁻¹ (st g⁻¹ (g.symm_apply_eq.2 gt.symm))
  obtain ⟨φ, c', f⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G (k.comp Γ) (G.2.1.comp c) fun u o => G.2.2.2.ge (map_mem_maxProPUnramifiedKernel_polesOfSet (insertInvSubNat_subset m 7) le_rfl g (by rintro _ (rfl | ⟨a, -, rfl⟩) <;> simp [gt]) Γ c e o)
  have su : Function.Surjective φ := G.2.2.1.forall.2 fun u => ⟨_, (f (Γ' u)).trans (congrArg k (Subtype.ext (AlgEquiv.ext fun x => g.injective ((e ..).symm.trans
    (g.symm_apply_eq.1 ((e' ..).symm.trans (congrArg u.1 (g.symm_apply_apply x))))))))⟩
  obtain ⟨j, ⟨θ, ψ, a, b, d⟩, -⟩ := H p X.Ω Q Q M M _ _ k k (fun q => muE (φ q)) _ hp G G ty (fun _ _ => mu_mu (map_mul φ _ _).symm) (fun l => (continuous_metabelianPolynomialFunctions l).comp c')
    (fun l _ o => Subtype.ext (funext (su.forall.2 o))) (fun _ => Iff.rfl) rfl op
  obtain ⟨Δ, -, q⟩ := exists_continuous_galoisGroup_hom_of_mapsTo (M := M) (θ.restrictScalars ℚ_[p]) fun x o => (a ⟨x, o⟩).symm ▸ (j ⟨x, o⟩).2
  have R : ∀ i : ℕ, i < 7 → ∃ c, X.c c * (x - i) = (θ x - i) ^ 2 := fun i o => by
    have z := (transcendental_sub_const_and_ne_zero (transcendental_sub_const_and_ne_zero hx i).1 0).2
    refine (isAlgebraic_Qb_iff_mem_Cs.1 (by_contra fun t : Transcendental (Qb p) (θ (x - X.c i) ^ 2 / g (x - X.c i)) => ?_)).imp fun c w => by
      simpa [gt] using (eq_div_iff ((map_ne_zero g).2 z)).1 w
    obtain ⟨-, u, N, -, -, -, w⟩ := ti _ t 0
    obtain ⟨l, l1, l2⟩ := exists_kummer_class_roots_sub_const G hx m o
    obtain ⟨r, r1⟩ := rt (x - X.c i) N
    obtain ⟨c, c1, c2⟩ := exists_rootOfUnity_mul_of_map_pow_eq (Γ u) (y := r) (m := N) (r1 ▸ (Γ u).1.commutes ⟨_, sub_mem m (_root_.algebraMap_mem _ _)⟩)
    have c0 : X.c c ≠ 0 := (map_ne_zero _).2 fun z => by simp [z, NeZero.ne p] at c1
    refine w (θ r ^ 2 / g r) (by rw [div_pow, pow_right_comm, ← map_pow, ← map_pow g, r1, map_zero, sub_zero]) ?_
    rw [map_div₀, map_pow, e, show u.1 (θ r) = θ _ from q u r, ← l2 (Γ u) (Δ u) ((congrArg l.1 (f u)).symm.trans ((d l l1 _).trans (congrArg l.1 (b u _ (q u))))) N r r1, c2, map_mul, map_mul,
      hg c N c1, show θ (X.c c) = X.c c from θ.commutes c, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ c0)]
  obtain ⟨c, hc⟩ := R 0 (by omega)
  obtain ⟨d, hd⟩ := R 1 (by omega)
  have t : Transcendental (Qb p) (θ x) := fun o => hx ((isAlgebraic_algHom_iff θ.toAlgHom θ.injective).1 o)
  have P : Polynomial.C c * (Polynomial.X - 1) ^ 2 - Polynomial.C d * (Polynomial.X ^ 2 - Polynomial.C c) = 0 := by_contra fun n => t ⟨_, n, by
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_one]
    show X.c c * _ - X.c d * (_ - X.c c) = 0
    push_cast at hc hd
    linear_combination X.c d * hc - X.c c * hd⟩
  have E := fun a => congrArg (Polynomial.eval a) P
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at E
  obtain rfl : c = 0 := by linear_combination (E (-1) - E 1) / 4
  exact (transcendental_sub_const_and_ne_zero t 0).2 (by simpa using hc.symm)
end ProPGrothendieck.HyperbolicCurves
