import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem km_iff_apply_eq_rootOfUnityPadicPow_mul {r : ℕ → X.Ω} {s : X.Au} {a : ℤ_[p]} : X.Km r s a ↔ ∀ m, s (r m) = X.c (rootOfUnityPadicPow X m a) * r m := by simp only [ClosedCurveField.Km, rootOfUnityPadicPow, map_pow]
theorem rootOfUnityPadicPow_add (m : ℕ) (a b : ℤ_[p]) : rootOfUnityPadicPow X m (a + b) = rootOfUnityPadicPow X m a * rootOfUnityPadicPow X m b := by
  simpa [mul_comm] using rootOfUnityPadicPow_add_cyclotomicChar_mul (X := X) m a b 1
theorem rootOfUnityPadicPow_int_mul (m : ℕ) (k : ℤ) (a : ℤ_[p]) : rootOfUnityPadicPow X m (k * a) = rootOfUnityPadicPow X m a ^ k := by
  have n := rootOfUnityPadicPow_ne (X := X) m a
  induction k using Int.induction_on with
  | zero => simp [rootOfUnityPadicPow_zero]
  | succ i ih => rw [zpow_add_one₀ n, ← ih, ← rootOfUnityPadicPow_add]; congr 1; push_cast; ring
  | pred i ih => rw [zpow_sub_one₀ n, ← ih, eq_mul_inv_iff_mul_eq₀ n, ← rootOfUnityPadicPow_add]; congr 1; push_cast; ring
theorem rootOfUnityPadicPow_one (m : ℕ) : rootOfUnityPadicPow X m 1 = X.ζ m := by
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
  conv_rhs => rw [← pow_one (X.ζ m)]
  rw [rootOfUnityPadicPow, primitiveRoot_pow_eq_pow_iff_zmod₃ (X.ep m).1 (prime_pow_ne_zero₂ m)]
  simp
theorem rootTower_add_pow_pow {r : ℕ → X.Ω} (h : ∀ m, r (m + 1) ^ p = r m) (k j : ℕ) : r (k + j) ^ p ^ j = r k := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, ← add_assoc, h, ih]
theorem rootTower_pow_pow_eq_initial {r : ℕ → X.Ω} (h : ∀ m, r (m + 1) ^ p = r m) (m : ℕ) : r m ^ p ^ m = r 0 := by simpa using rootTower_add_pow_pow h 0 m
theorem rootTower_ne_zero {r : ℕ → X.Ω} (h : ∀ m, r (m + 1) ^ p = r m) (z : r 0 ≠ 0) (m : ℕ) : r m ≠ 0 := fun e => z (by rw [← rootTower_pow_pow_eq_initial h m, e, zero_pow (prime_pow_ne_zero₂ m)])
theorem exists_rootTower (w : X.Ω) : ∃ r : ℕ → X.Ω, r 0 = w ∧ ∀ m, r (m + 1) ^ p = r m := by
  choose f hf using fun x : X.Ω => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  exact ⟨fun m => f^[m] w, rfl, fun m => by simp only [Function.iterate_succ_apply', hf]⟩
theorem existsUnique_km_of_fixed {r : ℕ → X.Ω} (h : ∀ m, r (m + 1) ^ p = r m) (z : r 0 ≠ 0) {s : X.Au} (hs : s (r 0) = r 0) : ∃! x, X.Km r s x := by
  have n := rootTower_ne_zero h z
  have pr := fun m => (X.ep m).1.map_of_injective X.c.injective
  have mv : ∀ m, ∃ i : ℕ, s (r m) = X.c (X.ζ m) ^ i * r m := fun m => by
    have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
    obtain ⟨i, -, e⟩ := (pr m).eq_pow_of_pow_eq_one (ξ := s (r m) / r m) (by rw [div_pow, ← map_pow, rootTower_pow_pow_eq_initial h, hs, div_self z])
    exact ⟨i, by rw [e, div_mul_cancel₀ _ (n m)]⟩
  choose f hf using mv
  have d : ∀ i, (p : ℤ) ^ i ∣ (f (i + 1) : ℤ) - f i := fun i => by
    have := congrArg (· ^ p) (hf (i + 1))
    simp only [← map_pow, mul_pow, h, hf i] at this
    rw [pow_right_comm, (X.ep i).2, mul_left_inj' (n i), map_pow, map_pow, primitiveRoot_pow_eq_pow_iff_zmod₃ (pr i) (prime_pow_ne_zero₂ i), ZMod.natCast_eq_natCast_iff] at this
    exact_mod_cast this.dvd
  obtain ⟨a, ha⟩ : ∃ a : ℤ_[p], ∀ m, PadicInt.toZModPow m a = (f m : ℤ) := ⟨_, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun i => f i) p d⟩
  refine existsUnique_of_exists_of_unique ⟨a, fun m => ?_⟩ fun a b u v => rootOfUnityPadicPow_inj (X := X) fun m =>
    X.c.injective (mul_right_cancel₀ (n m) ((km_iff_apply_eq_rootOfUnityPadicPow_mul.1 u m).symm.trans (km_iff_apply_eq_rootOfUnityPadicPow_mul.1 v m)))
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
  rw [ha, hf, mul_left_inj' (n m), primitiveRoot_pow_eq_pow_iff_zmod₃ (pr m) (prime_pow_ne_zero₂ m)]
  simp
theorem km_mul_add {r : ℕ → X.Ω} {s s' : X.Au} (hs : ∀ a, s (X.c a) = X.c a) {x x' : ℤ_[p]} (h : X.Km r s x) (k : X.Km r s' x') : X.Km r (s * s') (x + x') :=
  km_iff_apply_eq_rootOfUnityPadicPow_mul.2 fun m => by rw [AlgEquiv.mul_apply, km_iff_apply_eq_rootOfUnityPadicPow_mul.1 k, map_mul, hs, km_iff_apply_eq_rootOfUnityPadicPow_mul.1 h, rootOfUnityPadicPow_add, map_mul]; ring
theorem km_pow_nat_mul {r : ℕ → X.Ω} {s : X.Au} (hs : ∀ a, s (X.c a) = X.c a) {x : ℤ_[p]} (h : X.Km r s x) (n : ℕ) : X.Km r (s ^ n) (n * x) := by
  induction n with
  | zero => exact km_iff_apply_eq_rootOfUnityPadicPow_mul.2 fun m => by simp [rootOfUnityPadicPow_zero]
  | succ n ih => rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]; exact km_mul_add hs h ih
variable (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2)
include ev hp
theorem inertia_fixes_root_of_unit₃ {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {s : X.Au} (hs : ∀ a, s (X.c a) = X.c a) (e : s • V = V) {y : X.Ω} {n : ℕ} (n0 : n ≠ 0) (u : V.valuation (y ^ n) = 1)
    (f : s (y ^ n) = y ^ n) : s y = y := by
  obtain ⟨m, z⟩ := (valuation_eq_one_iff_mem_and_ev_ne_zero v (f := y)).1 (by rwa [map_pow, pow_eq_one_iff_of_nonneg zero_le n0] at u)
  have g := ev_smul_apply_of_fixes_c v hs m
  have k := (apply_mem_smul_valuationSubring_iff (s := s)).2 m
  rw [e] at g k
  exact bas_eq_of_pow ev hp v k m n0 (by rw [← map_pow, f]) g z
theorem apply_eq_pow_mul_of_valuation_pow_eq {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {s : X.Au} (hs : ∀ a, s (X.c a) = X.c a) (e : s • V = V) {x y ξ : X.Ω} {n : ℕ} (n0 : n ≠ 0) {k : ℤ} (x0 : x ≠ 0)
    (u : V.valuation (y ^ n) = V.valuation (x ^ n) ^ k) (f : s (y ^ n) = y ^ n) (g : s (x ^ n) = x ^ n) (h : s x = ξ * x) : s y = ξ ^ k * y := by
  have q : (y / x ^ k) ^ n = y ^ n / (x ^ n) ^ k := by rw [div_pow, ← zpow_natCast (x ^ k), ← zpow_natCast x, ← zpow_mul, ← zpow_mul, mul_comm]
  have := inertia_fixes_root_of_unit₃ ev hp v hs e (y := y / x ^ k) n0 (by rw [q, map_div₀, u, map_zpow₀, div_self (zpow_ne_zero _ (by simp [x0]))]) (by rw [q, map_div₀, map_zpow₀, f, g])
  rw [map_div₀, div_eq_iff ((map_ne_zero s).2 (zpow_ne_zero k x0)), map_zpow₀, h, mul_zpow] at this
  have := zpow_ne_zero k x0
  rw [‹s y = _›]; field_simp
theorem forall_fx_apply_eq_iff_mem {t : X.Ω} (ht : Transcendental (Qb p) t) {M : IntermediateField (Qb p) X.Ω} (m : t ∈ M) (f : X.Ω) : (∀ s ∈ X.PointwiseFixingSubgroup M, s f = f) ↔ f ∈ M :=
  forall_Fx_apply_eq_iff_mem_field ev hp ht (F := M.restrictScalars ℚ_[p]) m f
theorem exists_fg_intermediateField_fx_eq {t : X.Ω} {J : Subgroup X.Au} (ht : Transcendental (Qb p) t) (h : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (g : AutomorphismCondition X (· ∈ J)) : J.relIndex (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) ≠ 0 ∧
    ∃ L : IntermediateField (Qb p) X.Ω, L.FG ∧ X.PointwiseFixingSubgroup L = J ∧ (L : Set X.Ω) = {x | ∀ s ∈ J, s x = x} ∧ ∀ M : IntermediateField (Qb p) X.Ω, t ∈ M → X.PointwiseFixingSubgroup M = J → M = L := by
  obtain ⟨S, fs, g⟩ := g
  obtain ⟨T, ft, e, -⟩ := exists_finite_eq_Fx_union ev hp ht (Set.mem_insert t X.ConstantField₃) fs (U := J) (fun s a => g s (Fx_le_Fx_of_subset
    (Set.union_subset Set.subset_union_right ((Set.subset_insert _ _).trans Set.subset_union_left)) a)) h
  have m : t ∈ adjoin (Qb p) (insert t T) := subset_adjoin _ _ (.inl rfl)
  have k : X.PointwiseFixingSubgroup (adjoin (Qb p) (insert t T)) = J := by rw [Fx_adjoin_Qb_eq_Fx_union_Cs, e, Set.insert_union, Set.insert_union, Set.union_comm]
  refine ⟨?_, _, fg_adjoin_of_finite (ft.insert t), k, Set.ext fun x => k ▸ (forall_fx_apply_eq_iff_mem ev hp ht m x).symm, fun M a b => SetLike.ext fun x => ?_⟩
  · rw [e, Fx_union_eq_inf, Subgroup.inf_relIndex_left]
    exact (finiteIndex_Fx_subgroupOf ev hp ht (Fx_le_Fx_of_subset (by simp)) ft).index_ne_zero
  · rw [← forall_fx_apply_eq_iff_mem ev hp ht m, ← forall_fx_apply_eq_iff_mem ev hp ht a, k, b]
omit ev hp in
theorem kummerCocyclesFixedFields_of_hypothesis : W0 → KummerCocyclesFixedFields := fun w p _ X hp => by
  have ev : PlaceValuesAndConjugacy := w.2.2.2.2.2.2.1
  refine ⟨exists_rootTower, fun r z h s hs => ?_, fun t J => exists_fg_intermediateField_fx_eq ev hp⟩
  obtain ⟨a, b⟩ := mem_Fx_insert_Cs_iff.1 hs
  refine ⟨existsUnique_km_of_fixed h z a, fun _ _ _ => km_mul_add b, fun _ n k => km_pow_nat_mul b k n, fun r' V k x h' f v e u g => km_iff_apply_eq_rootOfUnityPadicPow_mul.2 fun m => ?_⟩
  rw [rootOfUnityPadicPow_int_mul, map_zpow₀]
  exact apply_eq_pow_mul_of_valuation_pow_eq ev hp v b e (prime_pow_ne_zero₂ m) (rootTower_ne_zero h z m) (by rwa [rootTower_pow_pow_eq_initial h, rootTower_pow_pow_eq_initial h']) (by rwa [rootTower_pow_pow_eq_initial h']) (by rwa [rootTower_pow_pow_eq_initial h]) (km_iff_apply_eq_rootOfUnityPadicPow_mul.1 g m)
end ProPGrothendieck.PadicSimpsonCocycles
