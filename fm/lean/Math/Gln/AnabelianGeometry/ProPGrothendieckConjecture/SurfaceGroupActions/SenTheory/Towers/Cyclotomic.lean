import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.CyclotomicNorms
import Mathlib.RingTheory.ZMod.UnitsCyclic

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]

theorem smul_eq_self_of_pow_smul_eq_of_smul_sub_eq {G E : Type*} [Group G] [Ring E] [IsAddTorsionFree E] [MulSemiringAction G E] (g : G) (y : E) {n : ℕ} (hn : 0 < n)
    (h : g ^ n • y = y) (hz : g • (g • y - y) = g • y - y) : g • y = y := by
  have key : ∀ m : ℕ, g ^ m • y = y + m • (g • y - y) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, ih, smul_add, smul_comm g m, hz, succ_nsmul]; abel
  have := key n
  rw [h, left_eq_add] at this
  exact sub_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hn.ne')

theorem exists_pow_smul_eq_of_isIntegral {F L : Type*} [Field F] [Field L] [Algebra F L] (g : L ≃ₐ[F] L) {y : L} (hy : IsIntegral F y) : ∃ n, 0 < n ∧ g ^ n • y = y := by
  have : Set.MapsTo (fun n : ℕ => g ^ n • y) Set.univ ((minpoly F y).rootSet L) := fun n _ => by
    rw [mem_rootSet_of_ne (minpoly.ne_zero hy)]
    change aeval ((g ^ n) y) _ = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨a, -, b, -, hab, h⟩ := Set.infinite_univ.exists_lt_map_eq_of_mapsTo this (rootSet_finite _ _)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  refine ⟨c + 1, c.succ_pos, ?_⟩
  rw [add_assoc, pow_add, mul_smul] at h
  exact (smul_left_cancel _ h).symm

theorem apply_rootOfUnity_eq_pow_padicCyclotomicChar {g : padicAbsGaloisGroup p} {c j : ℕ} (hg : (padicCyclotomicChar g : ℤ_[p]) = c) {μ : Qb p} (h : μ ^ p ^ j = 1) : g μ = μ ^ c := by
  rw [padicCyclotomicChar_bar j μ h, hg, map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ h]

abbrev padicCyclotomicTower (p : ℕ) [Fact p.Prime] : IntermediateField ℚ_[p] (Qb p) := fixedField (padicCyclotomicChar (p := p)).ker

theorem rootOfUnity_mem_padicCyclotomicTower {j : ℕ} {μ : Qb p} (h : μ ^ p ^ j = 1) : μ ∈ padicCyclotomicTower p := by
  rw [mem_fixedField_iff]
  intro s hs
  rw [apply_rootOfUnity_eq_pow_padicCyclotomicChar (c := 1) (by rw [MonoidHom.mem_ker.1 hs]; simp) h, pow_one]

theorem apply_mem_padicCyclotomicTower (g : padicAbsGaloisGroup p) {x : Qb p} (h : x ∈ padicCyclotomicTower p) : g x ∈ padicCyclotomicTower p := by
  rw [mem_fixedField_iff] at h ⊢
  intro s hs
  have := h (g⁻¹ * s * g) (by rw [MonoidHom.mem_ker] at hs ⊢; simp [hs])
  conv_rhs => rw [← this]
  simp

theorem exists_mem_adjoin_zeta_of_mem_padicCyclotomicTower (X : ClosedCurveField p) (k : ℕ) {f : Qb p} (hf : f ∈ padicCyclotomicTower p) : ∃ m, k ≤ m ∧ f ∈ ℚ_[p]⟮X.ζ m⟯ := by
  have mono : Monotone fun m => ℚ_[p]⟮X.ζ m⟯ := monotone_nat_of_le_succ fun m => by
    rw [adjoin_simple_le_iff, ← (X.ep m).2]
    exact pow_mem (mem_adjoin_simple_self _ _) _
  have h1 : f ∈ ⨆ m, ℚ_[p]⟮X.ζ m⟯ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ m, ℚ_[p]⟮X.ζ m⟯)]
    rw [mem_fixedField_iff] at hf ⊢
    intro s hs
    refine hf s (MonoidHom.mem_ker.2 (Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)))
    have h2 : s (X.ζ m) = X.ζ m := (mem_fixingSubgroup_iff _ _).1 hs _ (le_iSup (fun m => ℚ_[p]⟮X.ζ m⟯) m (mem_adjoin_simple_self _ _))
    rw [padicCyclotomicChar_bar m _ (X.ep m).1.pow_eq_one] at h2
    have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have h3 := (X.ep m).1.isOfFinOrder (NeZero.ne _)
    have h4 := h3.pow_eq_pow_iff_modEq.1 (h2.trans (pow_one _).symm)
    rw [← (X.ep m).1.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h4
    simpa using h4
  rw [← SetLike.mem_coe, coe_iSup_of_directed mono.directed_le, Set.mem_iUnion] at h1
  obtain ⟨m, hm⟩ := h1
  exact ⟨max k m, le_max_left _ _, mono (le_max_right _ _) hm⟩

def isFixedAddCoboundary (g : padicAbsGaloisGroup p) (f : Qb p) (c : ℝ) : Prop := ∃ a ∈ padicCyclotomicTower p, ∃ y ∈ padicCyclotomicTower p, g a = a ∧ f = a + (g y - y) ∧ ‖a‖ ≤ c ∧ ‖y‖ ≤ c

theorem isFixedAddCoboundary_add {g : padicAbsGaloisGroup p} {f f' : Qb p} {c : ℝ} (h : isFixedAddCoboundary g f c) (h' : isFixedAddCoboundary g f' c) : isFixedAddCoboundary g (f + f') c := by
  obtain ⟨a, ha, y, hy, h1, rfl, h2, h3⟩ := h
  obtain ⟨a', ha', y', hy', h1', rfl, h2', h3'⟩ := h'
  refine ⟨a + a', add_mem ha ha', y + y', add_mem hy hy', by rw [map_add, h1, h1'], by rw [map_add]; ring, ?_, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 h2')
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h3 h3')

theorem isFixedAddCoboundary_mul {g : padicAbsGaloisGroup p} {f u : Qb p} {c d : ℝ} (h : isFixedAddCoboundary g f c) (hu : u ∈ padicCyclotomicTower p) (hg : g u = u) (hd : ‖u‖ * c ≤ d) : isFixedAddCoboundary g (u * f) d := by
  obtain ⟨a, ha, y, hy, h1, rfl, h2, h3⟩ := h
  refine ⟨u * a, mul_mem hu ha, u * y, mul_mem hu hy, by rw [map_mul, h1, hg], by rw [map_mul, hg]; ring, ?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans hd
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans hd

theorem isFixedAddCoboundary_pow_sub (g : padicAbsGaloisGroup p) {z : Qb p} (hz : z ∈ padicCyclotomicTower p) (n : ℕ) : isFixedAddCoboundary g ((g ^ n) z - z) ‖z‖ := by
  induction n with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    have h : isFixedAddCoboundary g (g ((g ^ n) z) - (g ^ n) z) ‖z‖ :=
      ⟨0, zero_mem _, _, apply_mem_padicCyclotomicTower _ hz, by simp, (zero_add _).symm, by simp, (isom_bar _ _).le⟩
    have := isFixedAddCoboundary_add h ih
    rwa [sub_add_sub_cancel, ← AlgEquiv.mul_apply, ← pow_succ'] at this

theorem norm_primitiveRoot_sub_one_bounds₂ (h2 : p ≠ 2) {ζ : Qb p} {k : ℕ} (hk : 1 ≤ k) (hζ : IsPrimitiveRoot ζ (p ^ k)) :
    0 < ‖ζ - 1‖ ∧ ‖ζ - 1‖ < 1 ∧ ‖ζ - 1‖⁻¹ ≤ √p := by
  have h := norm_primitiveRoot_sub_one_pow₂ hk hζ
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have e2 : 2 ≤ p ^ (k - 1) * (p - 1) := by
    have := hp.out.two_le
    exact le_mul_of_one_le_of_le (Nat.one_le_pow _ _ hp.out.pos) (by omega)
  have r0 : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (hζ.sub_one_ne_zero (Nat.one_lt_pow (by omega) hp.out.one_lt))
  have r1 : ‖ζ - 1‖ < 1 := by
    by_contra h'
    have := one_le_pow₀ (not_lt.1 h') (n := p ^ (k - 1) * (p - 1))
    rw [h] at this
    exact absurd (inv_lt_one_of_one_lt₀ p1) (not_lt.2 this)
  refine ⟨r0, r1, Real.le_sqrt_of_sq_le ?_⟩
  rw [inv_pow, inv_le_comm₀ (by positivity) (by positivity), ← h]
  exact pow_le_pow_of_le_one r0.le r1.le e2

theorem D_root (h2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) {g : padicAbsGaloisGroup p} (hg : (padicCyclotomicChar g : ℤ_[p]) = 1 + p ^ k) (j : ℕ) {μ : Qb p} (h : μ ^ p ^ j = 1) :
    (j ≤ k → g μ = μ) ∧ isFixedAddCoboundary g μ √p := by
  have hg' : (padicCyclotomicChar g : ℤ_[p]) = (1 + p ^ k : ℕ) := by rw [hg]; simp
  have fx : ∀ {j : ℕ} {μ : Qb p}, μ ^ p ^ j = 1 → j ≤ k → g μ = μ := by
    intro j μ h hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [apply_rootOfUnity_eq_pow_padicCyclotomicChar hg' h, pow_add, pow_add, pow_mul, h]
    simp
  have n1 : ‖μ‖ = 1 := AbsoluteGrothendieck.GaussFields.H1.af1_norm_root_one (pow_ne_zero _ hp.out.ne_zero) h
  refine ⟨fx h, ?_⟩
  have base : ∀ {j : ℕ}, μ ^ p ^ j = 1 → j ≤ k → isFixedAddCoboundary g μ √p := fun h hj =>
    ⟨μ, rootOfUnity_mem_padicCyclotomicTower h, 0, zero_mem _, fx h hj, by simp, by rw [n1]; exact Real.one_le_sqrt.2 (by exact_mod_cast hp.out.pos), by simp⟩
  induction j with
  | zero => exact base h k.zero_le
  | succ j ih =>
    by_cases h1 : μ ^ p ^ j = 1
    · exact ih h1
    by_cases hj : j + 1 ≤ k
    · exact base h hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
    have w1 : (μ ^ p ^ (k + i)) ^ p ^ 1 = 1 := by rw [← pow_mul, ← pow_add, h]
    have w2 : IsPrimitiveRoot (μ ^ p ^ (k + i)) (p ^ 1) := by
      rw [pow_one] at w1 ⊢
      have := IsPrimitiveRoot.orderOf (μ ^ p ^ (k + i))
      rwa [orderOf_eq_prime w1 h1] at this
    obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℕ) (u := p ^ k) (v := p) hp.out (dvd_pow_self _ (by omega)) (by
      have := hp.out.two_le
      rw [Nat.cast_id, ← pow_succ', ← pow_succ, ← pow_mul]
      have : 3 ≤ p := by omega
      exact pow_dvd_pow _ (by nlinarith)) 1 i
    have a1 : (g ^ p ^ i) μ = μ * μ ^ p ^ (k + i) := by
      rw [apply_rootOfUnity_eq_pow_padicCyclotomicChar (c := 1 + p ^ (k + i) + p ^ (k + i + 1) * y) _ h, pow_add, pow_add, pow_mul, h, one_pow, pow_one, mul_one]
      rw [map_pow, Units.val_pow_eq_pow_val, hg', ← Nat.cast_pow]
      congr 1
      rw [mul_one, Nat.cast_id] at hy
      rw [hy]
      ring
    obtain ⟨r0, -, r2⟩ := norm_primitiveRoot_sub_one_bounds₂ h2 le_rfl w2
    have := isFixedAddCoboundary_mul (isFixedAddCoboundary_pow_sub g (rootOfUnity_mem_padicCyclotomicTower h) (p ^ i)) (u := (μ ^ p ^ (k + i) - 1)⁻¹) (d := √p) (inv_mem (sub_mem (rootOfUnity_mem_padicCyclotomicTower w1) (one_mem _)))
      (by rw [map_inv₀, map_sub, map_one, fx w1 hk]) (by rwa [n1, mul_one, norm_inv])
    rwa [a1, ← mul_sub_one, mul_comm μ, inv_mul_cancel_left₀ (norm_pos_iff.1 r0)] at this

theorem isFixedAddCoboundary_of_mem_padicCyclotomicTower (h2 : p ≠ 2) (X : ClosedCurveField p) {k : ℕ} (hk : 1 ≤ k) {g : padicAbsGaloisGroup p} (hg : (padicCyclotomicChar g : ℤ_[p]) = 1 + p ^ k) {f : Qb p} (hf : f ∈ padicCyclotomicTower p) :
    isFixedAddCoboundary g f (p * ‖f‖) := by
  have one : ∀ f ∈ padicCyclotomicTower p, ‖f‖ ≤ 1 → isFixedAddCoboundary g f √p := by
    intro f hf h1
    obtain ⟨m, hm, hf'⟩ := exists_mem_adjoin_zeta_of_mem_padicCyclotomicTower X 1 hf
    obtain ⟨q, rfl⟩ := (cyclotomic_norm_eq_zpow_and_integers hm (X.ep m).1 hf').2 h1
    clear hf hf' h1
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [eval₂_add]; exact isFixedAddCoboundary_add hq hr
    | monomial n a =>
      rw [eval₂_monomial]
      refine isFixedAddCoboundary_mul (D_root h2 hk hg m (by rw [← pow_mul, mul_comm, pow_mul, (X.ep m).1.pow_eq_one, one_pow])).2
        (IntermediateField.algebraMap_mem _ _) (g.commutes _) (mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_)
      rw [RingHom.comp_apply, norm_algebraMap']
      exact a.2
  by_cases f0 : f = 0
  · subst f0
    exact ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp, by simp, by simp⟩
  obtain ⟨r0, r1, r2⟩ := norm_primitiveRoot_sub_one_bounds₂ h2 hk (X.ep k).1
  obtain ⟨n, n1, n2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 f0) ((one_lt_inv₀ r0).2 r1)
  have u1 : (X.ζ k - 1)⁻¹ ^ (n + 1) ∈ padicCyclotomicTower p := zpow_mem (inv_mem (sub_mem (rootOfUnity_mem_padicCyclotomicTower (X.ep k).1.pow_eq_one) (one_mem _))) _
  have u0 : (X.ζ k - 1)⁻¹ ^ (n + 1) ≠ 0 := zpow_ne_zero _ (inv_ne_zero (norm_pos_iff.1 r0))
  have := isFixedAddCoboundary_mul (one _ (mul_mem (inv_mem u1) hf) ?_) u1 (d := p * ‖f‖)
    (by rw [map_zpow₀, map_inv₀, map_sub, map_one, (D_root h2 hk hg k (X.ep k).1.pow_eq_one).1 le_rfl]) ?_
  · rwa [mul_inv_cancel_left₀ u0] at this
  · rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 u0), mul_one, norm_zpow, norm_inv]
    exact n2
  · rw [norm_zpow, norm_inv, zpow_add_one₀ (by positivity), mul_assoc, mul_comm (p : ℝ)]
    refine mul_le_mul n1.le ?_ (by positivity) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_right r2 (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt (by positivity)).le

theorem cyclic_auxiliary_statement_holds : CyclotomicTowerNorms := by
  intro p _ X h2 k hk
  refine ⟨(cyclotomic_uniformizer_and_integers p X h2 k hk).1, (cyclotomic_uniformizer_and_integers p X h2 k hk).2, fun g hg => ⟨fun f hf M hM => ?_, fun y _ hy => ?_⟩⟩
  · obtain ⟨a, ha, y, hy, h1, h3, h4, h5⟩ := isFixedAddCoboundary_of_mem_padicCyclotomicTower h2 X hk hg (f := f) ((mem_fixedField_iff _ _).2 hf.2)
    have : p * ‖f‖ ≤ p * M := mul_le_mul_of_nonneg_left hM (by positivity)
    exact ⟨a, ⟨trivial, (mem_fixedField_iff _ _).1 ha⟩, y, ⟨trivial, (mem_fixedField_iff _ _).1 hy⟩, h1, h3, h4.trans this, h5.trans this⟩
  · obtain ⟨n, hn, h⟩ := exists_pow_smul_eq_of_isIntegral g (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y)
    exact smul_eq_self_of_pow_smul_eq_of_smul_sub_eq g y hn h hy
end ProPGrothendieck.SenTheoryCharts
