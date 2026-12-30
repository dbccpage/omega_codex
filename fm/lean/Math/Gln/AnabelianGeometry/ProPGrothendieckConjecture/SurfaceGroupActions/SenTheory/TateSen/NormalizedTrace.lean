import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.Cyclotomic

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X}

def p0_D (c : AnnulusChart X) (F : IntermediateField ℚ_[p] X.Ω) (t : X.Au) (f : X.Ω) (M : ℝ) : Prop :=
  ∃ a ∈ F, ∃ y ∈ F, t a = a ∧ f = a + (t y - y) ∧ c.Bd a M ∧ c.Bd y M

section
variable {F : IntermediateField ℚ_[p] X.Ω} {t : X.Au} {f g : X.Ω} {M : ℝ}
theorem p0_zero (h : 0 ≤ M) : p0_D c F t 0 M :=
  ⟨0, F.zero_mem, 0, F.zero_mem, map_zero _, by simp, chart_Bd_zero h, chart_Bd_zero h⟩

theorem p0_add : p0_D c F t f M → p0_D c F t g M → p0_D c F t (f + g) M := by
  rintro ⟨a, ha, y, hy, e, rfl, b, d⟩ ⟨a', ha', y', hy', e', rfl, b', d'⟩
  exact ⟨a + a', F.add_mem ha ha', y + y', F.add_mem hy hy', by rw [map_add, e, e'], by rw [map_add]; ring, chart_Bd_add b b', chart_Bd_add d d'⟩

theorem p0_mul (hg : g ∈ F) (e' : t g = g) (b' : c.Bd g 1) : p0_D c F t f M → p0_D c F t (g * f) M := by
  rintro ⟨a, ha, y, hy, e, rfl, b, d⟩
  exact ⟨g * a, F.mul_mem hg ha, g * y, F.mul_mem hg hy, by rw [map_mul, e, e'], by rw [map_mul, e']; ring,
    by simpa using chart_Bd_mul b' b, by simpa using chart_Bd_mul b' d⟩
end

theorem p0_orbit (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {t : X.Au} (ht : t ∈ c.G) (f : X.Ω) : ∃ n, 0 < n ∧ (t ^ n) f = f := by
  obtain ⟨a, b, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (t ^ n) f) (t := {g | ∃ s ∈ X.PointwiseFixingSubgroup {c.τ 0}, s f = g})
    (fun n => ⟨_, c.G.pow_mem ht n, rfl⟩) (finite_orbit_Fx_singleton ev hp c.tr f)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l
  refine ⟨d + 1, d.succ_pos, (t ^ a).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, ← add_assoc]
  exact e.symm

def p0_Mon (k : IntermediateField ℚ_[p] (Qb p)) {T : X.Ω} (h : T ≠ 0) : Submonoid X.Ω where
  carrier := {f | ∃ a ∈ k, ∃ i : ℤ, f = X.c a * T ^ i}
  one_mem' := ⟨1, k.one_mem, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, i, rfl⟩ ⟨b, hb, j, rfl⟩
    exact ⟨a * b, k.mul_mem ha hb, i + j, by rw [map_mul, zpow_add₀ h]; ring⟩

theorem mem_subsemiringClosure_iff_laurent_sum {k : IntermediateField ℚ_[p] (Qb p)} {T : X.Ω} {h : T ≠ 0} {f : X.Ω} :
    f ∈ (p0_Mon k h).subsemiringClosure ↔ ∃ a : ℤ →₀ Qb p, (∀ i, a i ∈ k) ∧ f = a.sum fun i x => X.c x * T ^ i := by
  constructor
  · intro hf
    change f ∈ AddSubmonoid.closure _ at hf
    induction hf using AddSubmonoid.closure_induction with
    | mem f hf =>
      obtain ⟨a, ha, i, rfl⟩ := hf
      refine ⟨Finsupp.single i a, fun j => ?_, by rw [Finsupp.sum_single_index (by simp)]⟩
      rw [Finsupp.single_apply]
      split_ifs
      exacts [ha, k.zero_mem]
    | zero => exact ⟨0, fun _ => k.zero_mem, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨a, ha, rfl⟩ := hf
      obtain ⟨b, hb, rfl⟩ := hg
      exact ⟨a + b, fun i => k.add_mem (ha i) (hb i), by rw [Finsupp.sum_add_index' (by simp) (by intros; rw [map_add, add_mul])]⟩
  · rintro ⟨a, ha, rfl⟩
    exact Subsemiring.sum_mem _ fun i _ => AddSubmonoid.subset_closure ⟨a i, ha i, i, rfl⟩

theorem p0_main (ev : PlaceValuesAndConjugacy) (ku : KummerTowerGroup) (lp : LaurentPolynomialChartBound) (hp : p ≠ 2) {F : IntermediateField ℚ_[p] X.Ω} {t : X.Au} (ht : t ∈ c.G)
    {k : IntermediateField ℚ_[p] (Qb p)} (m : ℕ) (hz : X.ζ m ∈ k) (hk : ∀ a ∈ k, X.res t a ∈ k) (hF : ∀ a ∈ k, X.c a ∈ F) (hT : c.τ m ∈ F) {M N : ℝ} (hN : 0 ≤ N)
    (hm : ∀ a ∈ k, ∀ i : ℤ, c.Bd (X.c a * c.τ m ^ i) M → p0_D c F t (X.c a * c.τ m ^ i) N)
    {f : X.Ω} (hf : f ∈ adjoin ℚ_[p] (insert (c.τ m) (X.c '' k))) (hb : c.Bd f M) : p0_D c F t f N := by
  obtain ⟨c', h1, -, h2, -⟩ := (ku p X hp c).2.2.2 m
  have e1 : c'.τ 0 = c.τ m := by rw [h1, zero_add]
  have e2 : c'.Bd = c.Bd := by ext f M; unfold AnnulusChart.Bd; rw [h2]
  obtain ⟨l1, l2⟩ := lp p X hp c'
  rw [e1, e2] at l1 l2
  obtain ⟨a, b, hab, h⟩ := l2 k f M hf hb
  obtain ⟨q, hq⟩ : ∃ q, q = b.sum fun i x => X.c x * c.τ m ^ i := ⟨_, rfl⟩
  obtain ⟨e, q0, b1, b2⟩ := h q hq
  set L := (p0_Mon k (tower_tau_ne_zero c m)).subsemiringClosure
  have LF : ∀ x ∈ L, x ∈ F := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := mem_subsemiringClosure_iff_laurent_sum.1 hx
    exact F.sum_mem fun i _ => F.mul_mem (hF _ (ha i)) (zpow_mem hT i)
  have Lt : ∀ x ∈ L, t x ∈ L := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := mem_subsemiringClosure_iff_laurent_sum.1 hx
    obtain ⟨j, -, hj⟩ := exists_apply_tau_eq_zeta_pow_mul c ht m
    rw [Finsupp.sum, map_sum]
    refine Subsemiring.sum_mem _ fun i _ => AddSubmonoid.subset_closure ⟨X.res t (a i) * (X.ζ m ^ j) ^ i, k.mul_mem (hk _ (ha i)) (zpow_mem (pow_mem hz j) i), i, ?_⟩
    rw [map_mul, map_zpow₀, hj, map_mul, c_res_eq_apply_c, map_zpow₀, map_pow, mul_zpow, mul_assoc]
  have qL : ∀ n, (t ^ n) q ∈ L := fun n => by
    induction n with
    | zero => exact mem_subsemiringClosure_iff_laurent_sum.2 ⟨b, fun i => (hab i).2, hq⟩
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply]; exact Lt _ ih
  obtain ⟨n, hn, hd⟩ := p0_orbit ev hp ht q
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set r := ∏ i ∈ Finset.range (d + 1), (t ^ i) q with hr
  have r1 : r = (∏ i ∈ Finset.range d, (t ^ (i + 1)) q) * q := by rw [hr, Finset.prod_range_succ']; rfl
  have r2 : t r = r := by
    rw [r1]
    conv_lhs => rw [← r1, hr, map_prod, Finset.prod_range_succ, ← AlgEquiv.mul_apply, ← pow_succ', hd]
    simp only [← AlgEquiv.mul_apply, ← pow_succ']
  have r0 : r ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (_root_.map_ne_zero _).2 q0
  have r3 : c.Bd r 1 := by simpa only [Finset.prod_const_one, map_inv₀, Finset.prod_inv_distrib] using chart_Bd_prod (Finset.range (d + 1)) (fun i => (t ^ i) q) (fun _ => 1) fun i _ => Bd_apply_of_mem_G (c.G.pow_mem ht i) b1
  have r4 : c.Bd r⁻¹ 1 := by
    simpa only [Finset.prod_const_one, map_inv₀, Finset.prod_inv_distrib] using chart_Bd_prod (Finset.range (d + 1)) (fun i => (t ^ i) q⁻¹) (fun _ => 1) fun i _ => Bd_apply_of_mem_G (c.G.pow_mem ht i) b2
  have r5 : f * r ∈ L := by
    rw [r1, mul_left_comm, e]
    exact L.mul_mem (prod_mem fun i _ => qL _) (mem_subsemiringClosure_iff_laurent_sum.2 ⟨a, fun i => (hab i).1, rfl⟩)
  have r6 : c.Bd (f * r) M := by simpa using chart_Bd_mul hb r3
  obtain ⟨u, hu, eu⟩ := mem_subsemiringClosure_iff_laurent_sum.1 r5
  have : f = r⁻¹ * (f * r) := by field_simp
  rw [this]
  refine p0_mul (F.inv_mem (LF _ (prod_mem fun i _ => qL _))) (by rw [map_inv₀, r2]) r4 ?_
  rw [eu] at r6 ⊢
  rw [l1 u M (bas_Bd_nonneg ev hp hb)] at r6
  exact Finset.sum_induction _ (p0_D c F t · N) (fun _ _ => p0_add) (p0_zero hN) fun i _ => hm _ (hu i) i (r6 i)

theorem p0_sl (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {J : Subgroup X.Au} {t : X.Au} (ht : t ∈ c.G)
    (h : ∀ f, (∀ s ∈ J, s f = f) → ∀ M, 0 ≤ M → c.Bd f M → p0_D c (fixedField J) t f (p * M)) : KernelImageSplittingBound c.Bd t (FixedElements₂ J Set.univ) p := by
  refine ⟨fun f hf M hM => ?_, fun y _ hy => ?_⟩
  · obtain ⟨a, ha, y, hy, e⟩ := h f hf.2 M (bas_Bd_nonneg ev hp hM) hM
    exact ⟨a, ⟨trivial, (mem_fixedField_iff _ _).1 ha⟩, y, ⟨trivial, (mem_fixedField_iff _ _).1 hy⟩, e⟩
  · obtain ⟨n, hn, e⟩ := p0_orbit ev hp ht y
    exact smul_eq_self_of_pow_smul_eq_of_smul_sub_eq t y hn e hy

theorem p0_root (hp : p ≠ 2) {ν : Qb p} {m : ℕ} (h : ν ^ p ^ m = 1) (h1 : ν ≠ 1) : ‖(ν - 1)⁻¹‖ ≤ p := by
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (orderOf_dvd_of_pow_eq_one h)
  have j1 : 1 ≤ j := Nat.pos_of_ne_zero fun z => h1 (orderOf_eq_one_iff.1 (by rw [hj, z, pow_zero]))
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [norm_inv]
  exact (norm_primitiveRoot_sub_one_bounds₂ hp j1 (hj ▸ IsPrimitiveRoot.orderOf ν)).2.2.trans (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)

theorem p0_geo (ev : PlaceValuesAndConjugacy) (ku : KummerTowerGroup) (lp : LaurentPolynomialChartBound) (hp : p ≠ 2) {J : Subgroup X.Au} {t : X.Au} (ht : t ∈ c.G) (k : IntermediateField ℚ_[p] (Qb p))
    (hz : ∀ m, X.ζ m ∈ k) (hk : ∀ a ∈ k, t (X.c a) = X.c a) (hJ : ∀ s, s ∈ J ↔ (∀ m, s (c.τ m) = c.τ m) ∧ ∀ a ∈ k, s (X.c a) = X.c a) :
    KernelImageSplittingBound c.Bd t (FixedElements₂ J Set.univ) p := by
  refine p0_sl ev hp ht fun f hf M hM hb => ?_
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hF : ∀ a ∈ k, X.c a ∈ fixedField J := fun a ha => (mem_fixedField_iff _ _).2 fun s hs => ((hJ s).1 hs).2 a ha
  have hT : ∀ m, c.τ m ∈ fixedField J := fun m => (mem_fixedField_iff _ _).2 fun s hs => ((hJ s).1 hs).1 m
  obtain ⟨m, hm⟩ := (eventually_exists_mem_Fx_iUnion_agree ev hp c.tr (fun j => c.τ '' Set.Iic j ∪ X.c '' k)
    (fun i j l => Set.union_subset_union_left _ (Set.image_mono (Set.Iic_subset_Iic.2 l))) (.inl ⟨0, Set.mem_Iic.2 le_rfl, rfl⟩) (Set.finite_singleton f)).exists
  refine p0_main ev ku lp hp ht m (hz m) (fun a ha => ?_) hF (hT m) (by positivity) (fun a ha i hb => ?_) ?_ hb
  · rwa [bas_c_inj ((c_res_eq_apply_c t a).trans (hk a ha))]
  · obtain ⟨j, -, hj⟩ := exists_apply_tau_eq_zeta_pow_mul c ht m
    have hu := (fixedField J).mul_mem (hF a ha) (zpow_mem (hT m) i)
    obtain ⟨ν, hν⟩ : ∃ ν, ν = (X.ζ m ^ j) ^ i := ⟨_, rfl⟩
    have e : t (X.c a * c.τ m ^ i) = X.c ν * (X.c a * c.τ m ^ i) := by
      rw [map_mul, hk a ha, map_zpow₀, hj, hν, map_zpow₀, map_pow, mul_zpow, mul_left_comm]
    generalize X.c a * c.τ m ^ i = u at *
    by_cases h1 : ν = 1
    · exact ⟨u, hu, 0, zero_mem _, by rw [e, h1, map_one, one_mul], by simp, chart_Bd_mono hb (by nlinarith), chart_Bd_zero (by positivity)⟩
    have nk : (ν - 1)⁻¹ ∈ k := k.inv_mem (k.sub_mem (hν ▸ zpow_mem (pow_mem (hz m) j) i) k.one_mem)
    have n1 : ν ^ p ^ m = 1 := by
      rw [hν, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, mul_comm, pow_mul, (X.ep m).1.pow_eq_one, one_pow, one_zpow]
    refine ⟨0, zero_mem _, X.c (ν - 1)⁻¹ * u, mul_mem (hF _ nk) hu, map_zero _, ?_, chart_Bd_zero (by positivity),
      chart_Bd_mono (chart_Bd_mul (chart_Bd_c_norm _) hb) (mul_le_mul_of_nonneg_right (p0_root hp n1 h1) hM)⟩
    rw [map_mul, hk _ nk, e, zero_add, ← mul_assoc, ← sub_mul, ← map_mul, ← map_sub, ← mul_sub_one, inv_mul_cancel₀ (sub_ne_zero.2 h1), map_one, one_mul]
  · refine (forall_Fx_apply_eq_iff_mem_adjoin ev hp (tau_transcendental_Qb c m) (Set.mem_insert _ _) f).1 fun s hs => ?_
    rw [mem_Fx_insert_iff] at hs
    obtain ⟨u, hu, e⟩ := hm s (by
      rw [Fx_union_eq_inf]
      refine ⟨mem_Fx_iff_forall_apply_eq.2 ?_, hs.2⟩
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [← tau_add_pow_prime_pow_eq_tau c i d, map_pow, hs.1])
    rw [e f rfl]
    rw [mem_Fx_iff_forall_apply_eq] at hu
    exact hf u ((hJ u).2 ⟨fun n => hu _ (Set.mem_iUnion.2 ⟨n, .inl ⟨n, Set.mem_Iic.2 le_rfl, rfl⟩⟩), fun a ha => hu _ (Set.mem_iUnion.2 ⟨0, .inr ⟨a, ha, rfl⟩⟩)⟩)

theorem p0_chi {s : X.Au} : X.χ s = 1 ↔ ∀ a ∈ padicCyclotomicTower p, s (X.c a) = X.c a :=
  ⟨fun h a ha => by rw [← c_res_eq_apply_c, (mem_fixedField_iff _ _).1 ha (X.res s) h],
    fun h => chi_eq_one_iff_fixes_zeta.2 fun m => h _ (rootOfUnity_mem_padicCyclotomicTower (X.ep m).1.pow_eq_one)⟩

theorem p0_of_ev_cy_ku_lp_gm : PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup → LaurentPolynomialChartBound → MaximumPrinciple₂ → P0 := by
  intro ev _ ku lp _ p _ X hp c k
  have hz : ∀ m, X.ζ m ∈ padicCyclotomicTower p := fun m => rootOfUnity_mem_padicCyclotomicTower (X.ep m).1.pow_eq_one
  refine ⟨fun t ht _ => ⟨fun h => p0_geo ev ku lp hp ht (padicCyclotomicTower p) hz (p0_chi.1 h) fun s => by rw [mem_H_iff_fixes_tau_and_chi_eq_one, p0_chi],
    fun h => p0_geo ev ku lp hp ht ⊤ (fun _ => trivial) (fun a _ => mem_Fx_Cs_iff.1 h a) fun s => by simp [mem_Hg_iff_fixes_tau_and_mem_Fx_Cs, mem_Fx_Cs_iff]⟩, fun g hg k1 h0 h1 => ?_⟩
  refine p0_sl ev hp hg fun f hf M hM hb => ?_
  have hF : ∀ a ∈ padicCyclotomicTower p, X.c a ∈ fixedField (X.PointwiseFixingSubgroup {c.τ k} ⊓ X.χ.ker) := fun a ha => (mem_fixedField_iff _ _).2 fun s hs => p0_chi.1 hs.2 a ha
  have hT : c.τ k ∈ fixedField (X.PointwiseFixingSubgroup {c.τ k} ⊓ X.χ.ker) := (mem_fixedField_iff _ _).2 fun s hs => mem_Fx_singleton_iff.1 hs.1
  have gT : g (c.τ k) = c.τ k := by simpa [h0] using ((ku p X hp c).1 g hg).1 k
  refine p0_main ev ku lp hp hg k (hz k) (fun a => apply_mem_padicCyclotomicTower _) hF hT (by positivity) (fun a ha i hb => ?_) ?_ hb
  · by_cases a0 : a = 0
    · rw [a0, map_zero, zero_mul]
      exact p0_zero (by positivity)
    have key : ∀ b, ‖b‖ ≤ p * ‖a‖ → c.Bd (X.c b * c.τ k ^ i) (p * M) := fun b l => by
      have := chart_Bd_mul (chart_Bd_c_norm (b / a)) hb
      rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ a0, norm_div] at this
      exact chart_Bd_mono this (mul_le_mul_of_nonneg_right ((div_le_iff₀ (norm_pos_iff.2 a0)).2 l) hM)
    obtain ⟨b, hb', y, hy, e1, e2, l1, l2⟩ := isFixedAddCoboundary_of_mem_padicCyclotomicTower hp X k1 (g := X.res g) h1 ha
    refine ⟨_, mul_mem (hF b hb') (zpow_mem hT i), _, mul_mem (hF y hy) (zpow_mem hT i), ?_, ?_, key b l1, key y l2⟩
    · rw [map_mul, map_zpow₀, gT, ← c_res_eq_apply_c, e1]
    · rw [map_mul, map_zpow₀, gT, ← c_res_eq_apply_c, e2, map_add, map_sub]
      ring
  · refine (forall_Fx_apply_eq_iff_mem_adjoin ev hp (tau_transcendental_Qb c k) (Set.mem_insert _ _) f).1 fun s hs => hf s ?_
    rw [Fx_insert_eq_inf] at hs
    exact ⟨hs.1, p0_chi.2 fun a ha => mem_Fx_iff_forall_apply_eq.1 hs.2 _ ⟨a, ha, rfl⟩⟩
end ProPGrothendieck.SenTheoryCharts
