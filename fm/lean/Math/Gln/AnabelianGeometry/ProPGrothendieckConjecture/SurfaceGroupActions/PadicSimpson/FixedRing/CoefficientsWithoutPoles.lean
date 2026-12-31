import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.IndependentFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.ExponentialNaturality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.MultiplicationBoundedBelow
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.OpenCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.PolynomialApproximation

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X}
theorem exists_polynomial_clearing_poles {t : X.Ω} (ht : Transcendental (Qb p) t) (f : X.Ω) (z : Qb p) :
    ∃ q : Polynomial (Qb p), q.eval z ≠ 0 ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → X.ev V t ≠ z → Polynomial.aeval t q * f ∈ V := by
  obtain ⟨⟨r, m⟩, r0, hr⟩ := (isAlgebraic_adjoin_iff.1 ((isAlgebraic_adjoin_transcendental ht).isAlgebraic f)).exists_integral_multiple
  obtain ⟨n, hn⟩ := exists_growthWeight_bound_of_isIntegral hr
  obtain ⟨Q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval (Qb p) t ▸ m
  have Q0 : Q ≠ 0 := fun e => r0 (by subst e; ext; simp)
  obtain ⟨q, e, d⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q0 z
  refine ⟨q, fun o => d (Polynomial.dvd_iff_isRoot.2 o), fun V v m o => ?_⟩
  generalize Q.rootMultiplicity z = k at e
  have a := aeval_mem_and_ev_aeval v m ((Polynomial.X - Polynomial.C z) ^ k)
  have b := (div_mem_and_ev_div v (hn V v m).1 a.1 (by rw [a.2]; simp [sub_eq_zero, o])).1
  have n : Polynomial.aeval t ((Polynomial.X - Polynomial.C z) ^ k) ≠ 0 := aeval_ne_zero_of_transcendental ht (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z))
  convert b using 1
  rw [eq_div_iff n]
  change _ = Polynomial.aeval t Q * f
  rw [e, map_mul]; ring
variable (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2)
include ev hp
theorem mem_rb_of_forall_mem (gm : MaximumPrinciple₂) {f : X.Ω} (o : f ∈ c.UnramifiedElements) (h : ∀ V ∈ c.Y, f ∈ V) : f ∈ c.Rb := by
  obtain ⟨C, hC⟩ := (finite_end_sizes (c := c) ev gm hp f).bddAbove
  exact ⟨o, C, ((gm p X hp c).1 f C).1.2 ⟨h, fun w e => hC ⟨w, e, rfl⟩⟩⟩
theorem exists_maximal_pole {ι : Type} [Finite ι] (F : ι → X.Ω) {V : X.ValuationRings} (m : V ∈ c.Y) {k : ι} (h : F k ∉ V) :
    ∃ V ∈ c.Y, ∃ k, F k ∉ V ∧ ∀ g ∈ c.G, ∀ l, g (F l) / F k ∈ V := by
  obtain ⟨_, ⟨_, ⟨l, rfl⟩, s, hs, rfl⟩, b⟩ := Set.exists_max_image _ V.valuation (Set.finite_iUnion fun k => finite_orbit_Fx_singleton ev hp c.tr (F k))
    ⟨F k, Set.mem_iUnion.2 ⟨k, 1, one_mem _, rfl⟩⟩
  have n : s (F l) ∉ V := fun o => h ((V.valuation_le_one_iff _).1 ((b _ (Set.mem_iUnion.2 ⟨k, 1, one_mem _, rfl⟩)).trans ((V.valuation_le_one_iff _).2 o)))
  refine ⟨s⁻¹ • V, smul_mem_Y_of_mem_G (inv_mem hs) m, l, by rwa [mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv], fun g hg j => ?_⟩
  rw [mem_smul_valuationSubring_iff_inv_apply_mem, inv_inv, map_div₀, ← V.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (b _ (Set.mem_iUnion.2 ⟨j, s * g, mul_mem hs hg, rfl⟩)) zero_le
theorem fixed_of_pow_fixed_of_ev_ne_zero {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W) {s : X.Au} (g : ∀ a, s (X.c a) = X.c a) (e : s • W = W) {y : X.Ω} {N : ℕ} (n : N ≠ 0) (m : y ∈ W) (o : X.ev W y ≠ 0)
    (h : s (y ^ N) = y ^ N) : s y = y :=
  bas_eq_of_pow ev hp v (e ▸ apply_mem_smul_valuationSubring_iff.2 m) m n (by rw [← map_pow, h]) (by nth_rw 1 [← e]; exact ev_smul_apply_of_fixes_c v g m) o
theorem exists_unramified_root_cancelling_pole (cg : InertiaGeneration) {V : X.ValuationRings} (m : V ∈ c.Y) {f : X.Ω} (o : f ∈ c.UnramifiedElements) (n : f ∉ V) : ∃ h ∈ c.UnramifiedElements, V.valuation (h * f) = 1 ∧
    ∀ W ∈ c.Y, h ∈ W ∧ (X.ev W (c.τ 0) = X.ev V (c.τ 0) → ∃ g ∈ c.G, g h = h ∧ g • V = W) := by
  set z := X.ev V (c.τ 0)
  have mT : c.τ 0 ∈ adjoin (Qb p) {c.τ 0, f} := subset_adjoin _ _ (by simp)
  obtain ⟨⟨u, hu⟩, -, k⟩ := cg p X hp (adjoin (Qb p) {c.τ 0, f}) _ mT c.tr ⟨{c.τ 0, f}, by simp, fun s hs => by rwa [Fx_adjoin_Qb_eq_Fx_union_Cs]⟩ V m.1
  obtain ⟨u0, k, -⟩ := k u hu
  have up : 0 < V.valuation u := (Valuation.pos_iff _).2 u0
  have K : ∀ y ∈ adjoin (Qb p) {c.τ 0, f}, y ≠ 0 → V.valuation y < 1 → ∃ N : ℕ, N ≠ 0 ∧ V.valuation y = V.valuation u ^ N := fun y a b d => by
    obtain ⟨N, e⟩ := k y a b
    rw [e, zpow_lt_one_iff_right_of_lt_one₀ up hu.2.1] at d
    lift N to ℕ using d.le
    exact ⟨N, by omega, by simpa using e⟩
  have f0 : f ≠ 0 := fun e => n (e ▸ zero_mem _)
  have tr : Transcendental (Qb p) (c.τ 0 - X.c z) := fun a => c.tr (by simpa using a.add (isAlgebraic_Qb_iff_mem_Cs.2 ⟨z, rfl⟩))
  obtain ⟨N, N0, eN⟩ := K (c.τ 0 - X.c z) (sub_mem mT (IntermediateField.algebraMap_mem _ z)) (fun e => tr (e ▸ isAlgebraic_zero)) (valuation_sub_placeValue_lt_one m.1 m.2.1)
  obtain ⟨a, -, ea⟩ := K f⁻¹ (inv_mem (subset_adjoin _ _ (by simp))) (inv_ne_zero f0) (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.2 (.inr (by simpa)))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (c.τ 0 - X.c z) (Nat.pos_of_ne_zero N0)
  have vr : V.valuation r = V.valuation u := by rwa [← hr, map_pow, pow_left_inj₀ zero_le zero_le N0] at eN
  have un : V.valuation (r ^ a * f) = 1 := by rw [map_mul, map_pow, vr, ← ea, ← map_mul, inv_mul_cancel₀ f0, map_one]
  have rm : ∀ W ∈ c.Y, r ∈ W := fun W w => bas_mem_of_pow N0 (hr ▸ sub_mem w.2.1 (c_mem_valuationSubring w.1 z))
  have re : ∀ W ∈ c.Y, X.ev W r = 0 ↔ X.ev W (c.τ 0) = z := fun W w => by
    rw [← pow_eq_zero_iff N0, ← place_ev_pow w.1 (rm W w), hr, place_ev_sub w.1 w.2.1 (c_mem_valuationSubring w.1 z), placeValue_const w.1, sub_eq_zero]
  have cj : ∀ W ∈ c.Y, X.ev W (c.τ 0) = z → ∃ g ∈ c.G, g (r ^ a) = r ^ a ∧ g • V = W := fun W w e => by
    obtain ⟨g, hg, q⟩ := (((ev p X hp).2 r fun i => tr (hr ▸ i.pow N)).2.1 0).2 V ⟨m.1, rm V m, (re V m).2 rfl⟩ W ⟨w.1, rm W w, (re W w).2 e⟩
    obtain ⟨g1, g2⟩ := mem_Fx_insert_Cs_iff.1 hg
    refine ⟨g, mem_chartGroup_iff_fixes_coord.2 ?_, by rw [map_pow, g1], q⟩
    rw [← sub_left_inj (a := X.c z), ← hr, ← g1, ← map_pow, hr, map_sub, g2]
  refine ⟨r ^ a, fun W w s hs e => ?_, un, fun W w => ⟨pow_mem (rm W w) a, cj W w⟩⟩
  obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 hs
  have sr : s (r ^ N) = r ^ N := by rw [hr, map_sub, s1, s2]
  have w' := Y0_subset_Y w
  by_cases y : X.ev W (c.τ 0) = z
  · obtain ⟨g, hg, q, rfl⟩ := cj W w' y
    have i := (valuation_eq_one_iff_mem_and_ev_ne_zero m.1).1 un
    have sf := apply_mem_Om_of_mem_G hg o _ w s hs e
    have := fixed_of_pow_fixed_of_ev_ne_zero ev hp w.1 s2 e N0 (apply_mem_smul_valuationSubring_iff.2 i.1) (by rw [ev_smul_apply_eq_res_ev m.1 g i.1]; simpa using i.2)
      (by rw [map_mul, q, mul_pow, map_mul, pow_right_comm, map_pow, sr, map_pow, sf])
    rw [map_mul, q, map_mul, sf] at this
    exact mul_right_cancel₀ (by simpa) this
  · rw [map_pow, fixed_of_pow_fixed_of_ev_ne_zero ev hp w.1 s2 e N0 (rm W w') (mt (re W w').1 y) sr]
theorem exists_mem_rb_clearing_family_poles (gm : MaximumPrinciple₂) (cg : InertiaGeneration) {ι : Type} [Fintype ι] (F : ι → X.Ω) (o : ∀ k, F k ∈ c.UnramifiedElements) {V : X.ValuationRings} (m : V ∈ c.Y) {k : ι} (n : F k ∉ V) :
    ∃ h ∈ c.Rb, (∀ k, h * F k ∈ c.Rb) ∧ ∃ V ∈ c.Y, ∃ k, X.ev V h = 0 ∧ X.ev V (h * F k) ≠ 0 := by
  classical
  obtain ⟨V, m, k, n, b⟩ := exists_maximal_pole ev hp F m n
  obtain ⟨h, ho, un, a⟩ := exists_unramified_root_cancelling_pole ev hp cg m (o k) n
  choose q q0 hq using fun l => exists_polynomial_clearing_poles c.tr (F l) (X.ev V (c.τ 0))
  have f0 : F k ≠ 0 := fun e => n (e ▸ zero_mem _)
  have i := (valuation_eq_one_iff_mem_and_ev_ne_zero m.1).1 un
  have Q : Polynomial.aeval (c.τ 0) (∏ l, q l) * h ∈ c.UnramifiedElements := (unramifiedSubfield c).mul_mem (mem_Om_of_mem_adjoin_tau (algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _))) ho
  have A := aeval_mem_and_ev_aeval m.1 m.2.1 (∏ l, q l)
  refine ⟨_, mem_rb_of_forall_mem ev hp gm Q fun W w => mul_mem (aeval_mem_and_ev_aeval w.1 w.2.1 _).1 (a W w).1, fun l => mem_rb_of_forall_mem ev hp gm ((unramifiedSubfield c).mul_mem Q (o l)) fun W w => ?_, V, m, k, ?_, ?_⟩
  · by_cases y : X.ev W (c.τ 0) = X.ev V (c.τ 0)
    · obtain ⟨g, hg, e, rfl⟩ := (a W w).2 y
      rw [mul_assoc]
      refine mul_mem (aeval_mem_and_ev_aeval w.1 w.2.1 _).1 ?_
      have := (apply_mem_smul_valuationSubring_iff (s := g)).2 (mul_mem i.1 (b _ (inv_mem hg) l))
      rw [mul_assoc, mul_div_cancel₀ _ f0, map_mul, e] at this
      simpa using this
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), map_mul]
      convert mul_mem (mul_mem (hq l W w.1 w.2.1 y) (a W w).1) (aeval_mem_and_ev_aeval w.1 w.2.1 (∏ j ∈ Finset.univ.erase l, q j)).1 using 1
      ring
  · have := place_ev_mul m.1 i.1 (inv_mem_and_ev_inv_eq_zero_of_notMem m.1 n).1
    rw [mul_inv_cancel_right₀ f0, (inv_mem_and_ev_inv_eq_zero_of_notMem m.1 n).2, mul_zero] at this
    rw [place_ev_mul m.1 A.1 (a V m).1, this, mul_zero]
  · rw [mul_assoc, place_ev_mul m.1 A.1 i.1, A.2, Polynomial.eval_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => q0 l) i.2
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X}
theorem coefficients_have_no_poles (w : W0) (yi : NormOffFiniteFibres) (cg : InertiaGeneration) (hp : p ≠ 2) (M : CompletedChartRing c) (θ : M.A) {n : ℕ} (u : Fin n → ℂ_[p]) (F : Fin n → X.Ω)
    (li : ∀ x : Fin n → Qb p, ∑ j, u j * algebraMap _ _ (x j) = 0 → ∀ j, x j = 0) (o : ∀ k, F k ∈ c.UnramifiedElements)
    (a : ∀ᶠ z in cofinite, ∀ W : c.Y, X.ev W (c.τ 0) = z → (∀ k, F k ∈ W.1) ∧ M.e W θ = ∑ k, u k * X.ev W (F k)) (W : c.Y) :
    (∀ k, F k ∈ W.1) ∧ M.e W θ = ∑ k, u k * X.ev W (F k) := by
  have K : ∀ h ∈ c.Rb, (∀ k, h * F k ∈ c.Rb) → ∀ W : c.Y, X.ev W h * M.e W θ = ∑ k, u k * X.ev W (h * F k) := fun h m b => by
    have E : ∀ W : c.Y, M.e W (M.j h * θ - ∑ k, M.k (u k) * M.j (h * F k)) = X.ev W h * M.e W θ - ∑ k, u k * X.ev W (h * F k) := fun W => by
      simp only [map_sub, map_mul, map_sum, M.ek, M.ej _ m, M.ej _ (b _)]
    have := norm_le_zero_iff.1 (yi p X hp c M _ 0 (a.mono fun z a W e => by
      rw [E, (a W e).2, Finset.mul_sum, norm_le_zero_iff, sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ => by rw [place_ev_mul W.2.1 (mem_valuationSubring_of_mem_Rb m W) ((a W e).1 k), coe_Qb_mul]; ring))
    intro W
    rw [← sub_eq_zero, ← E, this, map_zero]
  have R : ∀ k, ∀ V ∈ c.Y, F k ∈ V := fun k V m => by_contra fun n => by
    obtain ⟨h, m, b, V, v, k, e, n⟩ := exists_mem_rb_clearing_family_poles w.ev hp w.gm cg F o m n
    have := K h m b ⟨V, v⟩
    rw [e, coe_Qb_eq_algebraMap, map_zero, zero_mul] at this
    exact n (li (fun k => X.ev V (h * F k)) this.symm k)
  have := K 1 (boundedUnramifiedSubring c).one_mem (fun k => by rw [one_mul]; exact mem_rb_of_forall_mem w.ev hp w.gm (o k) (R k)) W
  rw [placeValue_one W.2.1, coe_Qb_eq_algebraMap, map_one] at this
  exact ⟨fun k => R k W W.2, by simpa only [one_mul] using this⟩
theorem eventually_cofinite_chart_places {t : X.Ω} (ht : Transcendental (Qb p) t) {a b : Qb p} (h : t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) {P : X.ValuationRings → Prop}
    (k : ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, P V) : ∀ᶠ z in cofinite, ∀ W : c.Y, X.ev W (c.τ 0) = z → W.1 ∈ c.Y0 ∧ P W := by
  have b0 := coeff_ne_zero_of_transcendental ht h
  have i1 : Function.Injective fun z : Qb p => a + b * z := fun x y e => mul_left_cancel₀ b0 (add_left_cancel e)
  have i2 : Function.Injective fun z : Qb p => a + b / z := fun x y e => inv_injective (i1 (by simpa only [div_eq_mul_inv] using e))
  filter_upwards [i1.tendsto_cofinite.eventually k, i2.tendsto_cofinite.eventually k, eventually_cofinite_ne 0] with z k1 k2 z0 ⟨W, v, m, y⟩ e
  subst e
  refine ⟨⟨v, m, y, z0⟩, ?_⟩
  rcases h with rfl | rfl
  · have := mul_mem (c_mem_valuationSubring v b) m
    exact k1 W ⟨v, add_mem (c_mem_valuationSubring v a) this, by rw [place_ev_add v (c_mem_valuationSubring v a) this, placeValue_const v, place_ev_c_mul v _ m]; rfl⟩
  · have := div_mem_and_ev_div v (c_mem_valuationSubring v b) m z0
    exact k2 W ⟨v, add_mem (c_mem_valuationSubring v a) this.1, by rw [place_ev_add v (c_mem_valuationSubring v a) this.1, this.2, placeValue_const v, placeValue_const v]; rfl⟩
theorem div_sub_const_mem_of_pm {t : X.Ω} {B : Set (Qb p)} {V : X.ValuationRings} {w w' : X.Ω} (h : IsParameterWithDlog t B V w w') (a : Qb p) : w' / (t - X.c a) ∈ V := by
  rcases h with ⟨⟨v, m, -⟩, rfl, rfl⟩ | ⟨v, n, -, rfl⟩
  · by_cases e : X.ev V t = a
    · rw [e, ← V.valuation_le_one_iff, map_div₀]; exact div_self_le_one _
    · exact (div_mem_and_ev_div v (sub_mem m (c_mem_valuationSubring v _)) (sub_mem m (c_mem_valuationSubring v _)) (by rwa [place_ev_sub v m (c_mem_valuationSubring v _), placeValue_const v, sub_ne_zero])).1
  · have o : t - X.c a ∉ V := fun o => n (by simpa using add_mem o (c_mem_valuationSubring v a))
    have z : t - X.c a ≠ 0 := fun e => o (e ▸ zero_mem _)
    convert neg_mem (add_mem (one_mem V) (mul_mem (c_mem_valuationSubring v a) (inv_mem_and_ev_inv_eq_zero_of_notMem v o).1)) using 1
    field_simp
    ring
end
theorem lp_hb' : W0 → NormOffFiniteFibres → BoundaryPlacesOnCharts → InertiaGeneration → SimplePoleFormAlgebraic → SimplePoleFormDecomposition := by
  intro w yi pc cg ha p _ X hp t B J φ n c M a θ rc hJ co ne inv e
  obtain ⟨m, u, G, fx, cf⟩ := ha p X hp t B J φ n c M a θ rc hJ co ne inv e
  obtain ⟨m', u', A, li, q⟩ := exists_independent_sum_algebraMap_eq (K := Qb p) u
  have ht := rc.1
  set G' : Fin m' → X.Ω := fun j => ∑ k, X.c (A k j) * G k
  have fx' : ∀ j, ∀ s ∈ J, s (G' j) = G' j := fun j s hs => by
    simp only [G', map_sum, map_mul, fx _ s hs, mem_Fx_iff_forall_apply_eq.1 (rc.2.2.1 hs) _ ⟨_, rfl⟩]
  have rg : ∀ᶠ z in cofinite, ∀ k, ∀ V ∈ X.PP t {z}, G k ∈ V := eventually_all.2 fun k => by
    rcases eq_or_ne (G k) 0 with z | z
    · exact .of_forall fun _ _ _ => z ▸ zero_mem _
    · exact (((w.ev p X hp).2 t ht).2.2 _ z).mono fun _ b V v => (V.valuation_le_one_iff _).1 (b V v).le
  have cf' : ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, (∀ j, G' j ∈ V) ∧ φ V = ∑ j, u' j * X.ev V (G' j) := by
    filter_upwards [rg, cf] with z r f V v
    have y : ∀ j k, X.c (A k j) * G k ∈ V := fun j k => mul_mem (c_mem_valuationSubring v.1 _) (r k V v)
    refine ⟨fun j => sum_mem fun k _ => y j k, (f V v).trans ((q _).trans (Finset.sum_congr rfl fun j _ => ?_))⟩
    rw [place_ev_sum v.1 _ _ fun k _ => y j k]
    simp only [place_ev_c_mul v.1 _ (r _ V v)]
    rfl
  have y0 : ∀ i, (c i).Y0 ⊆ X.PP t Bᶜ := fun i => co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (c i).Y0) i
  have ea : ∀ i, ∀ V ∈ X.PP t Bᶜ, t - X.c (a i) ∈ V ∧ X.ev V (t - X.c (a i)) = X.ev V t - a i ∧ X.ev V t - a i ≠ 0 := fun i V v =>
    ⟨sub_mem v.2.1 (c_mem_valuationSubring v.1 _), by rw [place_ev_sub v.1 v.2.1 (c_mem_valuationSubring v.1 _), placeValue_const v.1], fun o => v.2.2 (sub_eq_zero.1 o ▸ (ne i).1)⟩
  have t0 : ∀ i, t - X.c (a i) ≠ 0 := fun i o => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, (sub_eq_zero.1 o).symm⟩)
  have R := fun i => coefficients_have_no_poles w yi cg hp (M i) (θ i) u' (fun j => (t - X.c (a i)) * G' j) li (fun j V v s hs o => by
      rw [← fixer_insert_eq_of_affine_or_inverse_parameter ht _ (co.2.1 i)] at hs
      rw [map_mul, map_sub, (mem_Fx_insert_Cs_iff.1 hs).1, (mem_Fx_insert_Cs_iff.1 hs).2, fx' j s (rc.2.2.2.2.2.2 V (y0 i v) s hs o).1])
    ((eventually_cofinite_chart_places ht (ne i).2.1.choose_spec cf').mono fun z b W o => by
      obtain ⟨v, r, f⟩ := b W o
      have d := ea i W (y0 i v)
      refine ⟨fun j => mul_mem d.1 (r j), ?_⟩
      rw [e i W v, f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [place_ev_mul W.2.1 d.1 (r j), d.2.1, coe_Qb_mul]; ring)
  have S : ∀ V ∈ X.PP t Bᶜ, (∀ j, G' j ∈ V) ∧ φ V = ∑ j, u' j * X.ev V (G' j) := fun V v => by
    obtain ⟨i, b⟩ := Set.mem_iUnion.1 (co.2.2.2.1 ▸ v : V ∈ ⋃ i, (c i).Y0)
    obtain ⟨r, f⟩ := R i ⟨V, Y0_subset_Y b⟩
    have d := ea i V v
    have g : ∀ j, G' j ∈ V := fun j => by simpa only [mul_div_cancel_left₀ _ (t0 i)] using (div_mem_and_ev_div v.1 (r j) d.1 (d.2.1 ▸ d.2.2)).1
    refine ⟨g, mul_left_cancel₀ ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 d.2.2) (((e i ⟨V, Y0_subset_Y b⟩ b).symm.trans f).trans ?_)⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [place_ev_mul v.1 d.1 (g j), d.2.1, coe_Qb_mul, coe_Qb_eq_algebraMap]; ring
  refine ⟨m', u', G', fun j => ⟨fx' j, fun V v => (S V v).1 j, fun V x x' h => ?_⟩, fun V v => (S V v).2, fun i W => (R i W).2⟩
  obtain ⟨i, b⟩ := pc p X hp t B n c co V x x' h
  have := mul_mem (div_sub_const_mem_of_pm h (a i)) ((R i ⟨V, b⟩).1 j)
  rwa [← mul_assoc, div_mul_cancel₀ _ (t0 i)] at this
theorem simple_pole_form_decomposition_of_base : W0 → NormOffFiniteFibres → BoundaryPlacesOnCharts → KummerCocyclesFixedFields → InertiaGeneration → SimplePoleFormAlgebraic → SimplePoleFormDecomposition := fun w yi pc _ => lp_hb' w yi pc
end ProPGrothendieck.PadicSimpsonCocycles
