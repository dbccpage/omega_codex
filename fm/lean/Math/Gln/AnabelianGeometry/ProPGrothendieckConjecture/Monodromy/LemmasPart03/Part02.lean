import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Reciprocity
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open ProPGrothendieck.MeasureValuedCocycles NumberField UniqueFactorizationMonoid
open scoped Pointwise
theorem dn_sum {ι κ : Type} (F : ι → Finset κ) (u : κ → ι) (g : ι → ℝ) (f : κ → ℝ) (hf : Summable f) (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ v, 0 ≤ g v)
    (hu : ∀ v, ∀ Q ∈ F v, u Q = v) (h : ∀ v, g v ≤ ∑ Q ∈ F v, f Q) : ∑' v, g v ≤ ∑' Q, f Q := by
  classical
  refine Real.tsum_le_of_sum_le g0 fun T => (Finset.sum_le_sum fun v _ => h v).trans ?_
  rw [← Finset.sum_biUnion fun v _ v' _ e => Finset.disjoint_left.2 fun Q h1 h2 => e ((hu v Q h1).symm.trans (hu v' Q h2))]
  exact hf.sum_le_tsum _ fun _ _ => f0 _
theorem dn_card {R : Type} [CommRing R] [IsDomain R] [Finite R] {N : ℕ} (hN : 1 < N) (h : ∀ x : R, x ^ N = x) : Nat.card R ≤ N := by
  classical
  have := Fintype.ofFinite R
  let := Fintype.fieldOfDomain R
  rw [Nat.card_eq_fintype_card, ← FiniteField.X_pow_card_sub_X_natDegree_eq R hN]
  exact Polynomial.card_le_degree_of_subset_roots fun x _ => (Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero R hN)).2 (by simp [h x])
theorem dn_split (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
    [NumberField L] (v : Ideal (𝓞 K)) [hv : v.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver v]
    (h : ∀ g q, q.IsMaximal → q.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v → IsFrobeniusElementAt g q → g ∈ L.fixingSubgroup) :
    Ideal.absNorm Q = Ideal.absNorm v ∧ (v.primesOver (𝓞 L)).ncard = Module.finrank K L := by
  have : IsAlgClosure L Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  obtain ⟨q, hq, e⟩ := gal_over L Ω Q
  have e' : q.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v := by
    rw [Ideal.over_def Q v, ← e]; ext; rfl
  obtain ⟨φ, hφ⟩ := exists_frobenius_of_isMaximal (K := K) q hq
  have hi : Q.inertia (L ≃ₐ[K] L) = ⊥ := by
    rw [← e, ← thIS K Ω L q hq, Subgroup.map_eq_bot_iff, IntermediateField.restrictNormalHom_ker]
    exact fun t ht => (Subgroup.mul_mem_cancel_right _ (h φ q hq e' hφ)).1 (h _ q hq e' (frobenius_inertia_mul hφ ht))
  have h1 : 1 < Ideal.absNorm v := by
    have := mt Ideal.absNorm_eq_zero_iff.1 (ringOfIntegers_ne_bot_of_isMaximal hv)
    have := mt Ideal.absNorm_eq_one_iff.1 hv.ne_top
    omega
  have h2 : Ideal.absNorm Q ≤ Ideal.absNorm v := by
    have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q (ringOfIntegers_ne_bot_of_isMaximal ‹_›)
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    refine dn_card h1 fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h3 := hφ (algebraMap (𝓞 L) (𝓞 Ω) x)
    have h4 : φ • algebraMap (𝓞 L) (𝓞 Ω) x = algebraMap (𝓞 L) (𝓞 Ω) x := RingOfIntegers.ext (h φ q hq e' hφ (x : L))
    rw [h4, e', ← map_pow, ← map_sub, ← Ideal.mem_comap, e, ← Ideal.Quotient.eq, map_pow] at h3
    exact h3.symm
  have h3 : Ideal.absNorm Q = Ideal.absNorm v ^ Q.inertiaDeg (𝓞 K) := by
    rw [← Ideal.absNorm_relNorm (𝓞 K), Ideal.relNorm_eq_pow_of_isMaximal Q v, map_pow]
  have h4 : Q.inertiaDeg (𝓞 K) = 1 := by
    refine le_antisymm ((Nat.pow_le_pow_iff_right h1).1 (by rwa [← h3, pow_one])) (Nat.pos_of_ne_zero fun e => ?_)
    rw [e, pow_zero, Ideal.absNorm_eq_one_iff] at h3
    exact Ideal.IsMaximal.ne_top ‹_› h3
  have : Finite (𝓞 K ⧸ v) := Ideal.finiteQuotientOfFreeOfNeBot v (ringOfIntegers_ne_bot_of_isMaximal hv)
  have h5 := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := L ≃ₐ[K] L) v Q
  rw [h4, hi, IsGalois.card_aut_eq_finrank] at h5
  exact ⟨by rw [h3, h4, pow_one], by simpa using h5⟩
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
def PrimeSetDensityCondition (T : Set (Ideal (𝓞 K))) (a : ℝ) : Prop := ∃ C, ∀ s, 1 < s → s < 2 → |Ps (T.indicator 1) s - a * Real.log (1 / (s - 1))| ≤ C
theorem dn_sub {T T' : Set (Ideal (𝓞 K))} {a b} (u : T' ⊆ T) (h : PrimeSetDensityCondition T a) (h' : PrimeSetDensityCondition T' b) : PrimeSetDensityCondition (T \ T') (a - b) := by
  classical
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  obtain ⟨c, c', -, hz⟩ := dedekind_zeta_pole_estimate_holds K
  refine ⟨C + C', fun s h1 h2 => ?_⟩
  have sm (T : Set (Ideal (𝓞 K))) : Summable fun v : Ideal (𝓞 K) => if v.IsMaximal then T.indicator 1 v * (Ideal.absNorm v : ℝ) ^ (-s) else 0 :=
    (hz s h1 h2).1.of_nonneg_of_le (fun v => by by_cases e : v ∈ T <;> split_ifs <;> simp [e, Real.rpow_nonneg]) fun v => by by_cases e : v ∈ T <;> split_ifs <;> simp [e, Real.rpow_nonneg]
  rw [show Ps _ s = Ps (T.indicator 1) s - Ps (T'.indicator 1) s by rw [Ps, Ps, Ps, ← (sm T).tsum_sub (sm T'), Set.indicator_sdiff u]; exact tsum_congr fun v => by split_ifs <;> simp [sub_mul], sub_mul, sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (h s h1 h2) (h' s h1 h2))
theorem dn_ex {T : Set (Ideal (𝓞 K))} {a} (h : PrimeSetDensityCondition T a) (a0 : 0 < a) : ∃ v ∈ T, v.IsMaximal := by_contra fun n => by
  classical
  obtain ⟨C, h⟩ := h
  have x0 : 0 < |C| / a + 1 := by positivity
  have := h (1 + Real.exp (-(|C| / a + 1))) (by linarith [Real.exp_pos (-(|C| / a + 1))]) (by linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 x0)])
  rw [add_sub_cancel_left, one_div, Real.log_inv, Real.log_exp, neg_neg, show Ps _ _ = 0 by unfold Ps; exact (tsum_congr fun v => ite_eq_right_iff.2 fun o => by simp [Set.indicator_of_notMem fun m => n ⟨v, m, o⟩]).trans tsum_zero, mul_add, mul_div_cancel₀ _ a0.ne'] at this
  have := (abs_le.1 this).1
  simp at this; linarith [le_abs_self C]
variable [IsAlgClosure K Ω]
theorem dn_1 {t : Ω ≃ₐ[K] Ω} (h : t ≠ 1) : ∃ (z : 𝓞 Ω) (n : ℕ), n ≠ 0 ∧ t • z - z ∣ n := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Algebra.IsAlgebraic ℚ Ω := .trans ℚ K Ω
  obtain ⟨y, e⟩ := not_forall.1 (mt AlgEquiv.ext h)
  obtain ⟨N, n, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).2 (Algebra.IsAlgebraic.isAlgebraic y)).exists_integral_multiple
  obtain ⟨z, i⟩ : ∃ z : 𝓞 Ω, z.val = N • y := ⟨⟨_, i⟩, rfl⟩
  have o : t • z - z ≠ 0 := fun o => e (by
    have : t z = z := congrArg RingOfIntegers.val (sub_eq_zero.1 o)
    simpa [i, n] using this)
  refine ⟨z, ?_⟩
  generalize t • z - z = w at o
  obtain ⟨r, u, d⟩ := (RingOfIntegers.isIntegral w).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero o)
  exact ⟨r.natAbs, Int.natAbs_ne_zero.2 u, d.trans ((map_dvd _ (Int.dvd_natAbs.2 dvd_rfl)).trans (dvd_of_eq (map_natCast ..)))⟩
theorem exists_inertia_le_of_isOpen (V : Subgroup (Ω ≃ₐ[K] Ω)) (o : IsOpen (V : Set (Ω ≃ₐ[K] Ω))) : ∃ m ≠ (0 : ℕ), ∀ q : Ideal (𝓞 Ω), (m : 𝓞 Ω) ∉ q → q.inertia (Ω ≃ₐ[K] Ω) ≤ V := by
  have := isProfiniteGroup_galoisGroup K Ω
  choose z n h using fun t : ↥(V : Set (Ω ≃ₐ[K] Ω))ᶜ => dn_1 (t := t.1) fun e => t.2 (e ▸ V.one_mem)
  have c t : IsOpen {s : Ω ≃ₐ[K] Ω | s • z t = t.1 • z t} := by
    convert (stabilizer_isOpen_of_isIntegral (K := K) (z t : Ω)).preimage (continuous_const_mul t.1⁻¹) using 1
    exact Set.ext fun s => RingOfIntegers.ext_iff.trans t.1.symm_apply_eq.symm
  obtain ⟨T, hT⟩ := o.isClosed_compl.isCompact.elim_finite_subcover _ c fun s m => Set.mem_iUnion.2 ⟨⟨s, m⟩, rfl⟩
  refine ⟨∏ t ∈ T, n t, Finset.prod_ne_zero_iff.2 fun t _ => (h t).1, fun q m s i => by_contra fun u => m ?_⟩
  obtain ⟨t, a, e⟩ := Set.mem_iUnion₂.1 (hT u)
  have w : s • z t - z t ∈ q := i (z t)
  rw [show s • z t = _ from e] at w
  exact q.mem_of_dvd ((h t).2.trans (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem n a))) w
variable {A : Type} [CommGroup A] (ψ : (Ω ≃ₐ[K] Ω) →* A) {m : ℕ} (u : ∀ q : Ideal (𝓞 Ω), (m : 𝓞 Ω) ∉ q → q.inertia (Ω ≃ₐ[K] Ω) ≤ ψ.ker)
include u
theorem dn_eq {g g' q q'} (a : q.IsMaximal) (b : q'.IsMaximal) (n : (m : 𝓞 K) ∉ q.comap (algebraMap _ (𝓞 Ω))) (e : q'.comap (algebraMap (𝓞 K) _) = q.comap (algebraMap _ _)) (h : IsFrobeniusElementAt g q) (h' : IsFrobeniusElementAt g' q') : ψ g' = ψ g :=
  ((holdsFE K Ω).2 A m ψ).2 (fun q _ => u q) |>.elim fun d o => (o g' q' b (by simpa [← e] using n) h').symm.trans ((congrArg d e).trans (o g q a (by simpa using n) h))
theorem dn_h (hm : m ≠ 0) (o : IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω))) (T) (hT : ∀ v, v ∈ T ↔ (m : 𝓞 K) ∉ v ∧ ∀ g q, q.IsMaximal → q.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v → IsFrobeniusElementAt g q → g ∈ ψ.ker) : PrimeSetDensityCondition T (ψ.ker.index : ℝ)⁻¹ := by
  classical
  obtain ⟨L, e⟩ : ∃ L : IntermediateField K Ω, L.fixingSubgroup = ψ.ker := ⟨_, InfiniteGalois.fixingSubgroup_fixedField (⟨_, ψ.ker.isClosed_of_isOpen o⟩ : ClosedSubgroup _)⟩
  obtain ⟨_, _⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).1 (e ▸ ⟨o, inferInstance⟩)
  have : NumberField L := .of_module_finite K L
  have : IsAlgClosure L Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  have hU (Q : Ideal (𝓞 L)) (_ : Q.IsMaximal) (n : (m : 𝓞 L) ∉ Q) (N : Ideal.absNorm Q = Ideal.absNorm (Q.under (𝓞 K))) : Q.under (𝓞 K) ∈ T := by
    obtain ⟨q, a, rfl⟩ := gal_over L Ω Q
    obtain ⟨φ, f⟩ := exists_frobenius_of_isMaximal (K := L) q a
    have n' : (m : 𝓞 K) ∉ q.comap (algebraMap _ (𝓞 Ω)) := by simpa using n
    exact (hT _).2 ⟨n', fun g q' b c d => (dn_eq ψ u a b n' c (g := φ.restrictScalars K) (fun z => (congrArg (_ - z ^ · ∈ q) N).mp (f z)) d).trans (e.le fun y => φ.commutes y)⟩
  rw [← e] at hT
  rw [← e, ← L.finrank_eq_fixingSubgroup_index]
  obtain ⟨C, hC⟩ := abs_primeIdealSeries_sub_log_le euler_product_estimate_holds dedekind_zeta_pole_estimate_holds L
  obtain ⟨_, _, -, hy⟩ := dedekind_zeta_pole_estimate_holds L
  obtain ⟨c, c', -, hz⟩ := dedekind_zeta_pole_estimate_holds K
  have hm' : Ideal.span {(m : 𝓞 K)} ≠ ⊥ := by simpa using hm
  let b : Ideal (𝓞 K) → ℝ := fun v => (Ideal.absNorm v : ℝ) ^ (-(3 / 2 : ℝ)) + if v ∈ (normalizedFactors (Ideal.span {(m : 𝓞 K)})).toFinset then 1 else 0
  have hb : Summable b := (hz (3 / 2) (by norm_num) (by norm_num)).1.add (summable_of_ne_finset_zero fun v hv => if_neg hv)
  have key : ∀ s, 1 < s → s < 2 → Ps (fun _ : Ideal (𝓞 L) => 1) s ≤ Module.finrank K L * (Ps (T.indicator 1) s + ∑' v, b v) := fun s h1 h2 => by
    have r0 : ∀ (n : ℕ) (x : ℝ), 0 ≤ (n : ℝ) ^ x := fun n x => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have g0 : ∀ v : Ideal (𝓞 K), 0 ≤ if v.IsMaximal then T.indicator 1 v * (Ideal.absNorm v : ℝ) ^ (-s) else 0 := fun v => by
      by_cases e : v ∈ T <;> split_ifs <;> simp [e, r0]
    have i0 : ∀ P : Prop, ∀ _ : Decidable P, (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by split_ifs <;> simp
    have hg := (hz s h1 h2).1.of_nonneg_of_le g0 fun v => by by_cases e : v ∈ T <;> split_ifs <;> simp [e, r0]
    rw [Ps, Ps, ← hg.tsum_add hb]
    refine tsum_le_finrank_mul_tsum_under K L _ _ (hg.add hb) (fun v => add_nonneg (g0 v) (add_nonneg (r0 _ _) (i0 _ _))) (fun Q => by split_ifs <;> simp [r0]) (fun Q hQ => if_neg hQ) fun Q hQ => ?_
    have hv : (Q.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    obtain ⟨f, hf⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime Q (Q.under (𝓞 K))
    have hN : Ideal.absNorm Q = Ideal.absNorm (Q.under (𝓞 K)) ^ f := by rw [← Ideal.absNorm_relNorm (𝓞 K), hf, map_pow]
    have n1 : ∀ {F : Type} [Field F] [NumberField F] {q : Ideal (𝓞 F)}, q.IsMaximal → (1 : ℝ) ≤ Ideal.absNorm q := fun hq => by
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 (ringOfIntegers_ne_bot_of_isMaximal hq))
    rw [if_pos hQ, one_mul]
    by_cases e : (m : 𝓞 L) ∈ Q
    · have : Q.under (𝓞 K) ∈ (normalizedFactors (Ideal.span {(m : 𝓞 K)})).toFinset :=
        Multiset.mem_toFinset.2 ((mem_normalizedFactors_iff_isMaximal_and_le hm').2 ⟨hv, (Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using e)⟩)
      refine le_add_of_nonneg_of_le (g0 _) (le_add_of_nonneg_of_le (r0 _ _) ?_)
      rw [if_pos this]
      exact Real.rpow_le_one_of_one_le_of_nonpos (n1 hQ) (by linarith)
    obtain rfl | rfl | h3 : f = 0 ∨ f = 1 ∨ 2 ≤ f := by omega
    · exact absurd (Ideal.absNorm_eq_one_iff.1 (by simpa using hN)) hQ.ne_top
    · rw [pow_one] at hf hN
      have := hU Q hQ e hN
      rw [if_pos hv, Set.indicator_of_mem this, Pi.one_apply, one_mul, hN]
      exact le_add_of_nonneg_right (add_nonneg (r0 _ _) (i0 _ _))
    · refine le_add_of_nonneg_of_le (g0 _) (le_add_of_le_of_nonneg ?_ (i0 _ _))
      rw [hN, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      have : (2 : ℝ) ≤ f := by exact_mod_cast h3
      exact Real.rpow_le_rpow_of_exponent_le (n1 hv) (by nlinarith)
  refine ⟨C + |∑' v, b v|, fun s h1 h2 => ?_⟩
  have up : Module.finrank K L * Ps (T.indicator 1) s ≤ Ps (fun _ : Ideal (𝓞 L) => 1) s := by
      have r0 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-s) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
      unfold Ps
      rw [← tsum_mul_left]
      have f0 : ∀ Q : Ideal (𝓞 L), 0 ≤ if Q.IsMaximal then 1 * (Ideal.absNorm Q : ℝ) ^ (-s) else 0 := fun Q => by split_ifs <;> simp [r0]
      refine dn_sum (fun v => if v.IsMaximal then IsDedekindDomain.primesOverFinset v (𝓞 L) else ∅) (Ideal.under (𝓞 K)) _ _
        ((hy s h1 h2).1.of_nonneg_of_le f0 fun Q => by split_ifs <;> simp [r0]) f0 (fun v => mul_nonneg (Nat.cast_nonneg _) ?_) (fun v Q hQ => ?_) fun v => ?_
      · split_ifs
        · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (r0 _)
        · rfl
      · split_ifs at hQ with hv
        · exact ((IsDedekindDomain.mem_primesOverFinset_iff (ringOfIntegers_ne_bot_of_isMaximal hv) _).1 hQ).2.over.symm
        · simp at hQ
      · by_cases hv : v.IsMaximal; swap
        · simp [hv]
        by_cases hv' : v ∈ T; swap
        · simpa [hv, hv'] using Finset.sum_nonneg fun Q _ => f0 Q
        have k : ∀ Q ∈ v.primesOver (𝓞 L), Q.IsMaximal ∧ Ideal.absNorm Q = Ideal.absNorm v ∧ (v.primesOver (𝓞 L)).ncard = Module.finrank K L := fun Q ⟨_, _⟩ => by
          have := Ideal.IsMaximal.of_liesOver_isMaximal Q v
          exact ⟨this, dn_split K Ω L v Q ((hT v).1 hv').2⟩
        obtain ⟨Q, hQ⟩ : Nonempty (v.primesOver (𝓞 L)) := inferInstance
        rw [if_pos hv, if_pos hv, Finset.sum_congr rfl fun P hP => by
          obtain ⟨k1, k2, -⟩ := k P ((IsDedekindDomain.mem_primesOverFinset_iff (ringOfIntegers_ne_bot_of_isMaximal hv) _).1 hP)
          rw [if_pos k1, k2], ← (k Q hQ).2.2, ← IsDedekindDomain.coe_primesOverFinset (ringOfIntegers_ne_bot_of_isMaximal hv), Set.ncard_coe_finset]
        simp [hv']
  have n1 : (1 : ℝ) ≤ Module.finrank K L := by exact_mod_cast Module.finrank_pos
  have k := key s h1 h2
  have c := abs_le.1 (hC s h1 h2)
  rw [← mul_le_mul_iff_right₀ (one_pos.trans_le n1), ← abs_of_pos (one_pos.trans_le n1), ← abs_mul, abs_of_pos (one_pos.trans_le n1), mul_sub, mul_inv_cancel_left₀ (one_pos.trans_le n1).ne', abs_le]
  have := le_abs_self (∑' v, b v)
  have := abs_nonneg (∑' v, b v)
  constructor <;> nlinarith
omit u
theorem dn_z {n : ℕ} [NeZero n] (χ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod n)) (s : Function.Surjective χ) (o : IsOpen (χ.ker : Set (Ω ≃ₐ[K] Ω))) (hm : m ≠ 0) : ∃ φ q, q.IsMaximal ∧ (m : 𝓞 Ω) ∉ q ∧ IsFrobeniusElementAt φ q ∧ IsUnit (χ φ).toAdd := by
  classical
  obtain ⟨M, M0, u⟩ := exists_inertia_le_of_isOpen _ o
  replace u (q : Ideal (𝓞 Ω)) (n : ((m * M : ℕ) : 𝓞 Ω) ∉ q) := u q fun w => n (Nat.cast_mul (α := 𝓞 Ω) .. ▸ q.mul_mem_left _ w)
  let T (d : ℕ) : Set (Ideal (𝓞 K)) := {v | ((m * M : ℕ) : 𝓞 K) ∉ v ∧ ∀ g q, q.IsMaximal → q.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v → IsFrobeniusElementAt g q → d ∣ (χ g).toAdd.val}
  have h (S : Finset ℕ) : S ⊆ n.primeFactors → ∀ d, d ∣ n → (∀ l ∈ S, ¬ l ∣ d) → PrimeSetDensityCondition (T d \ ⋃ l ∈ S, T l) ((d : ℝ)⁻¹ * ∏ l ∈ S, (1 - (l : ℝ)⁻¹)) := S.induction_on (fun _ d w _ => by
    let ψ := (ZMod.castHom w (ZMod d)).toAddMonoidHom.toMultiplicative.comp χ
    have k : χ.ker ≤ ψ.ker := fun g (a : χ g = 1) => by simp [ψ, a]
    have := dn_h ψ (fun q a => (u q a).trans k) (mul_ne_zero hm M0) (Subgroup.isOpen_mono k o) (T d) fun v => and_congr_right' (forall₅_congr fun g _ _ _ _ => (ZMod.natCast_eq_zero_iff ..).symm.trans (by rw [ZMod.natCast_val]; rfl))
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 ((ZMod.castHom_surjective w).comp s)] at this
    simpa [show Nat.card (Multiplicative (ZMod d)) = d from Nat.card_zmod d] using this) fun l S a i b d w c => by
      rw [Finset.insert_subset_iff] at b
      rw [Finset.forall_mem_insert] at c
      have pl := Nat.prime_of_mem_primeFactors b.1
      have co := (pl.coprime_iff_not_dvd.2 c.1).symm
      have e : T (d * l) = T d ∩ T l := Set.ext fun v => ⟨fun h => ⟨⟨h.1, fun g q x y z => (dvd_mul_right ..).trans (h.2 g q x y z)⟩, h.1, fun g q x y z => (dvd_mul_left ..).trans (h.2 g q x y z)⟩, fun h => ⟨h.1.1, fun g q x y z => co.mul_dvd_of_dvd_of_dvd (h.1.2 g q x y z) (h.2.2 g q x y z)⟩⟩
      convert dn_sub (Set.diff_subset_diff_left (e.le.trans Set.inter_subset_left)) (i b.2 d w c.2) (i b.2 (d * l) (co.mul_dvd_of_dvd_of_dvd w (Nat.dvd_of_mem_primeFactors b.1)) fun r x y => have pr := Nat.prime_of_mem_primeFactors (b.2 x)
        (pr.dvd_mul.1 y).elim (c.2 r x) fun z => a ((Nat.prime_dvd_prime_iff_eq pr pl).1 z ▸ x)) using 1
      · rw [e, Finset.set_biUnion_insert]; ext; simp only [Set.mem_diff, Set.mem_union, Set.mem_inter_iff]; tauto
      rw [Finset.prod_insert a, Nat.cast_mul, mul_inv]; ring
  obtain ⟨v, ⟨a, b⟩, _⟩ := dn_ex (h _ subset_rfl 1 (one_dvd _) fun l x => (Nat.prime_of_mem_primeFactors x).not_dvd_one) (mul_pos (by simp) (Finset.prod_pos fun l x => sub_pos.2 (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Nat.prime_of_mem_primeFactors x).one_lt))))
  obtain ⟨q, c, rfl⟩ := gal_over K Ω v
  obtain ⟨φ, f⟩ := exists_frobenius_of_isMaximal (K := K) q c
  refine ⟨φ, q, c, fun w => a.1 (by simpa using q.mul_mem_right _ w), f, ?_⟩
  rw [← ZMod.natCast_zmod_val (χ φ).toAdd, ZMod.isUnit_iff_coprime]
  exact Nat.coprime_of_dvd fun l x y z => b (Set.mem_iUnion₂.2 ⟨l, Nat.mem_primeFactors.2 ⟨x, z, NeZero.ne n⟩, a.1, fun g q' r s t => dn_eq χ u c r a.1 s f t ▸ y⟩)
theorem dn_d (hm : m ≠ 0) : Dense {s : Ω ≃ₐ[K] Ω | ∃ (w : Ideal (𝓞 Ω)) (q : ℕ), w.IsMaximal ∧ (m : 𝓞 Ω) ∉ w ∧ 1 < q ∧ ∀ x : 𝓞 Ω, s • x - x ^ q ∈ w} := dense_iff_inter_open.2 fun U o ⟨g, mg⟩ => by
  have := isProfiniteGroup_galoisGroup K Ω
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (continuous_const_mul g)) (by simpa using mg)
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  let r := QuotientGroup.mk' V.toSubgroup
  have oH : IsOpen ((Subgroup.zpowers (r g)).comap r : Set (Ω ≃ₐ[K] Ω)) := Subgroup.isOpen_mono (fun x a => ⟨0, ((QuotientGroup.eq_one_iff x).2 a).symm⟩) V.isOpen
  obtain ⟨L, e⟩ : ∃ L : IntermediateField K Ω, L.fixingSubgroup = (Subgroup.zpowers (r g)).comap r := ⟨_, InfiniteGalois.fixingSubgroup_fixedField (⟨_, Subgroup.isClosed_of_isOpen _ oH⟩ : ClosedSubgroup _)⟩
  have := (InfiniteGalois.isOpen_iff_finite L).1 (e ▸ oH)
  have : NumberField L := .of_module_finite K L
  have : IsAlgClosure L Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  let ψ := (r.comp (rs L)).codRestrict (Subgroup.zpowers (r g)) fun x => e.le (L.fixingSubgroupEquiv.symm x).2
  have s : Function.Surjective ψ := fun ⟨y, a⟩ => (QuotientGroup.mk'_surjective _ y).elim fun x b => ⟨L.fixingSubgroupEquiv ⟨x, e.ge (show r x ∈ _ from b ▸ a)⟩, Subtype.ext b⟩
  have : NeZero (Nat.card (Subgroup.zpowers (r g))) := ⟨Nat.card_pos.ne'⟩
  let ε := (zmodCyclicMulEquiv (inferInstance : IsCyclic (Subgroup.zpowers (r g)))).symm
  obtain ⟨M, _, u⟩ := (krullTopology_mem_nhds_one_iff ..).1 V.mem_nhds_one
  obtain ⟨φ, w, a, b, f, i⟩ := dn_z (ε.toMonoidHom.comp ψ) (ε.surjective.comp s) (Subgroup.isOpen_mono (fun x h => ε.map_eq_one_iff.2 (Subtype.ext ((QuotientGroup.eq_one_iff _).2 (u fun y =>
    DFunLike.congr_fun ((Field.powerBasisOfFiniteOfSeparable K M).algHom_ext (f := (rs L x).toAlgHom.comp M.val) (g := M.val) h) y)))) (stabilizer_isOpen_of_isIntegral (K := L) _)) hm
  obtain ⟨k, c⟩ := i.dvd (a := (ε ⟨_, Subgroup.mem_zpowers _⟩).toAdd - (ε (ψ φ)).toAdd)
  have : r g = r (rs L (φ ^ (k.val + 1))) := congrArg Subtype.val (ε.injective (a₂ := ψ (φ ^ (k.val + 1))) (Multiplicative.toAdd.injective ((eq_add_of_sub_eq c).trans (by simp [add_mul, mul_comm]))))
  have hv := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 L) w
  exact ⟨rs L (φ ^ (k.val + 1)), by simpa using v (QuotientGroup.eq.1 this), w, _, a, b, Nat.one_lt_pow k.val.succ_ne_zero (by have := mt Ideal.absNorm_eq_zero_iff.1 (ringOfIntegers_ne_bot_of_isMaximal hv); have := mt Ideal.absNorm_eq_one_iff.1 hv.ne_top; omega), frobenius_pow_smul_sub_pow_absNorm_pow_mem f _⟩
end ProPGrothendieck.MonodromyTensorLemmas.E
