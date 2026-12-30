import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section14.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Polynomial ProPGrothendieck.CurveTowers.U.N
variable {p : ℕ} [Fact p.Prime]

section
variable {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}

theorem ultralimit_of_tendsto_sub_zero (x : L.A) (b : ℕ → Ω) (h : Tendsto (fun n => v (x.1 n - b n) ^ p ^ n) L.F (nhds 0)) :
    L.HasLimitInField b (L.r x) := by
  have hm : x.1 - b ∈ L.A := (L.mem _).2 ⟨1, (h.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le⟩
  have h0 : L.r ⟨x.1 - b, hm⟩ = 0 := norm_eq_zero.1 (tendsto_nhds_unique (L.nrm ⟨x.1 - b, hm⟩) h)
  have hb : b ∈ L.A := by simpa using L.A.sub_mem x.2 hm
  refine ⟨hb, ?_⟩
  have : (⟨b, hb⟩ : L.A) = x - ⟨x.1 - b, hm⟩ := Subtype.ext (by simp)
  rw [this, map_sub, h0, sub_zero]

theorem mapsIntoFinitePadicExtension_sub {a b : ℕ → PadicAlgCl p} {k l : L.K} (ha : L.Lc a k) (hb : L.Lc b l) :
    L.Lc (fun n => a n - b n) (k - l) := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  refine ⟨by simp only [map_sub]; exact L.A.sub_mem ha hb, ?_⟩
  rw [← map_sub]
  congr 1
  exact Subtype.ext (funext fun n => map_sub _ _ _)

theorem mapsIntoFinitePadicExtension_mul {a b : ℕ → PadicAlgCl p} {k l : L.K} (ha : L.Lc a k) (hb : L.Lc b l) :
    L.Lc (fun n => a n * b n) (k * l) := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  refine ⟨by simp only [map_mul]; exact L.A.mul_mem ha hb, ?_⟩
  rw [← map_mul]
  congr 1
  exact Subtype.ext (funext fun n => map_mul _ _ _)

theorem lc_const_one : L.Lc (fun _ => 1) 1 := by
  refine ⟨by simp only [map_one]; exact L.A.one_mem, ?_⟩
  rw [← map_one L.r]
  congr 1
  exact Subtype.ext (funext fun n => map_one _)

theorem lc_pow_of_lc {a : ℕ → PadicAlgCl p} {k : L.K} (ha : L.Lc a k) (m : ℕ) : L.Lc (fun n => a n ^ m) (k ^ m) := by
  induction m with
  | zero => simpa using lc_const_one
  | succ m ih => simpa only [pow_succ] using mapsIntoFinitePadicExtension_mul ih ha

variable (hv : ∀ c : PadicAlgCl p, v (algebraMap _ Ω c) = ‖c‖)
include hv

theorem tendsto_norm_pow_of_mapsIntoFinitePadicExtension {a : ℕ → PadicAlgCl p} {k : L.K} (ha : L.Lc a k) :
    Tendsto (fun n => ‖a n‖ ^ p ^ n) L.F (nhds ‖k‖) := by
  obtain ⟨ha, rfl⟩ := ha
  simpa only [hv] using L.nrm ⟨_, ha⟩

theorem exists_mapsIntoFinitePadicExtension_of_tendsto {a : ℕ → PadicAlgCl p} {ρ : ℝ} (h : Tendsto (fun n => ‖a n‖ ^ p ^ n) L.F (nhds ρ)) :
    ∃ k, L.Lc a k ∧ ‖k‖ = ρ := by
  have hm : (fun n => algebraMap _ Ω (a n)) ∈ L.A := (L.mem _).2 ⟨ρ + 1,
    (h.eventually (gt_mem_nhds (lt_add_one ρ))).mono fun n hn => by rw [hv]; exact hn.le⟩
  exact ⟨_, ⟨hm, rfl⟩, tendsto_nhds_unique (tendsto_norm_pow_of_mapsIntoFinitePadicExtension hv ⟨hm, rfl⟩) h⟩

theorem mapsIntoFinitePadicExtension_congr {a b : ℕ → PadicAlgCl p} {k : L.K} (ha : L.Lc a k) {c : ℝ} (hc : c < 1)
    (h : ∀ᶠ n in L.F, ‖a n - b n‖ ≤ c) : L.Lc b k := by
  obtain ⟨ha, rfl⟩ := ha
  refine ultralimit_of_tendsto_sub_zero _ _ ?_
  obtain ⟨n, hn⟩ := h.exists
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) (h.mono fun n hn => ?_)
    ((tendsto_pow_prime_pow_atTop_zero (p := p) ((norm_nonneg _).trans hn) hc).mono_left L.le)
  show v (algebraMap _ Ω (a n) - algebraMap _ Ω (b n)) ^ p ^ n ≤ c ^ p ^ n
  rw [← map_sub, hv]
  exact pow_le_pow_left₀ (norm_nonneg _) hn _

theorem lc_inv_of_ne_zero {a : ℕ → PadicAlgCl p} {k : L.K} (ha : L.Lc a k) (hk : k ≠ 0) : L.Lc (fun n => (a n)⁻¹) k⁻¹ := by
  have h := tendsto_norm_pow_of_mapsIntoFinitePadicExtension hv ha
  obtain ⟨l, hl, -⟩ := exists_mapsIntoFinitePadicExtension_of_tendsto hv (a := fun n => (a n)⁻¹) (L := L) (by
    simpa only [norm_inv, inv_pow] using h.inv₀ (norm_ne_zero_iff.2 hk))
  have h1 : L.Lc (fun _ => 1) (k * l) := mapsIntoFinitePadicExtension_congr hv (mapsIntoFinitePadicExtension_mul ha hl) one_pos
    ((h.eventually (lt_mem_nhds (norm_pos_iff.2 hk))).mono fun n hn => by
      have : a n ≠ 0 := by
        intro h0
        rw [h0, norm_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hn
        exact lt_irrefl _ hn
      simp [this])
  obtain ⟨_, e1⟩ := h1
  obtain ⟨_, e2⟩ := lc_const_one (L := L)
  rw [← eq_inv_of_mul_eq_one_right (e1.symm.trans e2)]
  exact hl

def constantLimitSubfield (L : LimitField₂ p v) : Subfield L.K where
  carrier := {k | ∃ a, L.Lc a k}
  mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, mapsIntoFinitePadicExtension_mul ha hb⟩
  one_mem' := ⟨_, lc_const_one⟩
  add_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, by
    have := mapsIntoFinitePadicExtension_sub ha (mapsIntoFinitePadicExtension_sub (mapsIntoFinitePadicExtension_sub ha ha) hb)
    rwa [sub_self, zero_sub, sub_neg_eq_add] at this⟩
  zero_mem' := ⟨_, by
    have := mapsIntoFinitePadicExtension_sub (L := L) lc_const_one lc_const_one
    rwa [sub_self (1 : L.K)] at this⟩
  neg_mem' := fun ⟨_, ha⟩ => ⟨_, by
    have := mapsIntoFinitePadicExtension_sub (mapsIntoFinitePadicExtension_sub ha ha) ha
    rwa [sub_self, zero_sub] at this⟩
  inv_mem' := fun k ⟨a, ha⟩ => by
    by_cases hk : k = 0
    · exact ⟨a, by rw [hk, inv_zero, ← hk]; exact ha⟩
    · exact ⟨_, lc_inv_of_ne_zero hv ha hk⟩

theorem isClosed_constantLimitSubfield : IsClosed (constantLimitSubfield hv L : Set L.K) := by
  refine isClosed_of_closure_subset fun k hk => ?_
  obtain ⟨x, rfl⟩ := L.sur k
  let f : ℕ → PadicAlgCl p → ℝ := fun n c => v (x.1 n - algebraMap _ Ω c) ^ p ^ n
  have hf : ∀ n c, 0 ≤ f n c := fun n c => pow_nonneg (v.nonneg _) _
  have hb : ∀ n : ℕ, ∃ b, f n b < iInf (f n) + 1 / ((n : ℝ) + 1) := fun n =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose b hb using hb
  refine ⟨b, ultralimit_of_tendsto_sub_zero _ _ ?_⟩
  have hd : Tendsto (fun n => iInf (f n)) L.F (nhds 0) := by
    refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (Real.iInf_nonneg (hf n)), fun ε hε => ?_⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, hl⟩ := Metric.mem_closure_iff.1 hk ε hε
    rw [dist_eq_norm, ← map_sub] at hl
    refine ((L.nrm _).eventually (gt_mem_nhds hl)).mono fun n hn => ?_
    exact (ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact hf n c⟩ (a n)).trans_lt hn
  have := hd.add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left L.le)
  rw [add_zero] at this
  exact squeeze_zero (fun n => hf n (b n)) (fun n => (hb n).le) this

theorem mem_constantLimitSubfield_of_isAlgebraic (k : L.K) (hk : IsAlgebraic (constantLimitSubfield hv L) k) : k ∈ constantLimitSubfield hv L := by
  obtain ⟨x, rfl⟩ := L.sur k
  have hi := hk.isIntegral
  have hP := minpoly.monic hi
  have hd := (minpoly.natDegree_pos hi).ne'
  have h0 := minpoly.aeval (constantLimitSubfield hv L) (L.r x)
  generalize minpoly (constantLimitSubfield hv L) (L.r x) = P at hP hd h0
  choose c hc e using fun i => (P.coeff i).2
  let Q : ℕ → (PadicAlgCl p)[X] := fun n => X ^ P.natDegree + ∑ i : Fin P.natDegree, C (c i n) * X ^ (i : ℕ)
  have hQ : ∀ n, (Q n).Monic := fun n => monic_X_pow_add (degree_sum_fin_lt _)
  have hQd : ∀ n, (Q n).natDegree = P.natDegree := fun n => by
    refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact degree_sum_fin_lt _
  choose t _ ht using fun n => exists_root_abs_sub_pow_natDegree_le v (Q n) (hQ n) (by rw [hQd]; exact hd) (x.1 n)
  let y : L.A := x ^ P.natDegree + ∑ i : Fin P.natDegree, ⟨_, hc i⟩ * x ^ (i : ℕ)
  have hy : L.r y = 0 := by
    rw [hP.as_sum, Finset.sum_range] at h0
    rw [← h0]
    simp only [y, map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C, e]
    rfl
  have hyn : ∀ n, y.1 n = aeval (x.1 n) (Q n) := fun n => by
    simp [y, Q, Finset.sum_apply]
  have h1 := L.nrm y
  rw [hy, norm_zero] at h1
  refine ⟨t, ultralimit_of_tendsto_sub_zero _ _ ?_⟩
  refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (pow_nonneg (v.nonneg _) _), fun ε hε => ?_⟩
  refine (h1.eventually (gt_mem_nhds (pow_pos hε P.natDegree))).mono fun n hn => ?_
  refine lt_of_pow_lt_pow_left₀ P.natDegree hε.le (lt_of_le_of_lt ?_ hn)
  rw [← pow_mul, mul_comm, pow_mul, hyn, ← hQd n]
  exact pow_le_pow_left₀ (pow_nonneg (v.nonneg _) _) (ht n) _

theorem norm_limit_eq_norm_pow_of_pow_sub_le {a : ℕ → PadicAlgCl p} {k : L.K} (ha : L.Lc a k) {c : ℝ} (hc : c < 1) {n : ℕ}
    (h : ∀ m ≥ n, ‖a (m + 1) ^ p - a m‖ ≤ c) (hn : c < ‖a n‖) : ‖k‖ = ‖a n‖ ^ p ^ n :=
  tendsto_nhds_unique (tendsto_norm_pow_of_mapsIntoFinitePadicExtension hv ha) (tendsto_const_nhds.congr'
    (((eventually_ge_atTop n).mono fun m hm => (norm_pow_stable_of_pow_sub_le a c hc n h hn m hm).2.symm).filter_mono L.le))

theorem exists_frobenius_fixed_near_of_isAlgebraic {a : ℕ → PadicAlgCl p} {k : L.K} (ha : L.Lc a k) (hk : IsAlgebraic (⊥ : Subfield L.K) k)
    (n₀ : ℕ) (c : ℝ) (hp : (p : ℝ)⁻¹ ≤ c) (hc : c < 1) (h : ∀ n ≥ n₀, ‖a (n + 1) ^ p - a n‖ ≤ c) :
    ∃ t : PadicAlgCl p, (∃ m ≠ 0, t ^ p ^ m = t) ∧ ‖a n₀ - t‖ ≤ c := by
  have hpp : p.Prime := Fact.out
  obtain ⟨m, hm, e⟩ := exists_pow_prime_pow_eq_of_isAlgebraic_bot (p := p) k hk
  have hk1 : ‖k‖ ≤ 1 := by
    by_contra hh
    have := lt_self_pow₀ (not_le.1 hh) (Nat.one_lt_pow hm hpp.one_lt)
    rw [← norm_pow, e] at this
    exact lt_irrefl _ this
  have h1 : ∀ n ≥ n₀, ‖a n‖ ≤ 1 := fun n hn => by
    by_contra hh
    have := norm_limit_eq_norm_pow_of_pow_sub_le hv ha hc (fun m hm => h m (hn.trans hm)) (hc.trans (not_le.1 hh))
    have := one_lt_pow₀ (not_le.1 hh) (pow_ne_zero n hpp.ne_zero)
    linarith
  have hw := mapsIntoFinitePadicExtension_sub (lc_pow_of_lc ha (p ^ m)) ha
  rw [e, sub_self] at hw
  have h2 : ‖a n₀ ^ p ^ m - a n₀‖ ≤ c := by
    by_contra hh
    have h3 := norm_limit_eq_norm_pow_of_pow_sub_le hv hw hc (n := n₀) (fun n hn => norm_pow_sub_self_pow_sub_le hp hc (h1 n hn) (h1 _ (by omega)) (h n hn) m) (not_le.1 hh)
    have h4 : 0 < ‖a n₀ ^ p ^ m - a n₀‖ := lt_of_le_of_lt ((norm_nonneg _).trans (h n₀ le_rfl)) (not_le.1 hh)
    rw [norm_zero] at h3
    exact (pow_pos h4 _).ne h3
  obtain ⟨t, ht, h5⟩ := exists_pow_prime_pow_eq_self_norm_sub_le hp hc (h1 _ le_rfl) hm h2
  exact ⟨t, ⟨m, hm, ht⟩, h5⟩
end

theorem constantsAndShiftsAreRoots_holds : ConstantsAndShiftsAreRoots := by
  intro p _ Ω _ _ _ v _ _ hv L
  refine ⟨⟨constantLimitSubfield hv L, fun _ => Iff.rfl, isClosed_constantLimitSubfield hv, mem_constantLimitSubfield_of_isAlgebraic hv⟩, fun a ⟨c, hc, h⟩ => ?_⟩
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (h N le_rfl)
  obtain ⟨k, hk, hr⟩ : ∃ k, L.Lc a k ∧
      (k ≠ 0 → ∃ α : ℚ, ‖k‖ = (p : ℝ) ^ (α : ℝ) ∧ ∀ᶠ n in atTop, ‖a n‖ ^ p ^ n = ‖k‖) := by
    by_cases hn : ∃ n ≥ N, c < ‖a n‖
    · obtain ⟨n, hN, hn⟩ := hn
      have he : ∀ᶠ m in atTop, ‖a m‖ ^ p ^ m = ‖a n‖ ^ p ^ n := (eventually_ge_atTop n).mono fun m hm =>
        (norm_pow_stable_of_pow_sub_le a c hc n (fun m hm => h m (hN.trans hm)) hn m hm).2
      obtain ⟨k, hk, e⟩ := exists_mapsIntoFinitePadicExtension_of_tendsto hv (L := L) (a := a)
        (tendsto_const_nhds.congr' ((he.mono fun _ h => h.symm).filter_mono L.le))
      refine ⟨k, hk, fun _ => ?_⟩
      obtain ⟨α, hα⟩ := padicAlgCl_exists_norm_eq_rpow_rat (a n ^ p ^ n) (pow_ne_zero _ (norm_pos_iff.1 (hc0.trans_lt hn)))
      rw [e]
      exact ⟨α, by rw [← hα, norm_pow], he⟩
    · have h0 := mapsIntoFinitePadicExtension_sub (L := L) lc_const_one lc_const_one
      refine ⟨_, mapsIntoFinitePadicExtension_congr hv h0 hc (((eventually_ge_atTop N).mono fun n hN => ?_).filter_mono L.le),
        fun h => (h (sub_self _)).elim⟩
      simpa using not_lt.1 fun h => hn ⟨n, hN, h⟩
  refine ⟨k, hk, fun s => ?_, hr, exists_frobenius_fixed_near_of_isAlgebraic hv hk⟩
  induction s with
  | zero => simpa using hk
  | succ s ih =>
    rw [pow_succ, pow_mul]
    refine mapsIntoFinitePadicExtension_congr hv (lc_pow_of_lc ih p) hc (((eventually_ge_atTop (N + s + 1)).mono fun n hn => ?_).filter_mono L.le)
    have := h (n - (s + 1)) (by omega)
    rwa [show n - (s + 1) + 1 = n - s by omega] at this

end ProPGrothendieck.CurveTowers.U
