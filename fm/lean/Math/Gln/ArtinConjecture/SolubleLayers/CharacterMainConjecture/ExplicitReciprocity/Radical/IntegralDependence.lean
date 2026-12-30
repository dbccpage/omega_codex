import Mathlib
open Filter Ideal
open scoped Pointwise
namespace ArtinSoluble.C.Rec.RadicalValuativeCriterion
variable {A : Type} [CommRing A] {I J m t z u : Ideal A}

theorem sup_pow_le (I J : Ideal A) (n : ℕ) : (I ⊔ J) ^ (n + 1) ≤ I * (I ⊔ J) ^ n ⊔ J ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ (n + 1), Ideal.sup_mul]
    refine sup_le le_sup_left ((Ideal.mul_mono_right ih).trans ?_)
    rw [Ideal.mul_sup, ← pow_succ', mul_left_comm, pow_succ' _ n]
    exact sup_le_sup_right (Ideal.mul_mono_right (Ideal.mul_mono_left le_sup_right)) _

theorem pow_mem_of_val [IsDomain A] {f : A}
    (h : ∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] (φ : A →+* V), ∃ g ∈ I, φ g ∣ φ f) :
    ∃ d, ∀ n : ℕ, f ^ (d + n) ∈ I ^ n := by
  obtain rfl | f0 := eq_or_ne f 0
  · exact ⟨1, by simp⟩
  let J := I ⊔ span {f}
  have fJ (n : ℕ) : f ^ n ∈ J ^ n := pow_mem_pow (mem_sup_right (mem_span_singleton_self f)) n
  obtain ⟨d, hd⟩ : ∃ d, f ^ (d + 1) ∈ I * J ^ d := by
    by_contra! H
    let e := algebraMap A (FractionRing A)
    have inj : Function.Injective e := IsFractionRing.injective _ _
    replace f0 := (map_ne_zero_iff e inj).2 f0
    let B : Subring (FractionRing A) :=
      { carrier := {x | ∃ d : ℕ, ∃ a ∈ J ^ d, e a = x * e f ^ d}
        zero_mem' := ⟨0, 0, by simp⟩
        one_mem' := ⟨0, 1, by simp⟩
        neg_mem' := fun ⟨d, a, h, k⟩ => ⟨d, -a, neg_mem h, by simp [k]⟩
        mul_mem' := fun ⟨d, a, h, k⟩ ⟨d', a', h', k'⟩ =>
          ⟨d + d', a * a', pow_add J _ _ ▸ mul_mem_mul h h', by simp [k, k']; ring⟩
        add_mem' := fun ⟨d, a, h, k⟩ ⟨d', a', h', k'⟩ => ⟨d + d', a * f ^ d' + f ^ d * a',
          pow_add J _ _ ▸ add_mem (mul_mem_mul h (fJ _)) (mul_mem_mul (fJ _) h'), by simp [k, k']; ring⟩ }
    have mm {a b} {d d' : ℕ} (h : a ∈ J ^ d) (k : b ∈ I * J ^ d') : a * b ∈ I * J ^ (d + d') := by
      rw [pow_add, mul_left_comm]; exact mul_mem_mul h k
    let P : Ideal B :=
      { carrier := {x | ∃ d : ℕ, ∃ a ∈ I * J ^ d, e a = x * e f ^ (d + 1)}
        zero_mem' := ⟨0, 0, by simp⟩
        smul_mem' := fun ⟨_, d, a, h, k⟩ _ ⟨d', a', h', k'⟩ => ⟨d + d', a * a', mm h h', by simp [k, k']; ring⟩
        add_mem' := fun ⟨d, a, h, k⟩ ⟨d', a', h', k'⟩ => ⟨d + d', f ^ d' * a + f ^ d * a',
          add_mem (add_comm d' d ▸ mm (fJ _) h) (mm (fJ _) h'), by simp [k, k']; ring⟩ }
    obtain ⟨V, h1, h2⟩ := image_subset_nonunits_valuationSubring P ((ne_top_iff_one _).2 fun ⟨d, a, h, k⟩ =>
      H d (by rwa [← @inj a (f ^ (d + 1)) (by simp [k])]))
    obtain ⟨g, hg, c, hc⟩ := h V (e.codRestrict V fun a => h1 ⟨0, a, by simp⟩)
    replace hc : e f = e g * c := congrArg Subtype.val hc
    have : V.valuation (e g / e f) < 1 :=
      h2 ⟨⟨e g / e f, 1, g, by simpa using mem_sup_left hg, by simp [f0]⟩, ⟨0, g, by simpa, by simp [f0]⟩, rfl⟩
    replace := mul_lt_one_of_lt_of_le this (V.valuation_le_one c)
    rw [← _root_.map_mul, div_mul_eq_mul_div, ← hc, div_self f0, map_one] at this
    exact this.false
  have red : J ^ (d + 1) ≤ I * J ^ d :=
    (sup_pow_le _ _ _).trans (sup_le le_rfl (by rwa [span_singleton_pow, span_singleton_le_iff_mem]))
  refine ⟨d, fun n => (?_ : J ^ (d + n) ≤ I ^ n) (fJ _)⟩
  induction n with
  | zero => simp
  | succ n ih => calc
      _ = J ^ (d + 1) * J ^ n := by ring
      _ ≤ I * J ^ d * J ^ n := Ideal.mul_mono_left red
      _ ≤ _ := by rw [mul_assoc, ← pow_add, pow_succ']; exact Ideal.mul_mono_right ih

theorem half {φ : RingAut A} {a d : ℕ} (hd : 0 < d) (ht : t ^ a ≤ φ • t) (hz : φ⁻¹ • z ≤ z ^ 2) :
    t ^ ((2 * a + 2) * d) * (t * z) ^ d ≤ t ^ 2 * φ • (t * z) ^ (2 * d) := by
  rw [smul_pow', smul_mul', mul_pow _ _ (2 * d), ← mul_assoc, pow_mul (φ • z), ← smul_pow' φ z]
  refine mul_mono (le_trans ?_ (Ideal.mul_mono_right (pow_right_mono ht _)))
    (pow_right_mono ((mul_le_inf.trans inf_le_right).trans (subset_pointwise_smul_iff.2 hz)) _)
  rw [← pow_mul, ← pow_add]; exact pow_le_pow_right (by nlinarith)

theorem frob {σ : Type} [Finite σ] {φ : RingAut A} {x : σ → A} {a : ℕ} (ha : 2 ≤ a) (h : ∀ i, x i ∈ m ∧ φ (x i) = x i ^ a) :
    span (Set.range x) ≤ m ∧ φ • span (Set.range x) ≤ span (Set.range x) ^ 2 ∧
      ∀ᶠ n : ℕ in atTop, span (Set.range x) ^ n ≤ φ • span (Set.range x) := by
  refine ⟨span_le.2 (Set.range_subset_iff.2 fun i => (h i).1), map_le_iff_le_comap.2 (span_le.2 (Set.range_subset_iff.2 fun i => ?_)), ?_⟩
  · change φ _ ∈ span (Set.range x) ^ 2
    rw [(h i).2]; exact pow_le_pow_right ha (pow_mem_pow mem_span_range_self _)
  obtain ⟨n, hn⟩ := exists_pow_le_of_le_radical_of_fg (I := span (Set.range x)) (J := φ • span (Set.range x))
    (span_le.2 (Set.range_subset_iff.2 fun i => ⟨a, (h i).2 ▸ smul_mem_pointwise_smul φ _ _ mem_span_range_self⟩))
    (Submodule.fg_span (Set.finite_range x))
  exact eventually_atTop.2 ⟨n, fun k h => (pow_le_pow_right h).trans hn⟩

variable [IsAdicComplete m A]

theorem nakayama (fg : J.FG) (h : I ≤ J ⊔ m * I) : I ≤ J := by
  intro x hx
  obtain ⟨r, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have (n : ℕ) (c : Fin r → A) (hc : x - c ⬝ᵥ g ∈ m ^ n * I) :
      ∃ d : Fin r → A, x - d ⬝ᵥ g ∈ m ^ (n + 1) * I ∧ ∀ i, c i - d i ∈ m ^ n := by
    have := Ideal.mul_mono_right h hc
    rw [Ideal.mul_sup, ← mul_assoc, ← pow_succ] at this
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 this
    obtain ⟨d, hd, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 hy
    refine ⟨c + d, ?_, by simpa⟩
    rw [add_dotProduct, ← sub_sub, ← e]; simpa [Finsupp.sum_fintype, dotProduct]
  choose! F h1 h2 using this
  let c (n : ℕ) : Fin r → A := n.rec 0 F
  have hc (n) : x - c n ⬝ᵥ g ∈ m ^ n * I := Nat.rec (by simpa [c]) (fun n => h1 n _) n
  choose d hd using fun i => IsPrecomplete.prec' (I := m) (c · i) ((AdicCompletion.isAdicCauchy_iff m A _).2 fun n =>
    SModEq.sub_mem.2 (by simpa using h2 n _ (hc n) i))
  refine mem_span_range_iff_exists_fun.2 ⟨d, Eq.symm ((IsHausdorff.eq_iff_smodEq (I := m)).2 fun n => ?_)⟩
  exact .trans (y := c n ⬝ᵥ g) (SModEq.sub_mem.2 (by simpa using (mul_le_inf (hc n)).1)) (.sum fun i _ => (hd i n).mul .rfl)

theorem walk (fg : J.FG) {φ : RingAut A} (hJ : φ • J = J) (tm : t ≤ m) (zm : z ≤ m) (ht : φ • t ≤ t ^ 2) (hz : φ⁻¹ • z ≤ z ^ 2)
    (h : u ≤ J ⊔ (t ^ 2 * φ • u ⊔ z ^ 2 * φ⁻¹ • u)) : u ≤ J := by
  have step {φ : RingAut A} {t} (tm : t ≤ m) (ht : φ • t ≤ t ^ 2) (i : ℤ) :
      m ^ i.natAbs * φ ^ i • (t ^ 2 * φ • u) ≤ m * (m ^ (i + 1).natAbs * φ ^ (i + 1) • u) := by
    rw [smul_mul', smul_smul, ← zpow_add_one, ← mul_assoc, ← mul_assoc, ← pow_succ']
    refine Ideal.mul_mono_left ?_
    obtain i0 | i0 := lt_or_ge i 0
    · exact (mul_le_inf.trans inf_le_left).trans (pow_le_pow_right (by omega))
    rw [show (i + 1).natAbs + 1 = i.natAbs + 2 by omega, pow_add, smul_pow']
    refine Ideal.mul_mono_right (pow_right_mono ?_ _)
    induction i, i0 using Int.le_induction with
    | base => simpa
    | succ i _ ih =>
      rw [zpow_add_one, mul_smul]
      exact (pointwise_smul_le_pointwise_smul_iff.2 (ht.trans (pow_le_self two_ne_zero))).trans ih
  let w (i : ℤ) := m ^ i.natAbs * φ ^ i • u
  refine le_trans (le_iSup_of_le 0 (by simp [w])) (nakayama (m := m) (I := ⨆ i, w i) fg (iSup_le fun i => ?_))
  refine (Ideal.mul_mono_right (pointwise_smul_le_pointwise_smul_iff.2 h)).trans ?_
  simp only [Ideal.smul_sup, Ideal.mul_sup]
  refine sup_le_sup ((mul_le_inf.trans inf_le_right).trans (Eq.le ((MulAction.stabilizer _ J).zpow_mem hJ i)))
    (sup_le ((step tm ht i).trans (Ideal.mul_mono_right (le_iSup w _))) (le_trans ?_ (Ideal.mul_mono_right (le_iSup w (-(-i + 1))))))
  simpa only [w, inv_zpow', neg_neg, Int.natAbs_neg] using step zm hz (-i)

theorem mem_radical {σ κ : Type} [Finite σ] [Finite κ] (fg : J.FG) (φ : RingAut A) (hJ : φ • J = J) {x : σ → A} {y : κ → A}
    {a b N : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : ∀ i, x i ∈ m ∧ φ (x i) = x i ^ a) (hy : ∀ i, y i ∈ m ∧ φ⁻¹ (y i) = y i ^ b)
    (h : ∀ i k (M : ℕ), ∃ d, ∀ n : ℕ, ((x i * y k) ^ N) ^ (d + n) ∈ (J ⊔ (span (Set.range x) ⊔ span (Set.range y)) ^ M) ^ n)
    (i k) : x i * y k ∈ J.radical := by
  obtain ⟨t1, t2, t3⟩ := frob ha hx
  obtain ⟨z1, z2, z3⟩ := frob hb hy
  obtain ⟨c, t3, z3⟩ := (t3.and z3).exists
  set t := span (Set.range x)
  set z := span (Set.range y)
  obtain ⟨C, C0, hC⟩ : ∃ C > 0, ∀ M, ∀ᶠ n : ℕ in atTop, (t * z) ^ (C * (n + 1)) ≤ J ⊔ (t ⊔ z) ^ (M * (n + 1)) := by
    rw [show t * z = span (Set.range x * Set.range y) from span_mul_span' _ _]
    refine Set.Finite.induction_on_subset _ ((Set.finite_range x).mul (Set.finite_range y)) ⟨1, by simp⟩ ?_
    rintro _ s ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ - - ⟨C, C0, hC⟩
    refine ⟨N * 2 + C, by omega, fun M => ?_⟩
    obtain ⟨d, hd⟩ := h i k M
    filter_upwards [hC M, eventually_ge_atTop d] with n h1 h2
    rw [span_insert, add_mul]
    refine sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ h1)
    rw [span_singleton_pow, span_singleton_le_iff_mem, mul_assoc N, pow_mul _ N, pow_mul _ M]
    exact pow_mem_of_pow_mem _ (sup_le_sup_right (α := Ideal A) (mul_le_inf.trans inf_le_left) _ (sup_pow_le _ _ _ (hd (n + 1)))) (by omega)
  obtain ⟨n, hn⟩ := (hC ((2 * c + 2) * C + (2 * c + 2) * C)).exists
  rw [add_mul _ _ (n + 1), mul_assoc _ C] at hn
  have d0 : 0 < C * (n + 1) := by positivity
  generalize C * (n + 1) = d at hn d0
  refine ⟨2 * d, walk (u := (t * z) ^ (2 * d)) fg hJ t1 z1 t2 z2 ?_ (pow_mem_pow (mul_mem_mul mem_span_range_self mem_span_range_self) _)⟩
  conv_lhs => rw [two_mul, pow_add]
  refine (Ideal.mul_mono_left (hn.trans (sup_le_sup_left sup_pow_add_le_pow_sup_pow _))).trans ?_
  rw [Ideal.sup_mul, Ideal.sup_mul]
  exact sup_le_sup (mul_le_inf.trans inf_le_left) (sup_le_sup (half d0 t3 z2) (mul_comm z t ▸ half d0 z3 (by rwa [inv_inv])))

end ArtinSoluble.C.Rec.RadicalValuativeCriterion
