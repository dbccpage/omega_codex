import Mathlib
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open Filter Topology Set Polynomial
namespace ArtinSoluble.Z.K.Good
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_root {ζ : PadicAlgCl p} {m : ℕ} (hm : ¬ p ∣ m) (h : ζ ^ m = 1) : ‖ζ‖ = 1 :=
  (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero (by rintro rfl; simp at hm), h⟩).norm_eq_one

theorem norm_nat {m : ℕ} (hm : ¬ p ∣ m) : ‖(m : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact hp.out.coprime_iff_not_dvd.2 hm

theorem norm_sub_le_max {K : Type} [NormedField K] [IsUltrametricDist K] (a b : K) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem root_eq_one {ζ : PadicAlgCl p} {m : ℕ} (hm : ¬ p ∣ m) (h : ζ ^ m = 1) (l : ‖ζ - 1‖ < 1) : ζ = 1 := by
  by_contra n
  have : ‖∑ i ∈ Finset.range m, (ζ ^ i - 1)‖ ≤ ‖ζ - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => by
      rw [← geom_sum_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by simp [norm_root hm h])
  simp [geom_sum_eq n, h, norm_nat hm] at this; linarith

theorem root_eq {ζ η : PadicAlgCl p} {m : ℕ} (hm : ¬ p ∣ m) (h : ζ ^ m = 1) (h' : η ^ m = 1) (l : ‖ζ - η‖ < 1) : ζ = η := by
  have n := norm_root hm h'
  exact eq_of_div_eq_one (root_eq_one hm (by simp [div_pow, h, h'])
    (by rwa [div_sub_one (by rintro rfl; simp at n), norm_div, n, div_one]))

theorem not_dvd_two (o : p ≠ 2) (e : ℕ) : ¬ p ∣ 2 ^ e := fun h =>
  o ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow h))

theorem norm_gal (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x) : ‖σ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv σ x).symm

abbrev fin (s : Finset (PadicAlgCl p)) := IntermediateField.adjoin ℚ_[p] (s : Set (PadicAlgCl p))

theorem compact_fin (s : Finset (PadicAlgCl p)) : IsCompact {x | x ∈ fin s ∧ ‖x‖ ≤ 1} := by
  let W := (fin s).toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[p] W := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have := FiniteDimensional.proper ℚ_[p] W
  convert (isCompact_closedBall (0 : W) 1).image continuous_subtype_val
  ext x; exact ⟨fun h => ⟨⟨x, h.1⟩, mem_closedBall_zero_iff.2 h.2, rfl⟩, fun ⟨y, h, e⟩ => e ▸ ⟨y.2, mem_closedBall_zero_iff.1 h⟩⟩

theorem pigeon (s : Finset (PadicAlgCl p)) (u : ℕ → PadicAlgCl p) (h : ∀ n, u n ∈ fin s ∧ ‖u n‖ ≤ 1) :
    ∃ a b, a < b ∧ ‖u b - u a‖ < 1 := by
  obtain ⟨_, -, φ, m, t⟩ := (compact_fin s).tendsto_subseq h
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.1 t.cauchySeq 1 one_pos
  exact ⟨_, _, m n.lt_succ_self, by simpa [dist_eq_norm] using hn (n + 1) n.le_succ⟩

theorem exists_teich {u : PadicAlgCl p} (h : ‖u‖ = 1) : ∃ (a m : ℕ) (η : _), ¬ p ∣ m ∧ η ^ m = 1 ∧ ‖u ^ p ^ a - η‖ < 1 := by
  obtain ⟨a, b, l, e⟩ := pigeon {u} (u ^ ·) fun n => ⟨pow_mem (IntermediateField.subset_adjoin _ _ (by simp)) _, by simp [h]⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l.le
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) p hp.out.ne_one
  have : NeZero m := ⟨by rintro rfl; simp at hm⟩
  rw [pow_add, ← mul_sub_one, norm_mul, norm_pow, h, one_pow, one_mul, pow_mul] at e
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) m
  have q := congrArg (eval (u ^ p ^ k)) (X_pow_sub_one_eq_prod (NeZero.pos m) hζ)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at q
  rw [q, norm_prod] at e
  by_contra! H
  exact e.not_ge (Finset.one_le_prod₀ fun η hη => H k m η hm ((mem_nthRootsFinset (NeZero.pos m) _).1 hη))

theorem coeff_le {K : Type} [NormedField K] [IsUltrametricDist K] (s : Finset K) (h1 : ∀ a ∈ s, ‖a‖ ≤ 1)
    (h2 : ∀ a ∈ s, ∀ b ∈ s, ‖a - b‖ < 1 → a = b) {r : ℝ} (r0 : 0 ≤ r) (P : K[X]) (d : P.degree < s.card)
    (h : ∀ a ∈ s, ‖P.eval a‖ ≤ r) : ∀ i, ‖P.coeff i‖ ≤ r := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => intro i; simpa [(degree_lt_iff_coeff_zero _ _).1 d i (by simp)]
  | insert a s ha ih =>
    obtain ⟨Q, e⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := P)
    have q := ih (by grind) (fun a ha b hb => h2 a (by simp [ha]) b (by simp [hb])) Q (by
      by_cases z : Q = 0
      · simp [z]
      have := congrArg natDegree e
      rw [natDegree_sub_C, natDegree_mul (X_sub_C_ne_zero _) z, natDegree_X_sub_C] at this
      rw [← natDegree_lt_iff_degree_lt (by rintro rfl; simp at this; omega), Finset.card_insert_of_notMem ha] at d
      rw [← natDegree_lt_iff_degree_lt z]; omega) fun b hb => by
      have e := congrArg (‖eval b ·‖) e
      simp only [eval_sub, eval_C, eval_mul, eval_X, norm_mul] at e
      exact (le_mul_of_one_le_left (norm_nonneg _) (not_lt.1 fun l => ha (h2 b (by simp [hb]) a (by simp) l ▸ hb))).trans
        (e.ge.trans ((norm_sub_le_max _ _).trans (max_le (h _ (by simp [hb])) (h _ (by simp)))))
    intro i
    rw [sub_eq_iff_eq_add.1 e, coeff_add, sub_mul, coeff_sub, coeff_C_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_sub_le_max _ _).trans (max_le ?_ ?_)) ?_)
    · cases i <;> simp [r0, q]
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h1 _ (by simp))).trans (q i)
    · cases i <;> simp [r0, h]

theorem norm_unramified (E : IntermediateField ℚ_[p] (PadicAlgCl p)) {ζ : PadicAlgCl p} {m : ℕ} (hm : ¬ p ∣ m) (h : ζ ^ m = 1)
    (P : E[X]) : ∃ y ∈ E, ‖y‖ = ‖aeval ζ P‖ := by
  classical
  have i : IsIntegral E ζ := Algebra.IsIntegral.isIntegral ζ
  have d := degree_modByMonic_lt P (minpoly.monic i)
  rw [← minpoly.aeval_modByMonic_minpoly]; generalize P %ₘ minpoly E ζ = P at d
  let s := ((minpoly E ζ).rootSet (PadicAlgCl p)).toFinset
  have c : ∀ a ∈ s, a ^ m = 1 ∧ ‖aeval a P‖ = ‖aeval ζ P‖ := fun a ha => by
    obtain ⟨σ, rfl⟩ := ((isConjRoot_iff_mem_minpoly_rootSet i).2 (mem_toFinset.1 ha)).symm.exists_algEquiv
    exact ⟨by rw [← map_pow, h, map_one], by rw [aeval_algHom_apply]; exact norm_gal (σ.restrictScalars _) _⟩
  have q := coeff_le s (fun a ha => (norm_root hm (c a ha).1).le) (fun a ha b hb => root_eq hm (c a ha).1 (c b hb).1)
    (norm_nonneg (aeval ζ P)) (P.map (algebraMap _ _)) (by
      rwa [degree_map, toFinset_card, card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable E ζ) (IsAlgClosed.splits _),
        ← degree_eq_natDegree (minpoly.ne_zero i)]) fun a ha => by rw [eval_map_algebraMap, (c a ha).2]
  obtain ⟨n, -, hn⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.range (P.natDegree + 1)) fun n => P.coeff n • ζ ^ n
  rw [← aeval_eq_sum_range, Algebra.smul_def, norm_mul, norm_pow, norm_root hm h, one_pow, mul_one] at hn
  exact ⟨_, (P.coeff n).2, le_antisymm (by simpa using q n) hn⟩

variable (j : ℂ ≃+* PadicAlgCl p)

def unr (s : Finset (PadicAlgCl p)) : Subfield ℂ :=
  (IntermediateField.adjoin ℚ_[p] ((s : Set (PadicAlgCl p)) ∪ {z | ∃ m : ℕ, ¬ p ∣ m ∧ z ^ m = 1})).toSubfield.comap j.toRingHom

theorem norm_unr (s : Finset (PadicAlgCl p)) {x : PadicAlgCl p}
    (hx : x ∈ IntermediateField.adjoin ℚ_[p] ((s : Set (PadicAlgCl p)) ∪ {z | ∃ m : ℕ, ¬ p ∣ m ∧ z ^ m = 1})) :
    ∃ y ∈ fin s, ‖y‖ = ‖x‖ := by
  obtain ⟨t, ht, hx⟩ := IntermediateField.exists_finset_of_mem_adjoin hx
  have : ∀ z ∈ t, ∃ m, ¬ p ∣ m ∧ (z ∈ s ∨ z ^ m = 1) := fun z hz =>
    (ht hz).elim (fun h => ⟨1, hp.out.not_dvd_one, .inl h⟩) fun ⟨m, a, b⟩ => ⟨m, a, .inr b⟩
  choose! m hm e using this
  have hM : ¬ p ∣ ∏ z ∈ t, m z := fun h => let ⟨z, a, b⟩ := hp.out.prime.exists_mem_finset_dvd h; hm z a b
  have : NeZero (∏ z ∈ t, m z) := ⟨fun h => hM (h ▸ dvd_zero _)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (∏ z ∈ t, m z)
  have : x ∈ (IntermediateField.adjoin (fin s) {ζ}).toSubalgebra :=
    (IntermediateField.adjoin_le_iff (T := (IntermediateField.adjoin (fin s) {ζ}).restrictScalars ℚ_[p])).2 (fun z hz => by
      rcases e z hz with h | h
      · exact (IntermediateField.adjoin (fin s) {ζ}).algebraMap_mem ⟨z, IntermediateField.subset_adjoin _ _ h⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m hz
      obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (ξ := z) (by rw [hc, pow_mul, h, one_pow])
      exact pow_mem (IntermediateField.mem_adjoin_simple_self (fin s) ζ) _) hx
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic ζ),
    Algebra.adjoin_singleton_eq_range_aeval] at this
  obtain ⟨P, rfl⟩ := this
  exact norm_unramified _ hM hζ.pow_eq_one P

theorem discrete (s : Finset (PadicAlgCl p)) : ∃ ϖ ∈ unr j s, ‖j ϖ‖ < 1 ∧ ∀ x ∈ unr j s, ‖j x‖ < 1 → ‖j x‖ ≤ ‖j ϖ‖ := by
  obtain ⟨ϖ, h, m⟩ := ((compact_fin s).inter_right (IsUltrametricDist.isClosed_ball 0 1)).exists_isMaxOn
    ⟨0, by simp⟩ continuous_norm.continuousOn
  obtain ⟨ϖ, rfl⟩ := j.surjective ϖ
  refine ⟨ϖ, IntermediateField.adjoin.mono _ _ _ subset_union_left h.1.1, by simpa using h.2, fun x hx l => ?_⟩
  obtain ⟨y, hy, e⟩ := norm_unr s (x := j x) hx
  rw [← e] at l ⊢; exact m ⟨⟨hy, l.le⟩, by simpa⟩

def Fix : Filter (RingAut ℂ) := ⨅ c : ℂ, 𝓟 {s | s c = c}

theorem fix (c : ℂ) : ∀ᶠ s in Fix, s c = c := mem_iInf_of_mem c (mem_principal_self _)

structure Inert (σ : RingAut ℂ) : Prop where
  norm : ∀ z, ‖j (σ z)‖ = ‖j z‖
  root : ∀ {z : ℂ} {m}, ¬ p ∣ m → z ^ m = 1 → σ z = z

theorem exists_move {P : RingAut ℂ → Prop} (h : ∀ᶠ σ in Fix, P σ) : ∃ s : Finset (PadicAlgCl p),
    ∀ t ⊇ (s : Set _), ∀ x, j x ∉ IntermediateField.adjoin ℚ_[p] t →
      ∃ σ, P σ ∧ (∀ z, ‖j (σ z)‖ = ‖j z‖) ∧ (∀ z, j z ∈ t → σ z = z) ∧ σ x ≠ x := by
  obtain ⟨s, f, hs⟩ := (hasBasis_iInf_principal_finite _).eventually_iff.1 h
  refine ⟨(f.image j).toFinset, fun t ht x hx => ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ_[p] t), IntermediateField.mem_fixedField_iff] at hx
  push Not at hx
  obtain ⟨σ, a, b⟩ := hx
  have q (z) (hz : j z ∈ t) : j.symm (σ (j z)) = z := j.symm_apply_eq.2 (a ⟨_, IntermediateField.subset_adjoin _ _ hz⟩)
  exact ⟨j.trans (σ.toRingEquiv.trans j.symm), hs (mem_iInter₂.2 fun z hz => q z (ht (by simpa))), by simp [norm_gal], q,
    fun e => b (j.symm_apply_eq.1 e)⟩

theorem mem_unr {I : Type} {S : Set I} {f : I → ℂ} (h : ∀ᶠ σ in Fix, Inert j σ → ∀ x ∈ S, σ (f x) = f x) :
    ∀ᶠ s in atTop, ∀ x ∈ S, f x ∈ unr j s := by
  obtain ⟨s, hs⟩ := exists_move j h
  filter_upwards [eventually_ge_atTop s] with t ht x hx
  by_contra n
  obtain ⟨σ, a, b, c, d⟩ := hs _ (subset_union_of_subset_left (Finset.coe_subset.2 ht) _) _ n
  exact d (a ⟨b, fun hm e => c _ (.inr ⟨_, hm, by rw [← map_pow, e, map_one]⟩)⟩ x hx)

variable {j} {σ φ : RingAut ℂ}

theorem Inert.eq_one (h : Inert j σ) {u ζ : ℂ} {m : ℕ} (hm : ¬ p ∣ m) (hζ : ζ ^ m = 1) (hu : ‖j u‖ = 1) (e : σ u = ζ * u) :
    ζ = 1 := by
  obtain ⟨a, n, η, hn, r, l⟩ := exists_teich hu
  obtain ⟨η, rfl⟩ := j.surjective η
  have f := h.root (z := η) hn (j.injective (by simpa using r))
  rw [← map_pow, ← map_sub] at l
  have := (norm_sub_le_max _ _).trans_lt (max_lt ((h.norm _).trans_lt l) l)
  rw [← map_sub, map_sub σ, map_pow, e, f, sub_sub_sub_cancel_right, mul_pow, ← sub_one_mul] at this
  have : j (ζ ^ p ^ a) = 1 := root_eq_one hm (by rw [← map_pow, pow_right_comm, hζ]; simp) (by simpa [hu] using this)
  exact (pow_eq_one_iff_of_coprime ((hp.out.coprime_iff_not_dvd.2 hm).pow_left a)).1 ⟨j.map_eq_one_iff.1 this, hζ⟩

theorem aut_mul (z : ℂ) : (σ * φ) z = σ (φ z) := rfl

theorem pow_fix {z : ℂ} (h : σ z = z) (i : ℕ) : (σ ^ i) z = z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ, aut_mul, h, ih]

theorem comm_comb {a ζ : ℂ} (c : ∀ i : ℕ, φ ((σ ^ i) a) = (σ ^ i) (φ a)) (h : σ ζ = ζ) (h' : σ (φ ζ) = φ ζ) (n i : ℕ) :
    φ ((σ ^ i) ((σ ^ n) a + ζ * a)) = (σ ^ i) (φ ((σ ^ n) a + ζ * a)) := by
  have := c (i + n); simp only [pow_add, aut_mul] at this
  simp only [map_add, map_mul, pow_fix h, pow_fix h', c, this]

theorem Inert.eigen (o : p ≠ 2) (h : Inert j σ) (hφ : ∀ z, ‖j (φ z)‖ = ‖j z‖) (e : ℕ) {a ζ : ℂ} {n : ℕ} (hζ : ζ ^ 2 ^ n = 1)
    (a0 : a ≠ 0) (c : ∀ i : ℕ, φ ((σ ^ i) a) = (σ ^ i) (φ a)) (q : (σ ^ 2 ^ e) a = ζ * a) : ∃ η, φ η = η ∧ η ^ 2 ^ e = ζ := by
  induction e generalizing a ζ n with
  | zero =>
    have c := c 1
    simp only [pow_zero, pow_one] at *
    refine ⟨ζ, eq_of_div_eq_one (h.eq_one (u := φ a / a) (not_dvd_two o n) (by simp [div_pow, ← map_pow, hζ]) (by simp [hφ, a0]) ?_), rfl⟩
    rw [map_div₀, ← c, q, map_mul, mul_div_mul_comm]
  | succ e ih =>
    obtain ⟨ξ, rfl, b⟩ : ∃ ξ, ξ ^ 2 = ζ ∧ (σ ^ 2 ^ e) a + ξ * a ≠ 0 := by
      obtain ⟨ξ, r⟩ := IsAlgClosed.exists_pow_nat_eq ζ two_pos
      by_contra! H
      exact a0 ((σ ^ 2 ^ e).map_eq_zero_iff.1 (by linear_combination (H ξ r + H (-ξ) (by simpa)) / 2))
    rw [← pow_mul, ← pow_succ'] at hζ
    have f := h.root (not_dvd_two o _) hζ
    obtain ⟨η, x, y⟩ := ih hζ b (comm_comb c f (h.root (not_dvd_two o (n + 1)) (by rw [← map_pow, hζ, map_one])) _) (by
      rw [pow_succ, pow_mul, sq, aut_mul] at q
      rw [map_add, q, map_mul, pow_fix f]; ring)
    exact ⟨η, x, by rw [pow_succ, pow_mul, y]⟩

variable (j) in
theorem tame (o : p ≠ 2) {P : RingAut ℂ → Prop} (h : ∀ᶠ φ in Fix, P φ) : ∃ φ c, P φ ∧ ∀ σ, Inert j σ → ∀ a,
    (∀ i : ℕ, φ ((σ ^ i) a) = (σ ^ i) (φ a)) → (σ ^ 2 ^ (c + 1)) a = a → (σ ^ 2 ^ c) a = a := by
  obtain ⟨s, hs⟩ := exists_move j h
  choose ζ hζ using fun n => HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (2 ^ n)
  have r {a b} (l : a ≤ b) : ζ a ^ 2 ^ b = 1 := ((hζ a).pow_eq_one_iff_dvd _).2 (pow_dvd_pow _ l)
  obtain ⟨c, hc⟩ : ∃ c, j (ζ c) ∉ fin s := by
    by_contra! H
    have r {a b} (l : a ≤ b) : j (ζ a) ^ 2 ^ b = 1 := by rw [← map_pow, r l, map_one]
    obtain ⟨a, b, l, e⟩ := pigeon s _ fun n => ⟨H n, (norm_root (not_dvd_two o n) (r le_rfl)).le⟩
    exact l.ne (Nat.pow_right_injective le_rfl ((hζ a).unique (j.injective (root_eq (not_dvd_two o b) (r le_rfl) (r l.le) e) ▸ hζ b)))
  obtain ⟨φ, hP, n, -, m⟩ := hs _ le_rfl _ hc
  refine ⟨φ, c, hP, fun σ hσ a co q => by_contra fun H => m ?_⟩
  obtain ⟨η, x, y⟩ := hσ.eigen o n c (ζ := -1) (n := 1) (a := (σ ^ 2 ^ c) a + -1 * a) (by simp) (fun e => H (by linear_combination e))
    (comm_comb co (by simp) (by simp) _) (by
      rw [pow_succ, pow_mul, sq, aut_mul] at q
      rw [map_add, q, map_mul, map_neg, map_one]; ring)
  have : IsPrimitiveRoot η (2 ^ (c + 1)) := IsPrimitiveRoot.iff_orderOf.2
    (orderOf_eq_prime_pow (by rw [y]; norm_num) (by rw [pow_succ, pow_mul, y]; simp))
  obtain ⟨i, -, e⟩ := this.eq_pow_of_pow_eq_one (r c.le_succ)
  rw [← e, map_pow, x]

end ArtinSoluble.Z.K.Good
