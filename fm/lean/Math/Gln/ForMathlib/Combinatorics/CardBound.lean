import Gln.ForMathlib.Compatibility02.Lemmas

namespace Set

variable {α β : Type*} {s t : Set α} {x y : ℝ}

def CardLE (s : Set α) (x : ℝ) : Prop := s.Finite ∧ (s.ncard : ℝ) ≤ x

theorem cardLE_natCast_iff {n : ℕ} : s.CardLE n ↔ s.encard ≤ n := by
  rw [CardLE, Nat.cast_le, encard_le_coe_iff_finite_ncard_le]

theorem CardLE.mono (h : t.CardLE x) (hst : s ⊆ t) (hxy : x ≤ y) : s.CardLE y :=
  ⟨h.1.subset hst, by grw [ncard_le_ncard hst h.1, h.2, hxy]⟩

theorem CardLE.union (hs : s.CardLE x) (ht : t.CardLE y) : (s ∪ t).CardLE (x + y) :=
  ⟨hs.1.union ht.1, by grw [ncard_union_le, Nat.cast_add, hs.2, ht.2]⟩

theorem CardLE.biUnion {ι : Type*} (I : Finset ι) {s : ι → Set α} {x : ι → ℝ}
    (h : ∀ i ∈ I, (s i).CardLE (x i)) : (⋃ i ∈ I, s i).CardLE (∑ i ∈ I, x i) := by
  refine ⟨I.finite_toSet.biUnion fun i hi ↦ (h i hi).1, ?_⟩
  grw [I.set_ncard_biUnion_le, Nat.cast_sum]
  exact Finset.sum_le_sum fun i hi ↦ (h i hi).2

theorem CardLE.image (h : s.CardLE x) (f : α → β) : (f '' s).CardLE x :=
  ⟨h.1.image f, by grw [ncard_image_le h.1, h.2]⟩

theorem CardLE.of_injOn {t : Set β} (h : t.CardLE x) {f : α → β} (maps : MapsTo f s t)
    (inj : InjOn f s) : s.CardLE x :=
  ⟨h.1.of_injOn maps inj, by grw [ncard_le_ncard_of_injOn f maps inj h.1, h.2]⟩

theorem CardLE.biUnion_of_cardLE {t : Set β} (h : t.CardLE x) {s : β → Set α} (hy : 0 ≤ y)
    (hs : ∀ b ∈ t, (s b).CardLE y) : (⋃ b ∈ t, s b).CardLE (x * y) := by
  obtain ⟨T, rfl⟩ := h.1.exists_finset_coe
  exact (CardLE.biUnion T hs).mono subset_rfl (by grw [← h.2]; simp)

theorem CardLE.of_fibers {t : Set β} (h : t.CardLE x) {f : α → β} (maps : MapsTo f s t)
    (hy : 0 ≤ y) (fiber : ∀ b ∈ t, {a ∈ s | f a = b}.CardLE y) : s.CardLE (x * y) :=
  (h.biUnion_of_cardLE hy fiber).mono (fun _ ha ↦ mem_biUnion (maps ha) ⟨ha, rfl⟩) le_rfl

theorem encard_le_mul_of_encard_fiber_le {f : α → β} {m n : ℕ} (image_le : (f '' s).encard ≤ m)
    (fiber_le : ∀ a ∈ s, {b ∈ s | f b = f a}.encard ≤ n) : s.encard ≤ (m * n : ℕ) := by
  simp only [← cardLE_natCast_iff] at image_le fiber_le ⊢
  exact mod_cast image_le.of_fibers (mapsTo_image f s) n.cast_nonneg (forall_mem_image.2 fiber_le)

theorem CardLE.pi {ι : Type*} [Fintype ι] {s : ι → Set α} {x : ι → ℝ}
    (h : ∀ i, (s i).CardLE (x i)) : (univ.pi s).CardLE (∏ i, x i) := by
  refine ⟨Finite.pi fun i ↦ (h i).1, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi s), Nat.card_pi, Nat.cast_prod]
  gcongr with i
  exact (h i).2

theorem CardLE.pi_pow {ι : Type*} [Fintype ι] {s : ι → Set α} (h : ∀ i, (s i).CardLE x) :
    (univ.pi s).CardLE (x ^ Fintype.card ι) := by
  simpa using CardLE.pi h

theorem _root_.Int.abs_card_Icc_ceil_floor_sub_le {a b : ℝ} (hab : a ≤ b) :
    |((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) - (b - a)| ≤ 1 := by
  have ceil_le : ⌈a⌉ ≤ ⌊b⌋ + 1 := (Int.ceil_mono hab).trans (Int.ceil_le_floor_add_one b)
  have card_eq : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = ⌊b⌋ + 1 - ⌈a⌉ :=
    mod_cast Int.card_Icc_of_le _ _ ceil_le
  rw [card_eq, abs_le]
  constructor
  · linarith [Int.lt_floor_add_one b, Int.ceil_lt_add_one a]
  · linarith [Int.floor_le b, Int.le_ceil a]

theorem _root_.Int.abs_ncard_triangle_sub_le {β γ : ℝ} (pos : 0 < γ) (n : ℕ) {T : Set (ℤ × ℤ)}
    (hT : ∀ u v : ℤ, (u, v) ∈ T ↔ 0 ≤ v ∧ (u : ℝ) ∈ Icc (β * v) (β * v + γ * (n - v))) :
    T.Finite ∧ |(T.ncard : ℝ) - γ / 2 * n ^ 2| ≤ (γ + 1) * (n + 1) := by
  let row (v : ℕ) : Finset ℤ := Finset.Icc ⌈β * v⌉ ⌊β * v + γ * (n - v)⌋
  have T_eq : T = ((Finset.range (n + 1)).sigma row).image fun x ↦ (x.2, (x.1 : ℤ)) := by
    ext ⟨u, v⟩
    simp only [hT, row, mem_Icc, Finset.coe_image, mem_image, Sigma.exists, Finset.mem_coe,
      Finset.mem_sigma, Finset.mem_Icc, Int.ceil_le, Int.le_floor, Prod.mk.injEq]
    constructor
    · rintro ⟨v_nonneg, left, right⟩
      lift v to ℕ using v_nonneg
      push_cast at left right
      have v_le : (v : ℝ) ≤ n := by nlinarith
      exact ⟨v, u, ⟨Finset.mem_range_succ_iff.2 (mod_cast v_le), left, right⟩, rfl, rfl⟩
    · rintro ⟨v, u, ⟨-, left, right⟩, rfl, rfl⟩
      exact ⟨by simp, mod_cast left, mod_cast right⟩
  have rows : |∑ v ∈ Finset.range (n + 1), ((row v).card - γ * (n - v))| ≤ n + 1 := by
    grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ 1 fun v hv ↦ ?_]
    · simp
    have v_le : (v : ℝ) ≤ n := mod_cast Finset.mem_range_succ_iff.1 hv
    simpa only [add_sub_cancel_left] using Int.abs_card_Icc_ceil_floor_sub_le
      (le_add_of_nonneg_right (a := β * v) (mul_nonneg pos.le (sub_nonneg.2 v_le)))
  have card_eq : T.ncard = ∑ v ∈ Finset.range (n + 1), (row v).card := by
    rw [T_eq, ncard_coe_finset, Finset.card_image_of_injective _ fun x y eq ↦ by grind,
      Finset.card_sigma]
  have lengths : ∑ v ∈ Finset.range (n + 1), γ * (n - v) = γ / 2 * n ^ 2 + γ * n / 2 := by
    convert Finset.sum_range_sub' (fun v : ℕ ↦ γ / 2 * (n - v) * (n + 1 - v)) (n + 1) using 2 <;>
      push_cast <;> ring
  have count : |(T.ncard : ℝ) - (γ / 2 * n ^ 2 + γ * n / 2)| ≤ (n + 1 : ℝ) := by
    rwa [card_eq, Nat.cast_sum, ← lengths, ← Finset.sum_sub_distrib]
  rw [abs_le] at count ⊢
  exact ⟨T_eq ▸ Finset.finite_toSet _, by nlinarith [count.1], by nlinarith [count.2]⟩

end Set

theorem Real.exists_classes_mul_abs_sub_le {P L : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) :
    ∃ f : ℝ → SignType × ℤ, (f '' {r | |log r| ≤ L}).CardLE (18 * L * P) ∧
      ∀ r s, f r = f s → P * |r - s| ≤ |r| := by
  refine ⟨fun r ↦ (SignType.sign r, ⌊2 * P * log r⌋), ?few, fun r s same ↦ ?close⟩
  case few =>
    let x := 2 * P * L
    have large : 2 ≤ x := by nlinarith
    let box : Finset (SignType × ℤ) := .univ ×ˢ .Icc ⌊-x⌋ ⌊x⌋
    have card_eq : (box.card : ℤ) = 3 * (⌊x⌋ + 1 - ⌊-x⌋) := by
      rw [Finset.card_product, Nat.cast_mul,
        Int.card_Icc_of_le _ _ (Int.le_add_one (Int.floor_mono (by linarith)))]
      rfl
    refine Set.CardLE.mono ⟨box.finite_toSet, le_rfl⟩ (Set.image_subset_iff.2 fun r hr ↦ ?_) ?_
    · have le : |2 * P * log r| ≤ x := by grw [abs_mul, abs_of_pos (by positivity), hr.out]
      simpa [box] using ⟨Int.floor_mono (neg_le_of_abs_le le), Int.floor_mono (le_of_abs_le le)⟩
    · rify at card_eq
      rw [Set.ncard_coe_finset, card_eq]
      linarith [Int.floor_le x, Int.lt_floor_add_one (-x)]
  case close =>
    obtain ⟨sign_eq, floor_eq⟩ := Prod.mk.inj same
    let t := log s - log r
    have close : 2 * P * |t| < 1 := by
      simpa [← mul_sub, abs_mul, abs_of_pos (one_pos.trans_le hP)] using
        Int.abs_sub_lt_one_of_floor_eq_floor floor_eq.symm
    have polar (x : ℝ) : SignType.sign x * exp (log x) = x := by
      obtain rfl | ne := eq_or_ne x 0 <;> simp [*, exp_log_eq_abs]
    have s_eq := calc s = SignType.sign r * exp (log r + t) := by simp [t, sign_eq, polar]
      _ = r * exp t := by rw [exp_add, ← mul_assoc, polar]
    calc P * |r - s| = P * |exp t - 1| * |r| := by
          rw [s_eq, abs_sub_comm, ← mul_sub_one, abs_mul]
          ring
      _ ≤ P * (2 * |t|) * |r| := by grw [abs_exp_sub_one_le (by nlinarith [abs_nonneg t])]
      _ ≤ |r| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)

namespace MvPolynomial

variable {ι R : Type*} [Fintype ι] {x : ℝ} {D : ℕ}

theorem cardLE_of_grid_subset [CommRing R] [IsDomain R] {S : Set (MvPolynomial ι R)} {U : Set R}
    (hS : S.CardLE x) (ne_zero : 0 ∉ S) (degree_le : ∀ P ∈ S, P.totalDegree ≤ D)
    (cover : ∀ t : ι → R, (∀ j, t j ∈ U) → ∃ P ∈ S, eval t P = 0) : U.CardLE (x * D) := by
  obtain ⟨S, rfl⟩ := hS.1.exists_finset_coe
  suffices U.CardLE (S.card * D : ℕ) from this.mono subset_rfl (by grw [← hS.2]; simp)
  by_contra large
  rw [Set.cardLE_natCast_iff, not_le] at large
  obtain ⟨V, subset, card_eq⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt large)
  lift V to Finset R using Set.finite_of_encard_eq_coe card_eq
  have degree_lt (j : ι) : (∏ P ∈ S, P).degreeOf j < V.card :=
    calc (∏ P ∈ S, P).degreeOf j ≤ ∑ P ∈ S, P.totalDegree := by
          grw [degreeOf_le_totalDegree, totalDegree_finsetProd]
      _ ≤ S.card * D := Finset.sum_le_card_nsmul _ _ _ degree_le
      _ < V.card := Nat.lt_of_succ_le (mod_cast card_eq.ge)
  have vanishes (t : ι → R) (ht : ∀ j, t j ∈ V) : eval t (∏ P ∈ S, P) = 0 := by
    obtain ⟨P, hP, root⟩ := cover t fun j ↦ subset (ht j)
    rw [map_prod, Finset.prod_eq_zero hP root]
  have prod_eq_zero : ∏ P ∈ S, P = 0 :=
    eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ V) degree_lt vanishes
  exact ne_zero (by simpa [Finset.prod_eq_zero_iff] using prod_eq_zero)

end MvPolynomial

theorem Set.Finite.exists_natCast_notMem {R : Type*} [AddMonoidWithOne R] [CharZero R] {B : Set R}
    (hB : B.Finite) : ∃ n ≤ B.ncard, (n : R) ∉ B := by
  by_contra! mem
  exact Nat.not_succ_le_self _ <| Set.le_ncard_of_inj_on_range Nat.cast
    (fun n hn ↦ mem n (Nat.le_of_lt_succ hn)) (fun _ _ _ _ eq ↦ Nat.cast_injective eq) hB

theorem Monotone.exists_gap {ι α : Type*} [Fintype ι] [LinearOrder α] {u : ℕ → α}
    (mono : Monotone u)
    (a : ι → α) : ∃ j ≤ Fintype.card ι, ∀ i, u j < a i → u (j + 1) < a i := by
  by_contra! crowded
  choose f lower upper using fun j : Fin (Fintype.card ι + 1) ↦ crowded j j.is_le
  have increasing : StrictMono (a ∘ f) :=
    fun j j' lt ↦ ((upper j).trans (mono lt)).trans_lt (lower j')
  simpa using Fintype.card_le_of_injective f increasing.injective.of_comp
