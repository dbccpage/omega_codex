import Gln.AbelianVarieties.EllipticCurves.TateComponentLabels

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}

lemma splits_iff (hπ : Irreducible π) {a b : R} :
    (redPoly 0 1 a (-b)).Splits ↔ ∃ l, π ∣ l ^ 2 + a * l - b := by
  have e : redPoly 0 1 a (-b) = X ^ 2 + C (residue R a) * X - C (residue R b) := by
    simp [redPoly, sub_eq_add_neg]
  simp only [dvd_iff_residue hπ, e]
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => ?_⟩
  · obtain ⟨l, hl⟩ := h.exists_eval_eq_zero (by rw [show degree _ = 2 by compute_degree!]; norm_num)
    obtain ⟨l, rfl⟩ := residue_surjective l
    exact ⟨l, by simpa using hl⟩
  · exact .of_natDegree_eq_two (x := residue R l) (by compute_degree!) (by simpa using h)

lemma exists_form_eq {k : Type*} [Field k] [Finite k] {a b : k} (h : a ^ 2 + 4 * b ≠ 0) (u : k) :
    ∃ x y, y ^ 2 + a * x * y - b * x ^ 2 = u := by
  have := Fintype.ofFinite k
  by_cases h2 : ringChar k = 2
  · obtain ⟨y, rfl⟩ := FiniteField.isSquare_of_char_two h2 u
    exact ⟨0, y, by ring⟩
  obtain ⟨y, x, e⟩ := FiniteField.exists_root_sum_quadratic (f := X ^ 2)
    (g := C (-(a ^ 2 + 4 * b)) * X ^ 2 - C (4 * u)) (degree_X_pow 2)
    (by compute_degree!; grind)
    (FiniteField.odd_card_of_char_ne_two h2)
  have := Ring.two_ne_zero h2
  simp only [eval_sub, eval_pow, eval_mul, eval_X, eval_C] at e
  exact ⟨x, (y - a * x) / 2, by field_simp; linear_combination e⟩

lemma val_slope {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {l a y z S : K}
    (ha : v a = 1) (e : l * (y + z) = S - a * y) (hS : v S < max (v y) (v z)) :
    v (l ^ 2 + a * l) < 1 ↔ v y ≠ v z := by
  have key {l a y z : K} (ha : v a = 1) (e : l * (y + z) = S - a * y)
      (hS : v S < max (v y) (v z)) : v l < 1 ↔ v y < v z := by
    refine ⟨fun h => lt_of_not_ge fun h' => ?_, fun h => ?_⟩
    · rw [max_eq_left h'] at hS
      have := congrArg v e
      rw [v.map_sub_eq_of_lt_right (by simpa [ha]), map_mul, map_mul, ha, one_mul] at this
      exact ((mul_le_mul' le_rfl (v.map_add_le le_rfl h')).trans_lt
        (mul_lt_of_lt_one_left (pos_of_gt hS) h)).ne this
    · rw [max_eq_right h.le] at hS
      have : v l * v z < 1 * v z := by
        rw [← v.map_add_eq_of_lt_right h, ← map_mul, e, v.map_add_eq_of_lt_right h, one_mul]
        exact v.map_sub_lt hS (by simpa [ha])
      exact lt_of_mul_lt_mul_right' this
  rw [ne_iff_lt_or_gt, ← key ha e hS, ← key (l := l + a) (a := -a) (by simpa)
    (by linear_combination e) (by rwa [max_comm]), show l ^ 2 + a * l = l * (l + a) by ring, map_mul]
  refine ⟨fun h => of_not_not fun h' => h.not_ge ?_, fun h => h.elim (fun h => ?_) fun h => ?_⟩
  · push Not at h'
    exact one_le_mul h'.1 h'.2
  · rwa [v.map_add_eq_of_lt_right (ha ▸ h), ha, mul_one]
  · have := v.map_sub_eq_of_lt_right (ha ▸ h : _ < v a)
    rw [add_sub_cancel_right, ha] at this
    rwa [this, one_mul]

variable [HenselianLocalRing R] (hπ : Irreducible π) [(V.baseChange K).IsElliptic] (h₃ : V.a₃ = 0)
  (h₄ : V.a₄ = 0) {n : ℕ} {u : R} (h₆ : V.a₆ = π ^ (n + 1) * u) (hu : ¬π ∣ u) (hb : ¬π ∣ V.b₂)
include hπ h₃ h₄ h₆ hu hb

lemma index_nonsplit [Finite (ResidueField R)] (h : ∀ l, ¬π ∣ l ^ 2 + V.a₁ * l - V.a₂) :
    (good K V).index = if Odd (n + 1) then 1 else 2 := by
  have d₃ : π ∣ V.a₃ := by simp [h₃]
  have d₄ : π ∣ V.a₄ := by simp [h₄]
  have d₆ : π ∣ V.a₆ := h₆ ▸ ⟨π ^ n * u, by ring⟩
  split_ifs with hn
  · obtain ⟨m, hm⟩ := hn
    refine AddSubgroup.index_eq_one.2 (eq_top_iff.2 fun P _ => of_not_not fun hP => hu ?_)
    obtain ⟨h0, x, y, hx, hy⟩ := (not_mem_good hπ d₃ d₄ d₆).1 hP
    have := equation_of h0 hx hy
    rw [h₃, h₄, h₆, hm] at this
    by_cases hd : x ∣ y
    · obtain ⟨l, rfl⟩ := hd
      exact dvd_of_sq_mul hπ (a := l ^ 2 + V.a₁ * l - V.a₂ - π * x)
        (fun e => h l ((dvd_sub_left (dvd_mul_right _ _)).1 e)) m (π * x) (by linear_combination this)
    obtain ⟨l, rfl⟩ := (ValuationRing.dvd_total x y).resolve_left hd
    obtain ⟨l, rfl⟩ : π ∣ l := of_not_not fun hl => (exists_inv hπ hl).elim fun w hw =>
      hd ⟨w, by linear_combination -y * hw⟩
    exact dvd_of_sq_mul hπ (a := 1 + π * (V.a₁ * l - V.a₂ * π * l ^ 2 - y * (π * l) ^ 3))
      (fun e => hπ.not_dvd_one ((dvd_add_left (dvd_mul_right _ _)).1 e)) m (π * y)
      (by linear_combination this)
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := (by simpa [Nat.odd_add_one] using hn : Odd n)
  obtain ⟨x, y, e⟩ : ∃ x y : R,
      y ^ 2 + V.a₁ * x * y - V.a₂ * x ^ 2 = π ^ (m + 1) * x ^ 3 + u := by
    obtain ⟨x, y, e⟩ := exists_form_eq (a := residue R V.a₁) (b := residue R V.a₂)
      (by simpa [dvd_iff_residue hπ, b₂, map_ofNat] using hb) (residue R u)
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (residue_surjective x) (residue_surjective y)
    have h0 := (dvd_iff_residue hπ).1 (dvd_refl π)
    by_cases hy : π ∣ 2 * y + V.a₁ * x
    · obtain ⟨x, hx, -⟩ := hensel_cubic hπ (a := π ^ (m + 1)) (b := V.a₂) (c := -V.a₁ * y)
        (d := u - y ^ 2) (x := x) (by simp [dvd_iff_residue hπ, h0, ← e]; ring) (by
          simp only [dvd_iff_residue hπ, h0, b₂, map_ofNat, map_add, map_mul, map_pow, map_neg,
            pow_succ _ m, mul_zero] at hy hb hu ⊢
          grind)
      exact ⟨x, y, by linear_combination -hx⟩
    · obtain ⟨y, hy, -⟩ := hensel_cubic hπ (a := 0) (b := 1) (c := V.a₁ * x)
        (d := -V.a₂ * x ^ 2 - π ^ (m + 1) * x ^ 3 - u) (x := y)
        (by simp [dvd_iff_residue hπ, h0, ← e]; ring) (by simpa using hy)
      exact ⟨x, y, by linear_combination hy⟩
  obtain ⟨Q, Q0, hx, hy⟩ := exists_point (K := K) (V := V) (x := π * (π ^ m * x))
    (y := π * (π ^ m * y)) (by rw [h₃, h₄, h₆]; linear_combination π ^ (2 * m + 2) * e)
  have hQ := (not_mem_good hπ d₃ d₄ d₆).2 ⟨Q0, _, _, hx, hy⟩
  refine AddSubgroup.index_eq_two_iff.2 ⟨Q, fun P => ?_⟩
  by_cases hP : P ∈ good K V
  · exact .inr ⟨hP, fun h => hQ (by simpa using sub_mem h hP)⟩
  refine .inl ⟨of_not_not fun h' => ?_, hP⟩
  obtain ⟨-, _, _, hx', hy'⟩ := (not_mem_good hπ d₃ d₄ d₆).1 hP
  exact (slope_of_add_not_mem hπ d₃ d₄ d₆ hP hQ hx' hy' hx hy h').elim fun l hl => h l hl.1

lemma index_split (h₂ : V.a₂ = 0) : (good K V).index = n + 1 := by
  have d₃ : π ∣ V.a₃ := by simp [h₃]
  have d₄ : π ∣ V.a₄ := by simp [h₄]
  have d₆ : π ∣ V.a₆ := h₆ ▸ ⟨π ^ n * u, by ring⟩
  set v := val R K
  have unit {r : R} (h : ¬π ∣ r) : v (algebraMap R K r) = 1 :=
    le_antisymm (mem_val.2 ⟨r, rfl⟩) (not_lt.1 (mt (val_lt_one hπ).1 h))
  have h₁ : ¬π ∣ V.a₁ := fun h => hb (by simpa [b₂, h₂] using dvd_pow h two_ne_zero)
  have ha := unit h₁
  set p := v (algebraMap R K π) with hp
  have p1 : p < 1 := (val_lt_one hπ).2 dvd_rfl
  have p0 : 0 < p := by simpa [hp, pos_iff_ne_zero] using hπ.ne_zero
  have anti := pow_right_strictAnti₀ p0 p1
  have hN : v (algebraMap R K V.a₆) = p ^ (n + 1) := by simp [h₆, unit hu, hp]
  have neg {P} (h : P ∉ good K V) : -P ∉ good K V := by simpa
  have hx {P} (h : P ∉ good K V) : v (xc P) ≤ max (v (yc P)) (v (yc (-P))) := by
    have := v.map_add (yc P) (yc (-P))
    rw [yCoord_neg (P := P) fun e => h (e ▸ zero_mem _)] at this ⊢
    simpa [h₃, ha, sub_eq_add_neg] using this
  have hy {P} (h : P ∉ good K V) : v (yc P) < 1 := by
    obtain ⟨-, _, y, -, hy⟩ := (not_mem_good hπ d₃ d₄ d₆).1 h
    exact hy ▸ (val_lt_one hπ).2 ⟨y, rfl⟩
  have e {P} (h : P ∉ good K V) : algebraMap R K V.a₆ = -(yc P * yc (-P)) - xc P ^ 3 := by
    have P0 : P ≠ 0 := fun e => h (e ▸ zero_mem _)
    have := equation P0
    simp only [yCoord_neg P0, baseChange_a, h₂, h₃, h₄, map_zero] at this ⊢
    linear_combination -this
  have pos {P} (h : P ∉ good K V) : 0 < max (v (yc P)) (v (yc (-P))) := zero_lt_iff.2 fun m => by
    have x0 := v.zero_iff.1 (le_zero_iff.1 ((hx h).trans_eq m))
    have y0 := v.zero_iff.1 (le_zero_iff.1 ((le_max_left ..).trans_eq m))
    exact (pow_pos p0 _).ne (by simpa [e h, x0, y0] using hN)
  have dom {P} (h : P ∉ good K V) (h' : v (yc (-P)) ≤ v (yc P)) : ∃ i, v (yc P) = p ^ (i + 1) ∧
      (v (yc (-P)) < v (yc P) ∧ 2 * (i + 1) < n + 1 ∨
        v (yc (-P)) = v (yc P) ∧ 2 * (i + 1) = n + 1) := by
    have hx := (hx h).trans_eq (max_eq_left h')
    have Y0 := (pos h).trans_eq (max_eq_left h')
    have h3 : v (xc P ^ 3) < v (yc P) ^ 2 := (map_pow v _ 3).trans_lt
      ((pow_le_pow_left₀ zero_le hx 3).trans_lt (pow_lt_pow_right_of_lt_one₀ Y0 (hy h) (by simp)))
    obtain ⟨-, _, y, -, hy⟩ := (not_mem_good hπ d₃ d₄ d₆).1 h
    obtain ⟨i, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (show y ≠ 0 by rintro rfl; simp [hy] at Y0) hπ
    have hi : v (yc P) = p ^ (i + 1) := by
      simp [hy, unit fun h => hπ.not_isUnit (isUnit_of_dvd_unit h w.isUnit), hp, pow_succ']
    refine ⟨i, hi, h'.lt_or_eq.imp (fun h => ⟨h, anti.lt_iff_gt.1 ?_⟩) fun h => ⟨h, anti.injective ?_⟩⟩ <;>
      simp only [← hN, pow_mul', ← hi, e ‹P ∉ _›]
    · exact v.map_sub_lt (by simpa [sq] using mul_lt_mul_of_pos_left h Y0) h3
    · rw [v.map_sub_eq_of_lt_left (by simpa [sq, h] using h3)]
      simp [h, sq]
  have sub {P Q} (hP : P ∉ good K V) (hQ : Q ∉ good K V)
      (mP : v (yc (-P)) ≤ max (v (yc P)) (v (yc Q))) (mQ : v (yc (-Q)) ≤ max (v (yc P)) (v (yc Q))) :
      P - Q ∈ good K V ↔ v (yc P) = v (yc Q) := by
    obtain rfl | h := eq_or_ne P Q
    · simp
    obtain ⟨-, _, _, hx₁, hy₁⟩ := (not_mem_good hπ d₃ d₄ d₆).1 hP
    obtain ⟨-, _, _, hx₂, hy₂⟩ := (not_mem_good hπ d₃ d₄ d₆).1 (neg hQ)
    obtain ⟨l, hl, -, e⟩ := exists_slope hπ d₃ d₄ d₆ hP (neg hQ) hx₁ hy₁ hx₂ hy₂
      (by rwa [← sub_eq_add_neg, sub_ne_zero])
    simp only [map_add, map_sub, map_mul _ V.a₁, map_mul _ (π * _), zero_mul, map_pow, ← hx₁,
      ← hx₂, ← hy₁, ← hy₂, h₂, h₃, h₄, map_zero, xCoord_neg₆, yCoord_neg (P := Q) fun e => hQ (e ▸ zero_mem _), baseChange_a] at e
    rw [sub_eq_add_neg, ← not_iff_not, hl, h₂, map_zero, sub_zero, ← v.map_neg (yc Q)]
    refine val_slope v (S := xc P ^ 2 + xc P * xc Q + xc Q ^ 2) ha (by linear_combination e) ?_
    rw [v.map_neg]
    set m := max (v (yc P)) (v (yc Q))
    have m0 := (pos hP).trans_le (max_le (le_max_left ..) mP)
    have small {s t : K} (hs : v s ≤ m) (ht : v t ≤ m) : v (s * t) < m := by
      rw [map_mul]
      exact (mul_le_mul' le_rfl ht).trans_lt
        (mul_lt_of_lt_one_left m0 (hs.trans_lt (max_lt (hy hP) (hy hQ))))
    have xP := (hx hP).trans (max_le (le_max_left ..) mP)
    have xQ := (hx hQ).trans (max_le (le_max_right ..) mQ)
    simp only [sq]
    exact v.map_add_lt (v.map_add_lt (small xP xP) (small xP xQ)) (small xQ xQ)
  have pt (i) (hi : 2 * (i + 1) ≤ n + 1) : ∃ Q ∉ good K V, v (yc Q) = p ^ (i + 1) ∧
      v (yc (-Q)) ≤ v (yc Q) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨b, hb⟩ := exists_inv hπ h₁
    obtain ⟨w, hw, -⟩ := hensel_cubic hπ (a := π * π ^ i) (b := 0) (c := -V.a₁) (d := π ^ m * u - 1)
      (x := b * (π ^ m * u - 1)) ⟨π ^ i * (b * (π ^ m * u - 1)) ^ 3, by grind⟩
      (by simpa [dvd_iff_residue hπ, (dvd_iff_residue hπ).1 dvd_rfl] using h₁)
    obtain ⟨Q, Q0, hx, hy⟩ := exists_point (K := K) (V := V) (x := π * (π ^ i * w))
      (y := π * π ^ i) (by rw [h₂, h₃, h₄, h₆, hm]; linear_combination -π ^ (2 * i + 2) * hw)
    refine ⟨Q, (not_mem_good hπ d₃ d₄ d₆).2 ⟨Q0, _, _, hx, hy⟩, by simp [hy, hp, pow_succ'], ?_⟩
    rw [show yc (-Q) = yc Q * algebraMap R K (-1 - V.a₁ * w) by
      simp [yCoord_neg Q0, hx, hy, h₃]; ring, map_mul]
    exact mul_le_of_le_one_right' (mem_val.2 ⟨_, rfl⟩)
  rw [Labels.index_eq (s := .range n) (r := fun P i =>
    v (yc (-P)) ≤ v (yc P) ∧ v (yc P) = p ^ (i + 1) ∧ 2 * (i + 1) ≤ n + 1 ∨
    v (yc P) < v (yc (-P)) ∧ v (yc (-P)) = p ^ (n - i) ∧ n + 1 < 2 * (i + 1) ∧ i < n)
    ⟨fun i => ⟨fun hi => ?_, ?_⟩, fun P hP Q hQ i j hi hj => ?_⟩ fun P hP => ?_,
    Finset.card_range, add_comm]
  · rw [Finset.mem_range] at hi
    obtain h | h := le_or_gt (2 * (i + 1)) (n + 1)
    · obtain ⟨Q, hQ, e, e'⟩ := pt i h
      exact ⟨Q, hQ, .inl ⟨e', e, h⟩⟩
    obtain ⟨Q, hQ, e, e'⟩ := pt (n - i - 1) (by omega)
    obtain ⟨j, hj, h'⟩ := dom hQ e'
    have := anti.injective (hj.symm.trans e)
    exact ⟨-Q, neg hQ, .inr ⟨by simpa using (h'.resolve_right (by omega)).1,
      by rw [neg_neg, e]; congr 1; omega, h, hi⟩⟩
  · rintro ⟨_, _, ⟨-, -, h⟩ | ⟨-, -, -, h⟩⟩ <;> exact Finset.mem_range.2 (by omega)
  · have inj {i j} : p ^ i = p ^ j ↔ i = j := anti.injective.eq_iff
    by_cases h : max (v (yc (-P))) (v (yc (-Q))) ≤ max (v (yc P)) (v (yc Q))
    · rw [sub hP hQ (le_of_max_le_left h) (le_of_max_le_right h)]
      clear * - h hi hj inj
      obtain hi | hi := hi <;> obtain hj | hj := hj <;> grind
    · rw [← neg_mem_iff, neg_sub', sub (neg hP) (neg hQ)
        (by simpa using (not_le.1 h).le.trans' (le_max_left ..))
        (by simpa using (not_le.1 h).le.trans' (le_max_right ..))]
      clear * - h hi hj inj
      obtain hi | hi := hi <;> obtain hj | hj := hj <;> grind
  obtain h | h := le_or_gt (v (yc (-P))) (v (yc P))
  · obtain ⟨i, hi, h'⟩ := dom hP h
    exact ⟨i, .inl ⟨h, hi, by omega⟩⟩
  · obtain ⟨i, hi, h'⟩ := dom (neg hP) (by simpa using h.le)
    replace h' := (h'.resolve_right fun h' => h.ne (by simpa using h'.1)).2
    exact ⟨n - i - 1, .inr ⟨h, by rw [hi]; congr 1; omega, by omega, by omega⟩⟩

omit h₃ h₄ h₆ hu hb [(V.baseChange K).IsElliptic] hπ
theorem index_mult (hk : Finite (ResidueField R) ∨ IsAlgClosed (ResidueField R))
    (hπ : Irreducible π) (h₃ : π ∣ V.a₃) (h₄ : π ∣ V.a₄) (h₆ : π ∣ V.a₆) (hb : ¬π ∣ V.b₂) {n : ℕ}
    (hn : π ^ n ∣ V.Δ) (hn' : ¬π ^ (n + 1) ∣ V.Δ) : (good K V).index =
      if (redPoly 0 1 V.a₁ (-V.a₂)).Splits then n else if Odd n then 1 else 2 := by
  simp only [dvd_iff_residue hπ] at h₃ h₄ h₆
  obtain ⟨r, hr, hr'⟩ := hensel_cubic hπ (a := 0) (b := 6) (c := V.b₂) (d := V.b₄) (x := 0)
    (by simp [dvd_iff_residue hπ, b₄, *]) (by simpa)
  rw [sub_zero, dvd_iff_residue hπ] at hr'
  obtain ⟨b, hb'⟩ := exists_inv hπ hb
  have key (s : R) : ∃ (V' : WeierstrassCurve R) (m : ℕ) (u : R), n = m + 1 ∧
      (good K V').index = (good K V).index ∧ (V'.baseChange K).IsElliptic ∧
      V'.a₁ = V.a₁ + 2 * s ∧ V'.a₂ = V.a₂ - s * V.a₁ + 3 * r - s ^ 2 ∧ V'.a₃ = 0 ∧
      V'.a₄ = 0 ∧ V'.a₆ = π ^ (m + 1) * u ∧ ¬π ∣ u ∧ ¬π ∣ V'.b₂ := by
    let γ : VariableChange R := ⟨1, r, s,
      b * (V.a₁ * (V.a₄ + 2 * r * V.a₂ + 3 * r ^ 2) - 2 * V.a₂ * (V.a₃ + r * V.a₁))⟩
    obtain ⟨k₁, k₂, k₃, k₄, k₆⟩ := smul_a γ V
    have hb : ¬π ∣ (γ • V).b₂ := by simpa [variableChange_b₂, γ, dvd_iff_residue hπ, hr'] using hb
    have hΔ : (γ • V).Δ = V.Δ := by simp [variableChange_Δ, γ]
    have := index_smul (K := K) (V := V) γ
    generalize γ • V = V' at *
    simp only [γ, Units.val_one, one_pow, one_mul, b₂, b₄] at k₁ k₂ k₃ k₄ k₆ hr hb'
    have h₃' : V'.a₃ = 0 := by grind
    have h₄' : V'.a₄ = 0 := by grind
    have h₆' : residue R V'.a₆ = 0 := by simp [*]
    have e : V.Δ = V'.a₆ * -(V'.b₂ ^ 3 + 432 * V'.a₆) := by
      rw [← hΔ]
      simp only [Δ, b₂, b₄, b₆, b₈, h₃', h₄']
      ring
    obtain ⟨u, hu⟩ := ((residue_ne_zero_iff_isUnit _).1 (by
      simpa [dvd_iff_residue hπ, h₆'] using hb)).dvd_mul_right.1 (e ▸ hn)
    have hu' : ¬π ∣ u := fun h =>
      hn' (e ▸ hu ▸ pow_succ π n ▸ (mul_dvd_mul_left _ h).mul_right _)
    obtain _ | m := n
    · exact (hu' ((dvd_iff_residue hπ).2 (by simpa [hu] using h₆'))).elim
    refine ⟨V', m, u, rfl, this, ⟨?_⟩, k₁, k₂, h₃', h₄', hu, hu', hb⟩
    simpa [baseChange, hΔ] using fun h : V.Δ = 0 => hn' (h ▸ dvd_zero _)
  rw [splits_iff hπ]
  split_ifs with h
  · obtain ⟨l, hl⟩ := h
    obtain ⟨s, hs, -⟩ := hensel_cubic hπ (a := 0) (b := 1) (c := V.a₁) (d := -V.a₂ - 3 * r) (x := l)
      (by simpa [dvd_iff_residue hπ, hr', sub_eq_add_neg] using hl) (by
        simp only [dvd_iff_residue hπ, b₂, map_add, map_mul, map_sub, map_pow, map_ofNat,
          map_one, map_zero] at hl hb ⊢
        grind)
    obtain ⟨V', m, u, rfl, e, _, -, k₂, k₃, k₄, k₆, hu, hb⟩ := key s
    rw [← e, index_split hπ k₃ k₄ k₆ hu hb (by linear_combination k₂ - hs)]
  all_goals
    obtain ⟨V', m, u, rfl, e, _, k₁, k₂, k₃, k₄, k₆, hu, hb⟩ := key 0
    have : Finite (ResidueField R) := hk.resolve_right fun _ =>
      h ((splits_iff hπ).1 (IsAlgClosed.splits _))
    rw [← e, index_nonsplit hπ k₃ k₄ k₆ hu hb fun l hl =>
      h ⟨l, by simpa [k₁, k₂, dvd_iff_residue hπ, hr'] using hl⟩]
    simp [*]

end Map
