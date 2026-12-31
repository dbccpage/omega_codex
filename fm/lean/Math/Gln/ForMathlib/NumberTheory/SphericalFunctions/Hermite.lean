import Gln.ForMathlib.NumberTheory.SphericalFunctions.Iwasawa

open Finset Matrix IsLocalRing

noncomputable section

namespace Science.SphericalFunctions

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ} {ϖ : Kˣ}

private abbrev Free (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  {p | p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S}

private abbrev ind (S : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ S then 1 else 0

private def lift (S : Finset (Fin n)) (c : Free S → ResidueField R) : Matrix (Fin n) (Fin n) R :=
  of fun i j => if h : (i, j) ∈ Free S then (residue_surjective (c ⟨_, h⟩)).choose else 0

private theorem residue_lift (S : Finset (Fin n)) (c : Free S → ResidueField R) (i j : Fin n) :
    residue R (lift S c i j) = if h : (i, j) ∈ Free S then c ⟨_, h⟩ else 0 := by
  rw [lift, of_apply]
  split_ifs with h
  exacts [(residue_surjective (c ⟨_, h⟩)).choose_spec, map_zero _]

private theorem lift_eq_zero {S : Finset (Fin n)} (c : Free S → ResidueField R) {i j : Fin n}
    (h : ¬(i < j ∧ i ∈ S ∧ j ∉ S)) : lift S c i j = 0 := by
  rw [lift, of_apply, dif_neg (by simpa only [mem_filter, mem_univ, true_and] using h)]

private theorem lift_mul_lift {S : Finset (Fin n)} (c c' : Free S → ResidueField R) :
    lift S c * lift S c' = 0 := by
  ext i j
  rw [mul_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases h : l ∈ S
  · rw [lift_eq_zero c (by tauto), zero_mul]
  · rw [lift_eq_zero c' (by tauto), mul_zero]

omit [IsFractionRing R K] in
private theorem map_lift_mul {S : Finset (Fin n)} (c c' : Free S → ResidueField R) :
    (lift S c).map (algebraMap R K) * (lift S c').map (algebraMap R K) = 0 := by
  rw [← Matrix.map_mul, lift_mul_lift, Matrix.map_zero _ (map_zero _)]

variable (K) in
private def herm (S : Finset (Fin n)) (c : Free S → ResidueField R) : GL (Fin n) K :=
  SquareZeroUnits.oneAdd ((lift S c).map (algebraMap R K)) (map_lift_mul c c)

omit [IsFractionRing R K] in
private theorem herm_mem_upper (S : Finset (Fin n)) (c : Free S → ResidueField R) :
    herm K S c ∈ upperUnipotent K n := by
  refine ⟨fun i j (h : j < i) => ?_, fun i => ?_⟩
  · change (1 : Matrix _ _ K) i j + algebraMap R K (lift S c i j) = 0
    rw [one_apply_ne (ne_of_gt h), lift_eq_zero c fun h' => h'.1.not_gt h, map_zero, add_zero]
  · change (1 : Matrix _ _ K) i i + algebraMap R K (lift S c i i) = 1
    rw [one_apply_eq, lift_eq_zero c (by simp), map_zero, add_zero]

private theorem herm_mem (S : Finset (Fin n)) (c : Free S → ResidueField R) :
    herm K S c ∈ maximalCompact R K n :=
  oneAdd_mem _ fun _ _ => ⟨_, rfl⟩

private theorem inv_mul_mem_iff (hϖ : IsUniformizer R ϖ) (a : R) :
    (ϖ : K) ^ (-1 : ℤ) * algebraMap R K a ∈ (algebraMap R K).range ↔ residue R a = 0 := by
  obtain ⟨π, hπ, h⟩ := hϖ
  rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton', _root_.zpow_neg_one]
  refine exists_congr fun b => ?_
  rw [eq_inv_mul_iff_mul_eq₀ ϖ.ne_zero, ← h, ← map_mul, mul_comm,
    (IsFractionRing.injective R K).eq_iff]

private theorem herm_injective (hϖ : IsUniformizer R ϖ) {S S' : Finset (Fin n)}
    {c : Free S → ResidueField R} {c' : Free S' → ResidueField R}
    (h : ((herm K S c * torus ϖ (ind S) : GL (Fin n) K) : _ ⧸ maximalCompact R K n) =
      (herm K S' c' * torus ϖ (ind S') : GL (Fin n) K)) :
    (⟨S, c⟩ : Σ S, Free S → ResidueField R) = ⟨S', c'⟩ := by
  rw [QuotientGroup.eq] at h
  obtain rfl : S = S' := by
    have h₁ := iwasawaExponent_eq hϖ (herm_mem_upper (K := K) S c) h (ind S)
    rw [mul_inv_cancel_left, ← mul_one (_ * _),
      iwasawaExponent_eq hϖ (herm_mem_upper S' c') (one_mem _)] at h₁
    ext i
    have := congrFun h₁ i
    by_cases h : i ∈ S <;> by_cases h' : i ∈ S' <;> simp_all [ind]
  congr 1
  funext ⟨⟨i, j⟩, hp⟩
  obtain ⟨hij, hi, hj⟩ := (mem_filter.1 hp).2
  have h₁ := ((mem_maximalCompact_iff _).1 h).1 i j
  have h₂ : ((herm K S c)⁻¹ * herm K S c').1 i j = algebraMap R K (lift S c' i j - lift S c i j) := by
    change ((1 - (lift S c).map (algebraMap R K)) * (1 + (lift S c').map (algebraMap R K))) i j = _
    rw [sub_mul, mul_add, mul_add, map_lift_mul]
    simp [one_apply_ne (ne_of_lt hij)]
  rw [_root_.mul_inv_rev, ← torus_neg, mul_assoc, ← mul_assoc _⁻¹, torus_mul_apply, mul_torus_apply,
    h₂] at h₁
  simp only [ind, Pi.neg_apply, if_pos hi, if_neg hj, zpow_zero, mul_one] at h₁
  rw [inv_mul_mem_iff hϖ, map_sub, residue_lift, residue_lift, dif_pos hp, dif_pos hp] at h₁
  exact (sub_eq_zero.1 h₁).symm

private theorem exists_row {k : Type*} [CommRing k] {S : Finset (Fin n)}
    {b c : Matrix (Fin n) (Fin n) k} (h : ∀ i ∈ S, ∀ j, b i j = ∑ l ∈ Ioi i, c i l * b l j)
    (i : Fin n) : ∃ x : Fin n → k, (∀ l, l < i ∨ l ∈ S → x l = 0) ∧ ∀ j, b i j = ∑ l, x l * b l j := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    by_cases hi : i ∈ S
    · choose! x hx hx' using ih
      refine ⟨fun l => ∑ a ∈ Ioi i, c i a * x a l, fun l hl => sum_eq_zero fun a ha => ?_,
        fun j => ?_⟩
      · rw [mem_Ioi] at ha
        rw [hx a ha l (hl.imp_left fun h => h.trans ha), mul_zero]
      · simp only [sum_mul]
        rw [h i hi, sum_comm]
        refine sum_congr rfl fun a ha => ?_
        rw [hx' a (mem_Ioi.1 ha), mul_sum]
        simp only [mul_assoc]
    · refine ⟨Pi.single i 1, fun l hl => Pi.single_eq_of_ne ?_ _, fun j => by
        simp [Pi.single_apply]⟩
      rintro rfl
      simp [hi] at hl

private theorem exists_herm (hϖ : IsUniformizer R ϖ) {S : Finset (Fin n)} {u : GL (Fin n) K}
    (hu : u ∈ upperUnipotent K n)
    (hb : ∀ i j, (u * torus ϖ (ind S)).1 i j ∈ (algebraMap R K).range)
    (hc : ∀ i j, ϖ * (u * torus ϖ (ind S))⁻¹.1 i j ∈ (algebraMap R K).range) :
    ∃ c : Free S → ResidueField R,
      ((herm K S c * torus ϖ (ind S) : GL (Fin n) K) : _ ⧸ maximalCompact R K n) =
        (u * torus ϖ (ind S) : GL (Fin n) K) := by
  choose b hb using hb
  choose c hc using hc
  have hrow : ∀ i ∈ S, ∀ j, (of b).map (residue R) i j =
      ∑ l ∈ Ioi i, (-of c).map (residue R) i l * (of b).map (residue R) l j := by
    intro i hi j
    have hc' (l) : algebraMap R K (c i l) = (u⁻¹).1 i l := by
      rw [hc, _root_.mul_inv_rev, ← torus_neg, torus_mul_apply]
      simp [ind, hi]
    have h₁ : ∑ l, algebraMap R K (c i l) * algebraMap R K (b l j) = ϖ * (1 : Matrix _ _ K) i j := by
      rw [← (u * torus ϖ (ind S)).inv_mul, mul_apply, mul_sum]
      simp only [hb, hc, mul_assoc]
    have h₂ : residue R (∑ l, c i l * b l j) = 0 := by
      rw [← inv_mul_mem_iff hϖ, map_sum]
      simp only [map_mul]
      rw [h₁, _root_.zpow_neg_one, inv_mul_cancel_left₀ ϖ.ne_zero, one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    have h₃ : ∑ l, c i l * b l j = b i j + ∑ l ∈ Ioi i, c i l * b l j := by
      have hi := IsFractionRing.injective R K
      rw [← sum_subset (subset_univ (Ici i)) fun l _ hl => ?_, ← Ioi_insert,
        sum_insert (by simp), hi (a₁ := c i i) (a₂ := 1) (by rw [hc', (inv_mem hu).2, map_one]), one_mul]
      rw [hi (a₁ := c i l) (a₂ := 0) (by rw [hc', (inv_mem hu).1 (by simpa using hl), map_zero]), zero_mul]
    rw [h₃, map_add, map_sum, add_eq_zero_iff_eq_neg, ← sum_neg_distrib] at h₂
    simpa using h₂
  choose x hx hx' using exists_row hrow
  refine ⟨fun p => x p.1.1 p.1.2, QuotientGroup.eq.2 ?_⟩
  set c₀ : Free S → ResidueField R := fun p => x p.1.1 p.1.2
  have he : (herm K S c₀ * torus ϖ (ind S))⁻¹ * (u * torus ϖ (ind S)) =
      torus ϖ (-ind S) * ((herm K S c₀)⁻¹ * u) * (torus ϖ (-ind S))⁻¹ := by
    rw [torus_neg]
    group
  refine (mem_maximalCompact_iff_of_mem_upperUnipotent
    (he ▸ torus_conj_mem _ (mul_mem (inv_mem (herm_mem_upper S c₀)) hu))).2 fun i j => ?_
  have h₁ : ((herm K S c₀)⁻¹ * (u * torus ϖ (ind S))).1 i j =
      algebraMap R K (b i j - ∑ l, lift S c₀ i l * b l j) := by
    change ((1 - (lift S c₀).map (algebraMap R K)) * (u * torus ϖ (ind S)).1) i j = _
    rw [sub_mul, one_mul, Matrix.sub_apply, mul_apply, map_sub, map_sum]
    simp only [map_mul, hb, map_apply]
  rw [_root_.mul_inv_rev, ← torus_neg, mul_assoc, torus_mul_apply, h₁]
  by_cases hi : i ∈ S
  · simp only [ind, Pi.neg_apply, if_pos hi]
    rw [inv_mul_mem_iff hϖ, map_sub, map_sum, sub_eq_zero]
    refine (hx' i j).trans (sum_congr rfl fun l _ => ?_)
    rw [map_mul, residue_lift]
    congr 1
    split_ifs with h
    · rfl
    · refine hx i l ?_
      simp only [mem_filter, mem_univ, true_and, hi, not_and, not_not] at h
      rcases lt_trichotomy l i with h' | rfl | h'
      exacts [.inl h', .inr hi, .inr (h h')]
  · simp only [ind, Pi.neg_apply, if_neg hi, neg_zero, zpow_zero, one_mul]
    exact ⟨_, rfl⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem mul_mem_range {g h : Matrix (Fin n) (Fin n) K}
    (hg : ∀ i j, g i j ∈ (algebraMap R K).range) (hh : ∀ i j, h i j ∈ (algebraMap R K).range)
    (i j : Fin n) : (g * h) i j ∈ (algebraMap R K).range := by
  rw [mul_apply]
  exact sum_mem fun l _ => mul_mem (hg _ _) (hh _ _)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem det_mem_range {k : GL (Fin n) K} (hk : k ∈ maximalCompact R K n) :
    k.1.det ∈ (algebraMap R K).range := by
  obtain ⟨k, rfl⟩ := hk
  exact ⟨k.1.det, RingHom.map_det _ _⟩

private theorem det_torus (m : Fin n → ℤ) : (torus ϖ m).1.det = (ϖ : K) ^ ∑ i, m i := by
  rw [torus_val, det_diagonal]
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ ϖ.ne_zero]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem sum_eq_of_torus_eq (hϖ : IsUniformizer R ϖ) {l m : Fin n → ℤ} {u k k' : GL (Fin n) K}
    (hu : u ∈ upperUnipotent K n) (hk : k ∈ maximalCompact R K n) (hk' : k' ∈ maximalCompact R K n)
    (h : u * torus ϖ m = k * torus ϖ l * k') : ∑ i, m i = ∑ i, l i := by
  have hd : u.1.det = 1 := by
    rw [det_of_isUpperTriangular hu.1]
    exact prod_eq_one fun i _ => hu.2 i
  have h₁ := congrArg (fun g : GL (Fin n) K => g.1.det) h
  simp only [Units.val_mul, det_mul, hd, det_torus, one_mul] at h₁
  have h₂ : (k * k').1.det = (ϖ : K) ^ (∑ i, m i - ∑ i, l i) := by
    rw [zpow_sub₀ ϖ.ne_zero, h₁, Units.val_mul, det_mul]
    field_simp
  have h₃ := det_mem_range (mul_mem hk hk')
  have h₄ := det_mem_range (inv_mem (mul_mem hk hk'))
  rw [coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', h₂, ← _root_.zpow_neg,
    hϖ.zpow_mem_range_iff] at h₄
  rw [h₂, hϖ.zpow_mem_range_iff] at h₃
  omega

private theorem orbit_eq (hϖ : IsUniformizer R ϖ) {r : ℕ} (hr : r ≤ n) :
    MulAction.orbit (maximalCompact R K n)
      ((torus ϖ fun i : Fin n => if (i : ℕ) < r then 1 else 0 :) : _ ⧸ maximalCompact R K n) =
    (fun p : Σ S, Free S → ResidueField R =>
      ((herm K p.1 p.2 * torus ϖ (ind p.1) : GL (Fin n) K) : _ ⧸ maximalCompact R K n)) ''
        {p | #p.1 = r} := by
  set f : Fin n → ℤ := fun i => if (i : ℕ) < r then 1 else 0 with hf
  have hcard : #{i : Fin n | i.val < r} = r := by rw [Fin.card_filter_val_lt, min_eq_right hr]
  have hf0 (i) : 0 ≤ f i ∧ f i ≤ 1 := by simp only [hf]; split_ifs <;> simp
  ext y
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨u, hu, k', hk', h⟩ := iwasawaExponent_spec hϖ (k * torus ϖ f)
    generalize iwasawaExponent R ϖ (k * torus ϖ f) = m at h
    have h' : u * torus ϖ m = k * torus ϖ f * k'⁻¹ := by rw [h, mul_inv_cancel_right]
    have hd (a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i) (i j) :
        (torus ϖ a).1 i j ∈ (algebraMap R K).range := by
      rw [torus_val, diagonal_apply]
      split_ifs
      exacts [(hϖ.zpow_mem_range_iff _).2 (ha i), zero_mem _]
    rw [mem_maximalCompact_iff] at hk hk'
    have hb (i j) : (u * torus ϖ m).1 i j ∈ (algebraMap R K).range :=
      h' ▸ mul_mem_range (mul_mem_range hk.1 (hd f fun i => (hf0 i).1)) hk'.2 i j
    have hc (i j) : ϖ * (u * torus ϖ m)⁻¹.1 i j ∈ (algebraMap R K).range := by
      have := mul_mem_range (mul_mem_range hk'.1
        (hd (1 - f) fun i => sub_nonneg.2 (hf0 i).2)) hk.2 i j
      convert this using 1
      have h₁ : (torus ϖ (1 - f)).1 = (ϖ : K) • (torus ϖ (-f)).1 := by
        rw [torus_val, torus_val, ← diagonal_smul]
        congr 1
        funext a
        simp [sub_eq_add_neg, zpow_add₀]
      rw [h', h₁, torus_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc k']
      rfl
    rw [← mem_maximalCompact_iff] at hk hk'
    obtain ⟨S, rfl⟩ : ∃ S, m = ind S := by
      refine ⟨univ.filter fun i => m i = 1, funext fun i => ?_⟩
      have h₁ := hb i i
      have h₂ := hc i i
      rw [mul_torus_apply, hu.2, one_mul, hϖ.zpow_mem_range_iff] at h₁
      rw [_root_.mul_inv_rev, ← torus_neg, torus_mul_apply, (inv_mem hu).2, mul_one,
        ← zpow_one_add₀ ϖ.ne_zero, hϖ.zpow_mem_range_iff, Pi.neg_apply] at h₂
      simp only [ind, mem_filter, mem_univ, true_and]
      split_ifs <;> omega
    obtain ⟨c, hc⟩ := exists_herm hϖ hu hb hc
    refine ⟨⟨S, c⟩, ?_, hc.trans ?_⟩
    · have := sum_eq_of_torus_eq hϖ hu hk (inv_mem hk') h'
      simpa [ind, hf, hcard] using this
    · rw [h', QuotientGroup.mk_mul_of_mem _ (inv_mem hk')]
      rfl
  · rintro ⟨⟨S, c⟩, hS, rfl⟩
    obtain ⟨w, hw⟩ := Equiv.Perm.exists_map_finset_eq S _ (hS.trans hcard.symm)
    obtain ⟨k, hk, h⟩ := exists_torus_comp_perm (R := R) (ϖ := ϖ) f w
    have : ind S = f ∘ w := by
      funext i
      have : i ∈ S ↔ (w i).val < r := by
        rw [← mem_map' w.toEmbedding, hw]
        simp
      simp only [ind, hf, Function.comp_apply, this]
    refine ⟨⟨herm K S c * k, mul_mem (herm_mem S c) hk⟩, ?_⟩
    beta_reduce
    rw [this, h, ← mul_assoc, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ (inv_mem hk)]
    rfl

variable [Finite (IsLocalRing.ResidueField R)]

theorem heckeOperator_fundamental (hϖ : IsUniformizer R ϖ) {M : Type*} [AddCommMonoid M]
    {W : GL (Fin n) K → M} (hK : ∀ k ∈ maximalCompact R K n, ∀ g, W (g * k) = W g)
    {x : GL (Fin n) K}
    (hN : ∀ u ∈ upperUnipotent K n, u ∈ maximalCompact R K n → ∀ g, W (x * u * g) = W (x * g))
    {r : ℕ} (hr : r ≤ n) :
    heckeOperator (maximalCompact R K n) (torus ϖ fun i => if (i : ℕ) < r then 1 else 0) W x =
      ∑ S ∈ powersetCard r univ, Nat.card (IsLocalRing.ResidueField R) ^
        #{p : Fin n × Fin n | p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S} •
          W (x * torus ϖ fun i => if i ∈ S then 1 else 0) := by
  classical
  have := Fintype.ofFinite (ResidueField R)
  have hs : {p : Σ S : Finset (Fin n), Free S → ResidueField R | #p.1 = r} =
      SetLike.coe ((powersetCard r univ).sigma fun S => univ (α := Free S → ResidueField R)) := by
    ext p
    simp
  rw [heckeOperator, orbit_eq hϖ hr, finsum_mem_image fun p _ p' _ h => herm_injective hϖ h, hs,
    finsum_mem_coe_finset, sum_sigma]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_congr rfl (g := fun _ => W (x * torus ϖ (ind S))) fun c _ => ?_, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_coe, Nat.card_eq_fintype_card]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (maximalCompact R K n)
    (herm K S c * torus ϖ (ind S))
  rw [hk, ← mul_assoc, hK _ k.2, ← mul_assoc, hN _ (herm_mem_upper S c) (herm_mem S c)]

end Science.SphericalFunctions
