import Gln.ForMathlib.NumberTheory.SphericalFunctions.Proof.Defs

open Finset Matrix

noncomputable section

namespace Science.SphericalFunctions

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ} {ϖ : Kˣ}

theorem torus_val (l : Fin n → ℤ) : (torus ϖ l).1 = diagonal fun i => (ϖ : K) ^ l i := by
  simp [torus]

theorem torus_add (l m : Fin n → ℤ) : torus ϖ (l + m) = torus ϖ l * torus ϖ m := by
  ext1
  simp [torus_val, diagonal_mul_diagonal, zpow_add₀]

theorem torus_zero : torus ϖ (0 : Fin n → ℤ) = 1 := by
  ext1
  simp [torus_val]

theorem torus_neg (l : Fin n → ℤ) : torus ϖ (-l) = (torus ϖ l)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← torus_add, neg_add_cancel, torus_zero]

theorem torus_mul_apply (m : Fin n → ℤ) (g : GL (Fin n) K) (i j : Fin n) :
    (torus ϖ m * g).1 i j = (ϖ : K) ^ m i * g.1 i j := by
  rw [Units.val_mul, torus_val, diagonal_mul]

theorem mul_torus_apply (m : Fin n → ℤ) (g : GL (Fin n) K) (i j : Fin n) :
    (g * torus ϖ m).1 i j = g.1 i j * (ϖ : K) ^ m j := by
  rw [Units.val_mul, torus_val, mul_diagonal]

theorem torus_conj_apply (m : Fin n → ℤ) (g : GL (Fin n) K) (i j : Fin n) :
    (torus ϖ m * g * (torus ϖ m)⁻¹).1 i j = (ϖ : K) ^ (m i - m j) * g.1 i j := by
  rw [← torus_neg, mul_torus_apply, torus_mul_apply, sub_eq_add_neg, zpow_add₀ ϖ.ne_zero,
    Pi.neg_apply]
  ring

theorem torus_conj_mem (m : Fin n → ℤ) {u : GL (Fin n) K} (hu : u ∈ upperUnipotent K n) :
    torus ϖ m * u * (torus ϖ m)⁻¹ ∈ upperUnipotent K n :=
  ⟨fun i j h => by rw [torus_conj_apply, hu.1 h, mul_zero], fun i => by
    rw [torus_conj_apply, hu.2, sub_self, zpow_zero, mul_one]⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem mem_maximalCompact_iff (g : GL (Fin n) K) :
    g ∈ maximalCompact R K n ↔ (∀ i j, g.1 i j ∈ (algebraMap R K).range) ∧
      ∀ i j, (g⁻¹).1 i j ∈ (algebraMap R K).range := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨fun i j => ⟨k.1 i j, rfl⟩, fun i j => ⟨(k⁻¹).1 i j, ?_⟩⟩
    rw [← map_inv]
    rfl
  · rintro ⟨h, h'⟩
    choose a ha using h
    choose b hb using h'
    have hi : Function.Injective ((algebraMap R K).mapMatrix (m := Fin n)) :=
      Matrix.map_injective (IsFractionRing.injective R K)
    have ha' : (algebraMap R K).mapMatrix (of a) = g.1 := by ext i j; exact ha i j
    have hb' : (algebraMap R K).mapMatrix (of b) = (g⁻¹).1 := by ext i j; exact hb i j
    refine ⟨⟨of a, of b, hi ?_, hi ?_⟩, Units.ext ha'⟩
    · rw [map_mul, ha', hb', map_one, Units.mul_inv]
    · rw [map_mul, ha', hb', map_one, Units.inv_mul]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem mem_maximalCompact_of_det {g : GL (Fin n) K} (h : ∀ i j, g.1 i j ∈ (algebraMap R K).range)
    (hd : g.1.det = 1) : g ∈ maximalCompact R K n := by
  choose a ha using h
  have ha' : (algebraMap R K).mapMatrix (of a) = g.1 := by ext i j; exact ha i j
  have : (of a).det = 1 := IsFractionRing.injective R K (by rw [RingHom.map_det, ha', hd, map_one])
  exact ⟨GeneralLinearGroup.mk'' (of a) (this ▸ isUnit_one), Units.ext ha'⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem mem_maximalCompact_iff_of_mem_upperUnipotent {u : GL (Fin n) K}
    (hu : u ∈ upperUnipotent K n) :
    u ∈ maximalCompact R K n ↔ ∀ i j, u.1 i j ∈ (algebraMap R K).range :=
  ⟨fun h => ((mem_maximalCompact_iff u).1 h).1, fun h => mem_maximalCompact_of_det h (by
    rw [det_of_isUpperTriangular hu.1]
    exact prod_eq_one fun i _ => hu.2 i)⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem exists_perm (w : Equiv.Perm (Fin n)) : ∃ k ∈ maximalCompact R K n,
    (∀ (g : GL (Fin n) K) i j, (k * g).1 i j = g.1 (w i) j) ∧
      ∀ (g : GL (Fin n) K) i j, (g * k).1 i j = g.1 i (w.symm j) := by
  have (v : Equiv.Perm (Fin n)) (i j : Fin n) : v.permMatrix K i j ∈ (algebraMap R K).range := by
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  exact ⟨⟨w.permMatrix K, w⁻¹.permMatrix K, by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one],
      by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]⟩,
    (mem_maximalCompact_iff _).2 ⟨this w, this w⁻¹⟩,
    fun g => congrFun₂ (PEquiv.toMatrix_toPEquiv_mul w g.1),
    fun g => congrFun₂ (PEquiv.mul_toMatrix_toPEquiv g.1 w)⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem exists_torus_comp_perm (m : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    ∃ k ∈ maximalCompact R K n, torus ϖ (m ∘ w) = k * torus ϖ m * k⁻¹ := by
  obtain ⟨k, hk, h, h'⟩ := exists_perm (R := R) (K := K) w
  refine ⟨k, hk, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext i j
  rw [h', h, torus_val, torus_val, diagonal_apply, diagonal_apply]
  simp only [Equiv.eq_symm_apply, Function.comp_apply]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem IsUniformizer.zpow_mem_range_iff (hϖ : IsUniformizer R ϖ) (a : ℤ) :
    (ϖ : K) ^ a ∈ (algebraMap R K).range ↔ 0 ≤ a := by
  obtain ⟨π, hπ, h⟩ := hϖ
  constructor
  · rintro ⟨b, hb⟩
    by_contra ha
    obtain ⟨c, hc⟩ : ∃ c : ℕ, -a = c + 1 := ⟨(-a - 1).toNat, by omega⟩
    refine hπ.not_isUnit (IsUnit.of_mul_eq_one (π ^ c * b) (IsFractionRing.injective R K ?_))
    rw [← mul_assoc, ← pow_succ', map_mul, map_pow, h, hb, map_one, ← zpow_natCast,
      ← zpow_add₀ ϖ.ne_zero, show ((c + 1 : ℕ) : ℤ) + a = 0 by omega, zpow_zero]
  · intro ha
    lift a to ℕ using ha
    exact ⟨π ^ a, by rw [map_pow, h, zpow_natCast]⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem oneAdd_mem {X : Matrix (Fin n) (Fin n) K} (h : X * X = 0)
    (hX : ∀ i j, X i j ∈ (algebraMap R K).range) :
    SquareZeroUnits.oneAdd X h ∈ maximalCompact R K n := by
  have (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) K) i j ∈ (algebraMap R K).range := by
    rw [one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  exact (mem_maximalCompact_iff _).2
    ⟨fun i j => add_mem (this i j) (hX i j), fun i j => sub_mem (this i j) (hX i j)⟩

variable (R) in
private theorem exists_clear (g : GL (Fin n) K) (m : ℕ) :
    ∃ k ∈ maximalCompact R K n, ∀ i j : Fin n, j < i → n ≤ i + m → (g * k).1 i j = 0 := by
  induction m with
  | zero => exact ⟨1, one_mem _, fun i _ _ h => absurd i.2 (by omega)⟩
  | succ m ih =>
    obtain ⟨k, hk, h⟩ := ih
    by_cases hm : n ≤ m
    · exact ⟨k, hk, fun i j hij _ => h i j hij (by omega)⟩
    set a : Fin n := ⟨n - m - 1, by omega⟩ with ha
    obtain ⟨b, hb, hd⟩ := (Iic a).exists_max_image
      (fun j => ValuationRing.valuation R K ((g * k).1 a j)) ⟨a, by simp⟩
    replace hd (j) (hj : j ∈ Iic a) :
        ∃ c ∈ (algebraMap R K).range, (g * k).1 a j = c * (g * k).1 a b :=
      have ⟨c, hc⟩ : ∃ c : R, c • (g * k).1 a b = (g * k).1 a j := hd j hj
      ⟨_, ⟨c, rfl⟩, hc.symm.trans (Algebra.smul_def ..)⟩
    rw [mem_Iic] at hb
    choose! c hc hc' using hd
    set s := Equiv.swap a b
    obtain ⟨p, hp, -, hp'⟩ := exists_perm (R := R) (K := K) s
    have hs (j : Fin n) (hj : j ≤ a) : s j ≤ a := by
      simp only [s, Equiv.swap_apply_def]
      split_ifs <;> order
    set X : Matrix (Fin n) (Fin n) K := of fun i j => if i = a ∧ j < a then -c (s j) else 0
    have hX : X * X = 0 := by
      ext i j
      rw [mul_apply]
      refine sum_eq_zero fun l _ => ?_
      simp only [X, of_apply]
      split_ifs with h₁ h₂
      · exact absurd h₂.1 h₁.2.ne
      all_goals simp
    refine ⟨k * p * SquareZeroUnits.oneAdd X hX, mul_mem (mul_mem hk hp)
      (oneAdd_mem hX fun i j => ?_), fun i j hij hi => ?_⟩
    · simp only [X, of_apply]
      split_ifs with h₁
      exacts [neg_mem (hc _ (mem_Iic.2 (hs j h₁.2.le))), zero_mem _]
    have : (g * (k * p * SquareZeroUnits.oneAdd X hX)).1 i j =
        (g * k).1 i (s j) + (g * k).1 i b * if j < a then -c (s j) else 0 := by
      rw [← mul_assoc, ← mul_assoc, Units.val_mul (g * k * _)]
      change ((g * k * p).1 * (1 + X)) i j = _
      rw [mul_add, mul_one, Matrix.add_apply, mul_apply, sum_eq_single a (fun l _ hl => by simp [X, hl])
        (by simp), hp', hp']
      simp [X, s]
    rw [this]
    rcases eq_or_lt_of_le (show a ≤ i by rw [Fin.le_def]; simp only [ha]; omega) with rfl | hai
    · rw [if_pos hij, hc' _ (mem_Iic.2 (hs j hij.le))]
      ring
    · have hi' : n ≤ i + m := by rw [Fin.lt_def] at hai; simp only [ha] at hai; omega
      rw [h i b (hb.trans_lt hai) hi', zero_mul, add_zero]
      refine h i _ ?_ hi'
      simp only [s, Equiv.swap_apply_def]
      split_ifs <;> order

omit [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [CommRing R] in
theorem isUniformizer_iff_valuation {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsRankOneDiscrete] :
    IsUniformizer v.valuationSubring ϖ ↔ v.IsUniformizer ϖ :=
  ⟨fun ⟨_, hπ, e⟩ => e ▸ v.isUniformizer_of_maximalIdeal_eq_span hπ.maximalIdeal_eq, fun h =>
    ⟨⟨ϖ, h.val_lt_one.le⟩, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2
      (Valuation.IsUniformizer.is_generator h), rfl⟩⟩

theorem IsUniformizer.exists_eq_mul_zpow (hϖ : IsUniformizer R ϖ) {x : K} (hx : x ≠ 0) :
    ∃ (m : ℤ) (u : Rˣ), x = algebraMap R K u * (ϖ : K) ^ m := by
  obtain ⟨π, hπ, h⟩ := hϖ
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  exact ⟨m, u, by rw [hu, h, Units.smul_def, Algebra.smul_def]⟩

private theorem iwasawa_exists (hϖ : IsUniformizer R ϖ) (g : GL (Fin n) K) :
    ∃ m : Fin n → ℤ,
      ∃ u ∈ upperUnipotent K n, ∃ k ∈ maximalCompact R K n, g = u * torus ϖ m * k := by
  obtain ⟨k, hk, h⟩ := exists_clear R g n
  have ht : (g * k).1.BlockTriangular id := fun i j hij => h i j hij (by omega)
  have hd := (g * k).det_ne_zero
  rw [det_of_isUpperTriangular ht, prod_ne_zero_iff] at hd
  choose m v hv using fun i => hϖ.exists_eq_mul_zpow (hd i (mem_univ i))
  let d : GL (Fin n) R := ⟨diagonal fun i => v i, diagonal fun i => ((v i)⁻¹ : Rˣ),
    by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩
  set e := GeneralLinearGroup.map (algebraMap R K) d⁻¹
  have he : e.1 = diagonal fun i => algebraMap R K ((v i)⁻¹ : Rˣ) := by
    change (diagonal fun i => (((v i)⁻¹ : Rˣ) : R)).map _ = _
    rw [diagonal_map (map_zero _)]
  have hu (i j) : (g * k * e * torus ϖ (-m)).1 i j =
      (g * k).1 i j * algebraMap R K ((v j)⁻¹ : Rˣ) * (ϖ : K) ^ (-m j) := by
    rw [mul_torus_apply, Units.val_mul, he, mul_diagonal, Pi.neg_apply]
  refine ⟨m, g * k * e * torus ϖ (-m), ⟨fun i j hij => ?_, fun i => ?_⟩, (k * e)⁻¹,
    inv_mem (mul_mem hk ⟨_, rfl⟩), ?_⟩
  · rw [hu, ht hij, zero_mul, zero_mul]
  · rw [hu, hv, mul_right_comm (algebraMap R K _), ← map_mul, Units.mul_inv, map_one, one_mul,
      ← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero]
  · rw [torus_neg]
    group

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem le_of_eq (hϖ : IsUniformizer R ϖ) {m m' : Fin n → ℤ} {u u' k k' : GL (Fin n) K}
    (hu : u ∈ upperUnipotent K n) (hu' : u' ∈ upperUnipotent K n) (hk : k ∈ maximalCompact R K n)
    (hk' : k' ∈ maximalCompact R K n) (h : u * torus ϖ m * k = u' * torus ϖ m' * k') : m' ≤ m := by
  intro i
  have h₁ : torus ϖ (-m') * (u'⁻¹ * u) * torus ϖ m = k' * k⁻¹ := by
    rw [torus_neg, eq_mul_inv_iff_mul_eq]
    calc _ = (torus ϖ m')⁻¹ * u'⁻¹ * (u * torus ϖ m * k) := by group
      _ = k' := by rw [h]; group
  have h₂ := ((mem_maximalCompact_iff _).1 (h₁ ▸ mul_mem hk' (inv_mem hk))).1 i i
  rw [mul_torus_apply, torus_mul_apply, (mul_mem (inv_mem hu') hu).2, mul_one,
    ← zpow_add₀ ϖ.ne_zero, hϖ.zpow_mem_range_iff, Pi.neg_apply] at h₂
  exact sub_nonneg.1 (by rwa [sub_eq_neg_add])

theorem iwasawa_decomposition (hϖ : IsUniformizer R ϖ) (g : GL (Fin n) K) :
    ∃! m : Fin n → ℤ,
      ∃ u ∈ upperUnipotent K n, ∃ k ∈ maximalCompact R K n, g = u * torus ϖ m * k := by
  refine existsUnique_of_exists_of_unique (iwasawa_exists hϖ g) ?_
  rintro m m' ⟨u, hu, k, hk, h⟩ ⟨u', hu', k', hk', h'⟩
  exact le_antisymm (le_of_eq hϖ hu' hu hk' hk (h'.symm.trans h))
    (le_of_eq hϖ hu hu' hk hk' (h.symm.trans h'))

theorem iwasawaExponent_spec (hϖ : IsUniformizer R ϖ) (g : GL (Fin n) K) :
    ∃ u ∈ upperUnipotent K n, ∃ k ∈ maximalCompact R K n,
      g = u * torus ϖ (iwasawaExponent R ϖ g) * k :=
  Classical.epsilon_spec (iwasawa_exists hϖ g)

theorem iwasawaExponent_eq (hϖ : IsUniformizer R ϖ) {u k : GL (Fin n) K}
    (hu : u ∈ upperUnipotent K n) (hk : k ∈ maximalCompact R K n) (m : Fin n → ℤ) :
    iwasawaExponent R ϖ (u * torus ϖ m * k) = m :=
  (iwasawa_decomposition hϖ _).unique (iwasawaExponent_spec hϖ _) ⟨u, hu, k, hk, rfl⟩

end Science.SphericalFunctions
