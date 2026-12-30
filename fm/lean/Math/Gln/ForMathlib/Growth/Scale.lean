import Gln.ForMathlib.Compatibility02.Lemmas

theorem Nat.pow_le_two_pow_mul (x k : ℕ) : x ^ k ≤ 2 ^ (x * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem Nat.sq_le_two_pow_succ (n : ℕ) : n ^ 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : n < 2 ^ n := n.lt_two_pow_self
    grind

theorem Real.exp_natCast_le_two_pow (n : ℕ) : Real.exp n ≤ (2 ^ (2 * n) : ℕ) := by
  rw [← Real.exp_one_pow, pow_mul]
  push_cast
  gcongr
  linarith [Real.exp_one_lt_three]

theorem Nat.add_one_pow_le_pow_self_mul_two_pow (n k : ℕ) :
    (n + 1) ^ k ≤ k ^ k * 2 ^ n := by
  obtain rfl | pos := k.eq_zero_or_pos
  · simpa using Nat.one_le_two_pow
  calc (n + 1) ^ k ≤ (k * (n / k + 1)) ^ k := Nat.pow_le_pow_left (Nat.lt_mul_div_succ n pos) k
    _ ≤ (k * 2 ^ (n / k)) ^ k := by
      gcongr
      exact Nat.lt_two_pow_self
    _ = k ^ k * 2 ^ (n / k * k) := by ring
    _ ≤ k ^ k * 2 ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (n.div_mul_le_self k))

theorem Nat.le_of_le_mul_log_pow {M B d : ℕ} (le : M ≤ (B * (Nat.log 2 M + 1)) ^ d) :
    M ≤ (2 * d * B) ^ (2 * d) := by
  rcases M.eq_zero_or_pos with rfl | M_pos
  · exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_right ?_ M_pos
  calc M * M ≤ (B * (Nat.log 2 M + 1)) ^ d * (B * (Nat.log 2 M + 1)) ^ d := Nat.mul_le_mul le le
    _ = B ^ (2 * d) * (Nat.log 2 M + 1) ^ (2 * d) := by rw [← pow_add, ← two_mul, mul_pow]
    _ ≤ B ^ (2 * d) * ((2 * d) ^ (2 * d) * M) := by
      grw [Nat.add_one_pow_le_pow_self_mul_two_pow, Nat.pow_log_le_self 2 M_pos.ne']
    _ = (2 * d * B) ^ (2 * d) * M := by ring

structure GrowthScale where
  dim : ℕ → ℕ
  size : ℕ → ℕ
  two_le_dim (s : ℕ) : 2 ≤ dim s
  dim_le_size (s : ℕ) : dim s ≤ size s
  two_mul_dim_le (s : ℕ) : 2 * dim s ≤ dim (s + 1)
  size_pow_dim_le (s : ℕ) : size s ^ dim s ≤ size (s + 1)

namespace GrowthScale

instance : CoeFun GrowthScale fun _ => ℕ → ℕ := ⟨size⟩

def Absorbs (σ : GrowthScale) (f : ℕ → ℕ) : Prop := ∀ s x, x ≤ σ s → f x ≤ σ.dim (s + 1)

def DimAbsorbs (σ : GrowthScale) (f : ℕ → ℕ) : Prop := ∀ s x, x ≤ σ.dim s → f x ≤ σ.dim (s + 1)

variable {σ : GrowthScale} {s t a b : ℕ} {f g : ℕ → ℕ}

theorem dim_mono (σ : GrowthScale) : Monotone σ.dim :=
  monotone_nat_of_le_succ fun s => by linarith [σ.two_mul_dim_le s]

theorem two_le (σ : GrowthScale) (s : ℕ) : 2 ≤ σ s := (σ.two_le_dim s).trans (σ.dim_le_size s)

theorem one_le (σ : GrowthScale) (s : ℕ) : 1 ≤ σ s := one_le_two.trans (σ.two_le s)

theorem pow_le_size_succ_of_le_dim (ha : a ≤ σ s) (hb : b ≤ σ.dim s) : a ^ b ≤ σ (s + 1) :=
  (pow_le_pow ha (σ.one_le s) hb).trans (σ.size_pow_dim_le s)

theorem mul_self_le (σ : GrowthScale) (s : ℕ) : σ s * σ s ≤ σ (s + 1) :=
  sq (σ s) ▸ pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s)

theorem strictMono (σ : GrowthScale) : StrictMono σ :=
  strictMono_nat_of_lt_succ fun s => (Nat.lt_mul_self_iff.2 (σ.two_le s)).trans_le (σ.mul_self_le s)

theorem mono (σ : GrowthScale) : Monotone σ := σ.strictMono.monotone

theorem two_pow_mul_le_dim (ha : a ≤ σ.dim s) (k : ℕ) : 2 ^ k * a ≤ σ.dim (s + k) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (σ.two_mul_dim_le (s + k))

theorem two_pow_le_dim (σ : GrowthScale) (s : ℕ) : 2 ^ (s + 1) ≤ σ.dim s := by
  simpa [pow_succ] using two_pow_mul_le_dim (σ.two_le_dim 0) s

theorem le_dim_of_le_add_two (ha : a ≤ s + 2) : a ≤ σ.dim s :=
  ha.trans (Nat.lt_two_pow_self.trans_le (σ.two_pow_le_dim s))

theorem le_dim_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) (hk : k ≤ s + 1) : a ≤ σ.dim s :=
  ha.trans ((Nat.pow_le_pow_right two_pos hk).trans (σ.two_pow_le_dim s))

theorem le_dim_add_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) : a ≤ σ.dim (s + k) :=
  le_dim_of_le_two_pow ha (by omega)

theorem le_two_pow_of_le (ha : a ≤ σ s) : a ≤ 2 ^ σ s := ha.trans Nat.lt_two_pow_self.le

theorem le_size_of_level_le (ha : a ≤ σ s) (hst : s ≤ t) : a ≤ σ t := ha.trans (σ.mono hst)

theorem le_dim_of_level_le (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ.dim t :=
  ha.trans (σ.dim_mono hst)

theorem le_size_of_le_dim (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ t :=
  le_size_of_level_le (ha.trans (σ.dim_le_size s)) hst

theorem add_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a + b ≤ σ (s + 1) := by
  nlinarith [σ.mul_self_le s, σ.two_le s]

theorem mul_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a * b ≤ σ (s + 1) :=
  (Nat.mul_le_mul ha hb).trans (σ.mul_self_le s)

theorem factorial_le (ha : a ≤ σ.dim s) : a.factorial ≤ σ (s + 1) :=
  a.factorial_le_pow.trans (pow_le_size_succ_of_le_dim (le_size_of_le_dim ha le_rfl) ha)

theorem sum_le {ι : Type*} {I : Finset ι} {u : ι → ℕ} (hI : I.card ≤ σ s)
    (hu : ∀ i ∈ I, u i ≤ σ s) : ∑ i ∈ I, u i ≤ σ (s + 1) :=
  (Finset.sum_le_card_nsmul I u _ hu).trans (mul_le hI le_rfl)

theorem prod_le {ι : Type*} {I : Finset ι} {u : ι → ℕ} (hI : I.card ≤ σ.dim s)
    (hu : ∀ i ∈ I, u i ≤ σ s) : ∏ i ∈ I, u i ≤ σ (s + 1) :=
  (Finset.prod_le_pow_card I u _ hu).trans (pow_le_size_succ_of_le_dim le_rfl hI)

theorem encard_biUnion_le {ι α : Type*} {I : Set ι} {A : ι → Set α} (hI : I.encard ≤ σ s)
    (hA : ∀ i ∈ I, (A i).encard ≤ σ t) (hst : s ≤ t) : (⋃ i ∈ I, A i).encard ≤ σ (t + 1) := by
  lift I to Finset ι using Set.finite_of_encard_le_coe hI
  have card_le : I.card ≤ σ t := le_size_of_level_le (by simpa using hI) hst
  calc (⋃ i ∈ I, A i).encard ≤ ∑ i ∈ I, (A i).encard := I.set_encard_biUnion_le A
    _ ≤ I.card * σ t := by simpa using Finset.sum_le_card_nsmul I _ _ hA
    _ ≤ σ (t + 1) := mod_cast mul_le card_le le_rfl

theorem add_le_dim (ha : a ≤ σ.dim s) (hb : b ≤ σ.dim s) : a + b ≤ σ.dim (s + 1) := by
  linarith [σ.two_mul_dim_le s]

theorem pow_pow_le (ha : a ≤ σ s) (hb : b ≤ σ.dim s) (k : ℕ) : a ^ b ^ k ≤ σ (s + k) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact pow_le_size_succ_of_le_dim ih (le_dim_of_level_le hb le_self_add)

theorem le_two_pow_of_le_two_pow (ha : a ≤ 2 ^ σ s) (hst : s ≤ t) : a ≤ 2 ^ σ t :=
  ha.trans (Nat.pow_le_pow_right two_pos (σ.mono hst))

theorem mul_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ 2 ^ σ s) : a * b ≤ 2 ^ σ (s + 1) :=
  calc a * b ≤ 2 ^ (σ s + σ s) := pow_add 2 _ _ ▸ Nat.mul_le_mul ha hb
    _ ≤ 2 ^ σ (s + 1) := Nat.pow_le_pow_right two_pos (add_le le_rfl le_rfl)

theorem add_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ 2 ^ σ s) : a + b ≤ 2 ^ σ (s + 1) :=
  calc a + b ≤ 2 * 2 ^ σ s := by omega
    _ ≤ 2 ^ σ (s + 1) := mul_le_two_pow (le_two_pow_of_le (σ.two_le s)) le_rfl

theorem pow_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ σ s) : a ^ b ≤ 2 ^ σ (s + 1) :=
  calc a ^ b ≤ 2 ^ (σ s * b) := pow_mul 2 _ _ ▸ Nat.pow_le_pow_left ha b
    _ ≤ 2 ^ σ (s + 1) := Nat.pow_le_pow_right two_pos (mul_le le_rfl hb)

theorem factorial_le_two_pow (ha : a ≤ σ s) : a.factorial ≤ 2 ^ σ (s + 1) :=
  a.factorial_le_pow.trans (pow_le_two_pow (le_two_pow_of_le ha) ha)

section Real

variable {x y : ℝ}

theorem cast_le (ha : a ≤ σ s) : (a : ℝ) ≤ σ s := Nat.cast_le.2 ha

theorem ofNat_le [a.AtLeastTwo] (ha : a ≤ σ s) : (ofNat(a) : ℝ) ≤ σ s := cast_le ha

theorem one_le_cast (σ : GrowthScale) (s : ℕ) : (1 : ℝ) ≤ σ s :=
  Nat.one_le_cast.2 (σ.one_le s)

theorem eventually_le (σ : GrowthScale) (x : ℝ) : ∀ᶠ s in Filter.atTop, x ≤ σ s :=
  (tendsto_natCast_atTop_atTop.comp σ.strictMono.tendsto_atTop).eventually_ge_atTop x

theorem le_cast_size_of_level_le (hx : x ≤ σ s) (hst : s ≤ t) : x ≤ σ t :=
  hx.trans (cast_le (σ.mono hst))

theorem add_le_cast (hx : x ≤ σ s) (hy : y ≤ σ s) : x + y ≤ σ (s + 1) :=
  (add_le_add hx hy).trans (mod_cast add_le le_rfl le_rfl)

theorem mul_le_cast (hx : x ≤ σ s) (hy : y ≤ σ s) (nonneg : 0 ≤ y) : x * y ≤ σ (s + 1) :=
  (mul_le_mul hx hy nonneg (Nat.cast_nonneg _)).trans (mod_cast σ.mul_self_le s)

theorem pow_le_cast (hx : x ≤ σ s) (hb : b ≤ σ.dim s) (nonneg : 0 ≤ x) : x ^ b ≤ σ (s + 1) :=
  (pow_le_pow_left₀ nonneg hx b).trans (mod_cast pow_le_size_succ_of_le_dim le_rfl hb)

theorem le_size_mul_of_level_le (hx : x ≤ σ s * y) (nonneg : 0 ≤ y) (hst : s ≤ t) : x ≤ σ t * y :=
  hx.trans (mul_le_mul_of_nonneg_right (cast_le (σ.mono hst)) nonneg)

theorem mul_mul_le (σ : GrowthScale) {r : ℕ} (nonneg : 0 ≤ y) (lt : max s t < r) :
    σ s * (σ t * y) ≤ σ r * y := by
  have level : σ s * σ t ≤ σ r :=
    le_size_of_level_le (mul_le (σ.mono (le_max_left s t)) (σ.mono (le_max_right s t))) lt
  rw [← mul_assoc]
  gcongr
  exact mod_cast level

theorem sum_le_size_mul_of_card_le {ι : Type*} [Fintype ι] {f : ι → ℝ} (card : Fintype.card ι ≤ σ s)
    (nonneg : 0 ≤ y) (hf : ∀ i, f i ≤ y) : ∑ i, f i ≤ σ s * y :=
  calc ∑ i, f i ≤ Fintype.card ι * y := by
        simpa using Finset.univ.sum_le_card_nsmul f y fun i _ => hf i
    _ ≤ σ s * y := by gcongr

theorem mul_inv_le_inv (le : x * σ s ≤ σ t) : x * (σ t : ℝ)⁻¹ ≤ (σ s : ℝ)⁻¹ := by
  have pos (r : ℕ) : (0 : ℝ) < σ r := one_pos.trans_le (σ.one_le_cast r)
  rwa [mul_inv_le_iff₀ (pos t), le_inv_mul_iff₀' (pos s)]

theorem inv_lt_inv (σ : GrowthScale) (hst : s < t) : (σ t : ℝ)⁻¹ < (σ s : ℝ)⁻¹ :=
  inv_strictAnti₀ (one_pos.trans_le (σ.one_le_cast s)) (mod_cast σ.strictMono hst)

theorem inv_le_one (σ : GrowthScale) (s : ℕ) : (σ s : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (σ.one_le_cast s)

theorem log_natCast_le (ha : a ≤ 2 ^ σ s) : Real.log a ≤ σ s := by
  rcases a.eq_zero_or_pos with rfl | pos
  · simp
  calc Real.log a ≤ Real.log (2 ^ σ s) := Real.log_le_log (mod_cast pos) (mod_cast ha)
    _ = σ s * Real.log 2 := Real.log_pow _ _
    _ ≤ σ s := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])

end Real

theorem Absorbs.mono (hσ : σ.Absorbs g) (hfg : f ≤ g) : σ.Absorbs f :=
  fun s x hx => (hfg x).trans (hσ s x hx)

theorem Absorbs.dimAbsorbs (hσ : σ.Absorbs f) : σ.DimAbsorbs f :=
  fun s x hx => hσ s x (hx.trans (σ.dim_le_size s))

theorem Absorbs.iterate_le (hσ : σ.Absorbs f) (ha : a ≤ σ s) (k : ℕ) : f^[k] a ≤ σ (s + k) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_size_of_le_dim (hσ _ _ ih) le_rfl

theorem Absorbs.le_dim_succ_of_le_size (hσ : σ.Absorbs id) (ha : a ≤ σ s) : a ≤ σ.dim (s + 1) :=
  hσ s a ha

theorem Absorbs.le_of_le_two_pow (hσ : σ.Absorbs id) (ha : a ≤ 2 ^ σ s) : a ≤ σ (s + 2) :=
  ha.trans (pow_le_size_succ_of_le_dim (σ.two_le _) (hσ.le_dim_succ_of_le_size le_rfl))

theorem Absorbs.pow_two_pow_sq_le (hσ : σ.Absorbs id) (ha : a ≤ σ s) (hb : b ≤ σ s) :
    a ^ 2 ^ b ^ 2 ≤ σ (s + 5) := by
  have square_le : b ^ 2 ≤ σ (s + 1) := pow_le_size_succ_of_le_dim hb (σ.two_le_dim s)
  have exponent_le : 2 ^ b ^ 2 ≤ σ.dim (s + 4) :=
    hσ.le_dim_succ_of_le_size (hσ.le_of_le_two_pow (Nat.pow_le_pow_right two_pos square_le))
  exact pow_le_size_succ_of_le_dim (le_size_of_level_le ha le_self_add) exponent_le

theorem DimAbsorbs.mul_le_dim_add_two (hσ : σ.DimAbsorbs (2 ^ ·)) (ha : a ≤ σ.dim s)
    (hb : b ≤ σ.dim s) : a * b ≤ σ.dim (s + 2) :=
  calc a * b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + b) := (pow_add 2 a b).symm
    _ ≤ σ.dim (s + 2) := hσ (s + 1) _ (add_le_dim ha hb)

theorem DimAbsorbs.pow_le_dim_add_three (hσ : σ.DimAbsorbs (2 ^ ·)) (ha : a ≤ σ.dim s)
    (hb : b ≤ σ.dim s) : a ^ b ≤ σ.dim (s + 3) :=
  (a.pow_le_two_pow_mul b).trans (hσ _ _ (hσ.mul_le_dim_add_two ha hb))

def ofDim (d : ℕ → ℕ) (two_le : ∀ s : ℕ, 2 ≤ d s)
    (double : ∀ s : ℕ, 2 * d s ≤ d (s + 1)) (B : ℕ) (le : d 0 ≤ B) : GrowthScale where
  dim := d
  size s := B ^ d s ^ s
  two_le_dim := two_le
  dim_le_size
    | 0 => by simpa using le
    | s + 1 => (Nat.le_self_pow s.succ_ne_zero _).trans (Nat.lt_pow_self ((two_le 0).trans le)).le
  two_mul_dim_le := double
  size_pow_dim_le s := by
    rw [← pow_mul, ← pow_succ]
    gcongr <;> linarith [two_le 0, double s]

def powers (σ : GrowthScale) (X : ℕ) : GrowthScale :=
  ofDim σ.dim σ.two_le_dim σ.two_mul_dim_le (X + σ.dim 0) le_add_self

theorem le_powers (σ : GrowthScale) (X s : ℕ) : X ≤ σ.powers X s :=
  le_size_of_level_le (s := 0) (by simp [powers, ofDim]) s.zero_le

theorem DimAbsorbs.powers (hσ : σ.DimAbsorbs f) (X : ℕ) : (σ.powers X).DimAbsorbs f := hσ

theorem powers_le_pow (σ : GrowthScale) {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    σ.powers X s ≤ X ^ σ.dim s ^ (s + 1) := by
  have base_le : X + σ.dim 0 ≤ X ^ σ.dim s := by
    grw [σ.dim_mono s.zero_le, Nat.add_le_mul hX (σ.two_le_dim s), Nat.mul_le_pow (by omega)]
  rw [pow_succ', pow_mul]
  exact Nat.pow_le_pow_left base_le _

theorem powers_le_pow_size (σ : GrowthScale) {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    σ.powers X s ≤ X ^ σ (s + 2) :=
  have exponent_le : σ.dim s ^ (s + 1) ≤ σ (s + 2) :=
    pow_le_size_succ_of_le_dim (le_size_of_le_dim le_rfl s.le_succ)
      (le_dim_of_le_add_two (by omega))
  (σ.powers_le_pow hX s).trans (Nat.pow_le_pow_right (by omega) exponent_le)

def slowest (n X : ℕ) : GrowthScale :=
  ofDim (fun s : ℕ => (n + 2) * 2 ^ s) (fun s => by nlinarith [Nat.one_le_two_pow (n := s)])
    (fun s => le_of_eq (by ring)) (X + n + 2) (by simp)

theorem le_slowest (n X s : ℕ) : X ≤ slowest n X s :=
  le_size_of_level_le (s := 0) (by simp [slowest, ofDim, add_assoc]) s.zero_le

theorem le_dim_slowest (n X s : ℕ) : n ≤ (slowest n X).dim s :=
  le_dim_of_level_le (s := 0) (by simp [slowest, ofDim]) s.zero_le

theorem slowest_le_pow {n X s m : ℕ} (hm : n + 1 + s ≤ m) :
    slowest n X s ≤ (X + n + 2) ^ 2 ^ m ^ 2 := by
  have dim_le : n + 2 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self
  refine Nat.pow_le_pow_right (by omega) ?_
  calc ((n + 2) * 2 ^ s) ^ s ≤ (2 ^ (n + 1) * 2 ^ s) ^ s := by gcongr
    _ = 2 ^ ((n + 1 + s) * s) := by rw [← pow_add, ← pow_mul]
    _ ≤ 2 ^ m ^ 2 := Nat.pow_le_pow_right two_pos (sq m ▸ Nat.mul_le_mul hm (by omega))

theorem DimAbsorbs.exists_growthScale_between_levels (hσ : σ.DimAbsorbs (2 ^ ·)) (s : ℕ) :
    ∃ τ : GrowthScale, (∀ t, σ s ≤ τ t) ∧ ∀ t ≤ σ.dim s, τ t ≤ σ (s + 10) := by
  refine ⟨slowest 0 (σ s), le_slowest 0 _, fun t ht => ?_⟩
  have length_le : 1 + t ≤ σ.dim (s + 1) := add_le_dim (one_le_two.trans (σ.two_le_dim s)) ht
  have base_le := calc σ s + 2
    _ ≤ σ (s + 1) := add_le le_rfl (σ.two_le s)
    _ ≤ σ (s + 9) := σ.mono (by omega)
  have square_le : σ.dim (s + 1) ^ 2 ≤ σ.dim (s + 4) :=
    hσ.pow_le_dim_add_three le_rfl (σ.two_le_dim _)
  have exponent_le := calc 2 ^ σ.dim (s + 1) ^ 2
    _ ≤ σ.dim (s + 5) := hσ _ _ square_le
    _ ≤ σ.dim (s + 9) := σ.dim_mono (by omega)
  calc slowest 0 (σ s) t ≤ (σ s + 2) ^ 2 ^ σ.dim (s + 1) ^ 2 := slowest_le_pow length_le
    _ ≤ σ (s + 10) := pow_le_size_succ_of_le_dim base_le exponent_le

end GrowthScale
