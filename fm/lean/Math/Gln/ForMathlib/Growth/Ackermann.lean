import Gln.ForMathlib.Growth.Scale
later_mathlib

namespace FastGrowingBounds

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

theorem tower_eq_iterate (k x : ℕ) : tower k x = (2 ^ ·)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tower, ih, Function.iterate_succ_apply']

theorem tower_tower (k l x : ℕ) : tower k (tower l x) = tower (k + l) x := by
  simp only [tower_eq_iterate, Function.iterate_add_apply]

@[gcongr]
theorem tower_mono {k l x y : ℕ} (hkl : k ≤ l) (hxy : x ≤ y) : tower k x ≤ tower l y := by
  rw [tower_eq_iterate, tower_eq_iterate]
  calc (2 ^ ·)^[k] x ≤ (2 ^ ·)^[k] y := (pow_right_mono₀ one_le_two).iterate k hxy
    _ ≤ (2 ^ ·)^[l] y :=
      Function.monotone_iterate_of_id_le (fun _ => Nat.lt_two_pow_self.le) hkl y

theorem tower_strictMono (k : ℕ) : StrictMono (tower k) := by
  induction k with
  | zero => exact strictMono_id
  | succ k ih => exact (pow_right_strictMono₀ one_lt_two).comp ih

theorem two_pow_mul_tower_le (k n x : ℕ) : 2 ^ n * tower (k + 1) x ≤ tower (k + 1) (x + n) := by
  rw [tower, tower, ← pow_add, add_comm x]
  exact Nat.pow_le_pow_right two_pos ((tower_strictMono k).add_le_nat n x)

theorem le_tower (k x : ℕ) : x ≤ tower k x := tower_mono k.zero_le le_rfl

theorem two_pow_le_ack_three (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  rw [ack_three, pow_add]
  omega

theorem iterate_ack_le (m k x : ℕ) : (ack m)^[k] x ≤ ack (m + 1) (x + k) := by
  induction k with
  | zero => exact (lt_ack_right _ x).le
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]
    exact ack_mono_right m ih

theorem pow_self_le_ack_three (x : ℕ) : x ^ x ≤ ack 3 (ack 3 x) :=
  have square_le : x * x ≤ ack 3 x := by
    have h := x.sq_le_two_pow_succ; have := x.one_le_two_pow; rw [ack_three, pow_add]; rw [sq] at h; omega
  calc x ^ x ≤ 2 ^ (x * x) := x.pow_le_two_pow_mul x
    _ ≤ 2 ^ ack 3 x := Nat.pow_le_pow_right two_pos square_le
    _ ≤ ack 3 (ack 3 x) := two_pow_le_ack_three _

theorem pow_self_le_ack {m : ℕ} (hm : 4 ≤ m) (x : ℕ) : x ^ x ≤ ack m x := by
  refine le_trans ?_ (ack_mono_left x hm)
  rcases x with _ | x
  · exact ack_pos 4 0
  calc (x + 1) ^ (x + 1) ≤ ack 3 (ack 3 (x + 1)) := pow_self_le_ack_three _
    _ ≤ ack 3 (ack 4 x) := ack_mono_right 3 (ack_succ_right_le_ack_succ_left 3 x)
    _ = ack 4 (x + 1) := (ack_succ_succ 3 x).symm

theorem add_le_ack_five (x : ℕ) : x + 65533 ≤ ack 5 x := by
  have zero : ack 5 0 = 65533 := by
    rw [ack_succ_zero, ack_succ_succ, ack_succ_zero, ack_three, ack_three]
    norm_num
  simpa [zero, add_comm] using (ack_strictMono_right 5).add_le_nat x 0

theorem ack_le_ack_succ_of_le_mul_pow {m t g : ℕ} (k : ℕ) (ht : t ≤ 2 ^ 64 * (g + 2) ^ k)
    (hm : 5 ≤ m := by omega)
    (hk : k ≤ 512 := by omega) : ack m t ≤ ack (m + 1) (g + 1) := by
  have large := add_le_ack_five g
  set x := ack 5 g
  rw [ack_succ_succ]
  apply ack_mono_right
  calc t ≤ x ^ 64 * x ^ k := ht.trans (by gcongr <;> omega)
    _ ≤ x ^ x := (pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ack 5 (g + 1) := (pow_self_le_ack le_rfl x).trans_eq (ack_succ_succ 4 g).symm
    _ ≤ ack (m + 1) g := (ack_mono_left _ hm).trans (ack_succ_right_le_ack_succ_left m g)

theorem computable_ack_add (m c : ℕ) : Computable fun b => ack m (b + c) :=
  computable₂_ack.comp (Computable.const m) (Primrec.nat_add.comp .id (.const c)).to_comp

end FastGrowingBounds

namespace GrowthScale

open FastGrowingBounds

theorem mul_tower_le (σ : GrowthScale) {s h x : ℕ} (hx : x ≤ 2 ^ σ s) :
    x * tower (h + 1) (σ s) ≤ tower (h + 1) (σ (s + 1)) := by
  grw [hx, two_pow_mul_tower_le, σ.add_le le_rfl le_rfl]

def fixedTower (h : ℕ) : GrowthScale where
  dim := tower (h + 2)
  size := tower (h + 3)
  two_le_dim _ := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2
  dim_le_size _ := tower_mono (by omega) le_rfl
  two_mul_dim_le := two_pow_mul_tower_le (h + 1) 1
  size_pow_dim_le s :=
    calc tower (h + 3) s ^ tower (h + 2) s = 2 ^ 2 ^ (2 ^ 1 * tower (h + 1) s) := by
          simp only [tower, pow_one, two_mul, pow_add, pow_mul]
      _ ≤ 2 ^ 2 ^ tower (h + 1) (s + 1) := by grw [two_pow_mul_tower_le]

def ofPowSelfLE (u : ℕ → ℕ) (two_le : ∀ s : ℕ, 2 ≤ u s)
    (step : ∀ s : ℕ, u s ^ u s ≤ u (s + 1)) : GrowthScale where
  dim := u
  size := u
  two_le_dim := two_le
  dim_le_size _ := le_rfl
  two_mul_dim_le s := by grw [two_le s, Nat.mul_le_pow (Nat.ne_of_gt (two_le s)), step]
  size_pow_dim_le := step

def ackermann (m : ℕ) (hm : 4 ≤ m) : GrowthScale :=
  ofPowSelfLE (ack (m + 1)) (one_lt_ack_succ_left m)
    fun s => (pow_self_le_ack hm _).trans_eq (ack_succ_succ m s).symm

@[simp] theorem ackermann_apply {m : ℕ} (hm : 4 ≤ m) (s : ℕ) : ackermann m hm s = ack (m + 1) s :=
  rfl

theorem absorbs_ackermann {m : ℕ} (hm : 4 ≤ m) : (ackermann m hm).Absorbs (ack m) :=
  fun s _ hx => (ack_mono_right m hx).trans_eq (ack_succ_succ m s).symm

theorem le_dim_ackermann {m : ℕ} (hm : 4 ≤ m) (g : ℕ) : g ≤ (ackermann m hm).dim g :=
  le_dim_of_le_add_two le_self_add

theorem ack_four_two_mul_succ (s : ℕ) : ack 4 (2 * (s + 1)) = ack 3 (ack 3 (ack 4 (2 * s))) := by
  rw [mul_add_one, ack_succ_succ, ack_succ_succ]

def towers : GrowthScale :=
  ofPowSelfLE (fun s => ack 4 (2 * s)) (fun _ => one_lt_ack_succ_left 3 _)
    fun s => (pow_self_le_ack_three _).trans_eq (ack_four_two_mul_succ s).symm

@[simp] theorem towers_apply (s : ℕ) : towers s = ack 4 (2 * s) := rfl

theorem le_towers (s : ℕ) : s ≤ towers s := towers.strictMono.le_apply

theorem absorbs_towers : towers.Absorbs (ack 3) := fun s _ hx =>
  ((ack_mono_right 3 hx).trans (lt_ack_right 3 _).le).trans_eq (ack_four_two_mul_succ s).symm

theorem dimAbsorbs_towers : towers.DimAbsorbs (2 ^ ·) :=
  (absorbs_towers.mono two_pow_le_ack_three).dimAbsorbs

variable {σ : GrowthScale} {m n s a : ℕ}

theorem Absorbs.of_ack_le (hσ : σ.Absorbs (ack n)) (hmn : m ≤ n) : σ.Absorbs (ack m) :=
  hσ.mono fun x => ack_mono_left x hmn

theorem Absorbs.id_of_ack (hσ : σ.Absorbs (ack m)) : σ.Absorbs id :=
  hσ.mono fun x => (lt_ack_right m x).le

theorem DimAbsorbs.of_ack_le (hσ : σ.DimAbsorbs (ack n)) (hmn : m ≤ n) : σ.DimAbsorbs (ack m) :=
  fun s x hx => (ack_mono_left x hmn).trans (hσ s x hx)

theorem DimAbsorbs.two_pow_of_ack (hσ : σ.DimAbsorbs (ack 4)) : σ.DimAbsorbs (2 ^ ·) :=
  fun s x hx => (two_pow_le_ack_three x).trans ((ack_mono_left x (by norm_num)).trans (hσ s x hx))

theorem Absorbs.tower_le (hσ : σ.Absorbs id) (ha : a ≤ σ s) (k : ℕ) :
    tower k a ≤ σ (s + 2 * k) := by
  induction k with
  | zero => exact ha
  | succ k ih => exact hσ.le_of_le_two_pow (Nat.pow_le_pow_right two_pos ih)

theorem Absorbs.exists_absorbed_growthScale_of_ack_succ (hσ : σ.Absorbs (ack (m + 1)))
    (hm : 4 ≤ m) :
    ∃ τ : GrowthScale, τ.Absorbs (ack m) ∧ σ.Absorbs τ :=
  ⟨ackermann m hm, absorbs_ackermann hm, hσ⟩

theorem Absorbs.exists_between (hσ : σ.Absorbs (ack (m + 2))) (s : ℕ) (hm : 4 ≤ m := by norm_num) :
    ∃ (τ : GrowthScale) (t : ℕ), τ.Absorbs (ack m) ∧ σ s ≤ τ t ∧ τ (t + 10 ^ 19) ≤ σ (s + 1) := by
  refine ⟨ackermann m hm, σ s, absorbs_ackermann _, (lt_ack_right _ _).le,
    le_trans ?_ (hσ.iterate_le le_rfl 1)⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (σ.one_le s)
  rw [ha]
  exact FastGrowingBounds.ack_le_ack_succ_of_le_mul_pow 1 (by simp only [pow_one]; omega)

theorem Absorbs.towers_le (hσ : σ.Absorbs (ack 4)) (ha : a ≤ σ s) : towers a ≤ σ.dim (s + 2) :=
  hσ _ _ (mul_le (σ.two_le s) ha)

theorem DimAbsorbs.powers_le_pow_dim {X : ℕ} (hσ : σ.DimAbsorbs (ack 4)) (le : σ s ≤ X) (c : ℕ) :
    σ.powers X (s + c) ≤ X ^ σ.dim (s + c + 5) := by
  have two_le : 2 ≤ X := (σ.two_le s).trans le
  have exponent_le : σ.dim (s + c) ^ (s + c + 1) ≤ σ.dim (s + c + 5) :=
    hσ.two_pow_of_ack.pow_le_dim_add_three (σ.dim_mono le_self_add)
      (le_dim_of_le_add_two (by omega))
  exact (σ.powers_le_pow two_le _).trans (Nat.pow_le_pow_right (by omega) exponent_le)

end GrowthScale
