import Init

set_option autoImplicit false

namespace GRH.CongruenceProgression

/-!
# Congruence-Progression Conditional Analytic Bridge and Structural Obstructions

Core Lean 4.33.0 formalization (`import Init` only) for Target 2 of the Dirichlet-GRH
compression study on `grh-compact` (`auxiliary-primes.md`):
1. Explicit contractual `Terms` (`supplies_terms`, `holds_on`) and `DyadicMeanSpec`, separating
   the conditional analytic `DyadicMeanBound` terms from CM height-2 supersingular producer terms.
2. Odd-exponent prime-power parity filtering (`(-L'/L)(s, χ) - (-L'/L)(2s, χ²)`) and finite
   abelian character orthogonality projecting onto `p ^ j ≡ 1 (mod M)` with `j` odd, instantiated
   constructively on concrete Dirichlet character groups (`M = 1, 3, 4, 8, 12, 24`) and `(Z/2Z)^r`.
3. Mellin kernel support `(1 : Q) ≤ (n : Q) / 2` for every prime power `n = p ^ j ≥ 2` across all
   `M ≥ 1` (extending `auxiliary-primes.md` line 35) and positivity of `K(s)` on `(1/2, 1)`.
4. Simple-pole logarithmic-derivative algebra of `Φ_G(s)` across `Re s > 0` (even at higher-order
   zeros `m ≥ 2` of `E_{χ²}(2s)` on `0 < Re s ≤ 1/2`, resolving `auxiliary-primes.md` line 45),
   main-term pole cancellation at `s = 1`, strip residue formula, and `ZeroFreeTwist`-free
   conditional zero exclusion.
5. Four separated structural obstructions to establishing `DyadicMeanBound` unconditionally without
   an imaginary-quadratic CM field `K = Q(√(-d))` (`d ∤ M`):
   - Obstruction 1: Off-line zero growth witness refuting `DyadicMeanBound` (`GRH` equivalence).
   - Obstruction 2: Conductor-dividing-`M` collapse (`localAsk = 0`) and Shimura-Taniyama ordinary
     slopes `{0, 1}` under complete splitting (`card D_v = 1`), requiring `2 ≤ card D_v` for
     supersingular slope `1 / 2`.
   - Obstruction 3: Fixed-`d0` congruence failure `¬ (18480 * d0 ∣ 2 * (d0 + 1))`.
   - Obstruction 4: One-sided `-R(d, M, 2x)` sign reversal, `AdmissibleData.scale` threshold
     cardinality `< p - 1` equidistribution shortfall, and finite-`d` average negative twist poles.
-/

/-! ## 1. Exact Rational Carrier (`Q`), Finite Sums, Set Cardinality, and Modular Powers -/

/-- Exact rational carrier backed by standard normalized `Rat` (`den ≠ 0`, coprime `num`/`den`). -/
abbrev Q : Type := Rat

@[simp] theorem q_zero_add (a : Q) : 0 + a = a := Rat.zero_add a
@[simp] theorem q_add_zero (a : Q) : a + 0 = a := Rat.add_zero a

theorem q_sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem q_mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

theorem q_lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr h1 (Rat.le_trans h2 hca))

theorem q_lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr h2 (Rat.le_trans hca h1))

theorem q_lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  q_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

theorem q_add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

theorem q_sub_nonpos_of_le {a b : Q} (h : a ≤ b) : a - b ≤ 0 := by
  rw [Rat.sub_right_le_iff_le_add, q_zero_add]
  exact h

theorem q_sub_pos_of_lt {a b : Q} (h : b < a) : 0 < a - b := by
  have hle : b ≤ a := Rat.le_of_lt h
  have hnn : 0 ≤ a - b := (Rat.le_iff_sub_nonneg b a).mp hle
  rcases Rat.lt_iff_le_and_ne.mp h with ⟨_, hne⟩
  refine Rat.lt_iff_le_and_ne.mpr ⟨hnn, ?_⟩
  intro hEq
  apply hne
  have h0 : a - b = 0 := hEq.symm
  calc b = 0 + b := (q_zero_add b).symm
    _ = (a - b) + b := by rw [h0]
    _ = a := Rat.sub_add_cancel

theorem q_inv_nonneg {a : Q} (ha : 0 < a) : 0 ≤ a⁻¹ :=
  Rat.le_of_lt (Rat.inv_pos.mpr ha)

theorem q_div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (q_inv_nonneg hb)

theorem q_div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem q_div_le_iff {a b c : Q} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at hm
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (q_inv_nonneg hb)
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hb), Rat.mul_one, ← Rat.div_def] at hm

theorem q_le_div_iff {a b c : Q} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hc)] at hm
  · intro h
    have hm := Rat.mul_le_mul_of_nonneg_right h (q_inv_nonneg hc)
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hc), Rat.mul_one, ← Rat.div_def] at hm

theorem q_div_le_div_of_nonneg_left {a b c : Q} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := q_lt_of_lt_of_le hb hbc
  rw [q_div_le_iff hc]
  have hab0 : 0 ≤ a / b := q_div_nonneg ha hb
  have hm := Rat.mul_le_mul_of_nonneg_left hbc hab0
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at hm

theorem q_div_eq_of_mul_eq {a b c : Q} (hb : b ≠ 0) (h : c * b = a) : a / b = c := by
  rw [← h]
  exact Rat.mul_div_cancel hb

theorem q_neg_div_neg (a b : Q) (hb : b ≠ 0) : (-a) / (-b) = a / b := by
  have hnb : -b ≠ 0 := by
    intro h0
    apply hb
    calc b = -(-b) := (Rat.neg_neg b).symm
      _ = -0 := by rw [h0]
      _ = 0 := Rat.neg_zero
  apply q_div_eq_of_mul_eq hnb
  calc (a / b) * (-b)
      = -((a / b) * b) := Rat.mul_neg (a / b) b
    _ = -a := by rw [Rat.div_mul_cancel hb]

theorem q_mul_eq_zero_right {a b : Q} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  have hm := congrArg (fun z => a⁻¹ * z) hab
  simp only [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at hm
  exact hm

theorem q_div_ne_zero {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h0
  have hm := congrArg (fun z => z * b) h0
  rw [Rat.div_mul_cancel hb, Rat.zero_mul] at hm
  exact ha hm

/-- Exact rational positive part `max(z, 0)`. -/
def posPart (z : Q) : Q :=
  if 0 ≤ z then z else 0

theorem posPart_nonneg (z : Q) : 0 ≤ posPart z := by
  unfold posPart
  split
  · assumption
  · exact Rat.le_refl

theorem posPart_eq_zero_of_nonpos {z : Q} (hz : z ≤ 0) : posPart z = 0 := by
  unfold posPart
  split
  · next h0 => exact Rat.le_antisymm hz h0
  · rfl

/-- Exact sum over `Fin n` in `Q`. -/
def finSum : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 0
  | n + 1, f =>
      finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i : Fin n, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem finSum_eq_zero {n : Nat} {f : Fin n → Q} (h : ∀ i : Fin n, f i = 0) :
    finSum f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      h ⟨m, Nat.lt_succ_self m⟩, q_add_zero]

theorem finSum_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ m ih =>
    simp only [finSum]
    exact Rat.add_nonneg (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_add {n : Nat} (f g : Fin n → Q) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    let sf := finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sg := finSum (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    change (sf + sg) + (f ⟨m, Nat.lt_succ_self m⟩ + g ⟨m, Nat.lt_succ_self m⟩) =
      (sf + f ⟨m, Nat.lt_succ_self m⟩) + (sg + g ⟨m, Nat.lt_succ_self m⟩)
    rw [Rat.add_assoc sf sg _, ← Rat.add_assoc sg, Rat.add_comm sg,
      Rat.add_assoc, ← Rat.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → Q) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero =>
    simp [finSum, Rat.neg_zero]
  | succ m ih =>
    simp only [finSum, ih, Rat.neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → Q) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have hEq : (fun i => f i - g i) = (fun i => f i + (-g i)) := by
    funext i
    exact Rat.sub_eq_add_neg (f i) (g i)
  rw [hEq, finSum_add, finSum_neg, ← Rat.sub_eq_add_neg]

theorem finSum_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih, Rat.mul_add]

theorem finSum_const {n : Nat} (c : Q) :
    finSum (fun _ : Fin n => c) = (n : Q) * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih]
    rw [Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul]

theorem finSum_ge_at {n : Nat} (f : Fin n → Q) (hf : ∀ i : Fin n, 0 ≤ f i) (i0 : Fin n) :
    f i0 ≤ finSum f := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    simp only [finSum]
    by_cases hLast : i0.val = m
    · have hi0 : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hLast
      rw [hi0]
      have hPrev : 0 ≤ finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        finSum_nonneg (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      calc f ⟨m, Nat.lt_succ_self m⟩
          = 0 + f ⟨m, Nat.lt_succ_self m⟩ := (q_zero_add _).symm
        _ ≤ finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
              f ⟨m, Nat.lt_succ_self m⟩ := Rat.add_le_add_right.mpr hPrev
    · have hLt : i0.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i0.isLt) hLast
      let i0' : Fin m := ⟨i0.val, hLt⟩
      have hSub := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) i0'
      have hLast0 : 0 ≤ f ⟨m, Nat.lt_succ_self m⟩ := hf ⟨m, Nat.lt_succ_self m⟩
      have hEq : f ⟨i0'.val, Nat.lt_succ_of_lt i0'.isLt⟩ = f i0 := by
        congr 1
      rw [hEq] at hSub
      calc f i0 ≤ finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := hSub
        _ = finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 0 := (q_add_zero _).symm
        _ ≤ finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
              f ⟨m, Nat.lt_succ_self m⟩ := Rat.add_le_add_left.mpr hLast0

theorem finSum_delta {n : Nat} (target : Fin n) (c : Q) :
    finSum (fun v : Fin n => if v = target then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 target
  | succ m ih =>
    simp only [finSum]
    by_cases hLast : target.val = m
    · have hTarget : target = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hLast
      subst hTarget
      have hZero : finSum (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩
          then c else 0) = 0 := by
        apply finSum_eq_zero
        intro i
        have hNe : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro hEq
          have hv : i.val = m := congrArg Fin.val hEq
          omega
        simp [hNe]
      rw [hZero, q_zero_add]
      simp
    · have hLt : target.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ target.isLt) hLast
      let target' : Fin m := ⟨target.val, hLt⟩
      have hCongr : finSum (fun i : Fin m =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = target then c else 0) =
          finSum (fun i : Fin m => if i = target' then c else 0) := by
        apply finSum_congr
        intro i
        have hIff : ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = target) ↔ (i = target') := by
          constructor
          · intro hEq
            have hv : i.val = target.val := congrArg Fin.val hEq
            exact Fin.ext hv
          · intro hEq
            have hv : i.val = target'.val := congrArg Fin.val hEq
            exact Fin.ext hv
        by_cases hi : i = target'
        · have hi1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = target := hIff.mpr hi
          rw [if_pos hi1, if_pos hi]
        · have hi1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ target :=
            fun hEq => hi (hIff.mp hEq)
          rw [if_neg hi1, if_neg hi]
      have hLastNe : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ target := by
        intro hEq
        exact hLast (congrArg Fin.val hEq).symm
      rw [hCongr, ih target']
      simp [hLastNe]

theorem finSum_natCast_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    finSum (fun i : Fin n => (f i : Q)) = 0 ↔ ∀ i : Fin n, f i = 0 := by
  constructor
  · intro hZero i
    by_cases hfi : f i = 0
    · exact hfi
    · have hPosNat : 0 < f i := Nat.pos_of_ne_zero hfi
      have hPosQ : (0 : Q) < (f i : Q) := Rat.natCast_pos.mpr hPosNat
      have hLe : (f i : Q) ≤ finSum (fun j : Fin n => (f j : Q)) :=
        finSum_ge_at (fun j => (f j : Q)) (fun _ => Rat.natCast_nonneg) i
      rw [hZero] at hLe
      exact False.elim (Rat.not_le.mpr hPosQ hLe)
  · intro hAll
    apply finSum_eq_zero
    intro i
    rw [hAll i]
    rfl

/-- Exact natural-number sum over `Fin n`. -/
def finNatSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      finNatSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨n, Nat.lt_succ_self n⟩

theorem finNatSum_cast_eq_finSum {n : Nat} (f : Fin n → Nat) :
    (finNatSum f : Q) = finSum (fun i : Fin n => (f i : Q)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finNatSum, finSum, Rat.natCast_add]
    rw [ih]

theorem finNatSum_ge_at {n : Nat} (f : Fin n → Nat) (i0 : Fin n) :
    f i0 ≤ finNatSum f := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ m ih =>
    simp only [finNatSum]
    by_cases hLast : i0.val = m
    · have hi0 : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hLast
      rw [hi0]
      omega
    · have hLt : i0.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i0.isLt) hLast
      have hSub := ih (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨i0.val, hLt⟩
      have hEq : f ⟨i0.val, Nat.lt_succ_of_lt hLt⟩ = f i0 := by congr 1
      rw [hEq] at hSub
      omega

/-- Exact cardinality of a boolean predicate on `Fin n`. -/
def finCard : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S =>
      finCard (fun i : Fin n => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        (if S ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)

/-- Boolean intersection of two subsets on `Fin n`. -/
def finInter {n : Nat} (A B : Fin n → Bool) : Fin n → Bool :=
  fun i => A i && B i

theorem bool_inter_indicator_le (a b : Bool) :
    (if a && b then 1 else 0) ≤ (if a then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem finCard_inter_le_left {n : Nat} (A B : Fin n → Bool) :
    finCard (finInter A B) ≤ finCard A := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [finCard]
    have hPrev := ih (fun i => A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hLast := bool_inter_indicator_le (A ⟨m, Nat.lt_succ_self m⟩) (B ⟨m, Nat.lt_succ_self m⟩)
    exact Nat.add_le_add hPrev hLast

/-- Structural halving on `Nat` without `Nat` division. -/
def halfNat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halfNat n + 1

theorem halfNat_two_mul (k : Nat) : halfNat (2 * k) = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hEq : 2 * (m + 1) = (2 * m) + 2 := by omega
    rw [hEq, halfNat, ih]

/-- Integer power `b ^ n` by structural recursion on `n`. -/
def intPow (b : Int) : Nat → Int
  | 0 => 1
  | n + 1 => intPow b n * b

theorem intPow_neg_one_odd (k : Nat) : intPow (-1) (2 * k + 1) = -1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hEq : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hEq, intPow, intPow, ih]
    decide

/-! ## 2. `Terms` and `DyadicMeanSpec` (IC-3) -/

/-- Contractual terms separating the conditional analytic `DyadicMeanBound` bridge from the
varying imaginary-quadratic CM supersingular producer (`AGENTS.md § Terms`). -/
structure Terms where
  scopeTag : String := "grh-compact.congruence-progression-bridge"
  modulusAllPositive : Bool := true
  dyadicMeanBoundSupplied : Bool := true
  globalPolarLandauSimplePoles : Bool := true
  cmHeightTwoProducerRequired : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Terms for the `ZeroFreeTwist`-free conditional analytic bridge (`DyadicMeanBound` supplied). -/
def conditionalBridgeTerms : Terms := {}

/-- Distinct terms for the fixed-`d` CM height-2 supersingular arithmetic producer (`New/`). -/
def cmSupersingularProducerTerms : Terms where
  scopeTag := "grh-compact.cm-supersingular-producer"
  modulusAllPositive := false
  dyadicMeanBoundSupplied := false
  globalPolarLandauSimplePoles := true
  cmHeightTwoProducerRequired := true

theorem conditional_vs_cm_terms_distinct :
    conditionalBridgeTerms ≠ cmSupersingularProducerTerms := by
  decide

/-- Exact rational specification of the congruence-progression dyadic-mean spectral test
for modulus `M ≥ 1` (`φ(M) ≥ 1`), strip parameter `1/2 < β < 1`, and candidate point `ρ`
with `β < Re ρ < 1`, recording contractual `Terms` (`supplies_terms`, `holds_on`) without
smuggling derived kernel positivity or zero-exclusion conclusions as structure fields. -/
structure DyadicMeanSpec where
  supplies_terms : Terms
  holds_on : List Terms
  terms_recorded : supplies_terms ∈ holds_on
  modulus : Nat
  modulus_pos : 0 < modulus
  phiM : Nat
  phiM_pos : 0 < phiM
  beta : Q
  half_lt_beta : (1 : Q) / 2 < beta
  beta_lt_one : beta < 1
  reRho : Q
  beta_lt_reRho : beta < reRho
  reRho_lt_one : reRho < 1
  two_pow_reRho_sub_one : Q
  two_pow_pos : 0 < two_pow_reRho_sub_one
  two_pow_lt_one : two_pow_reRho_sub_one < 1
  logTwoApprox : Q
  logTwoApprox_pos : 0 < logTwoApprox
  untwistedOrd : Fin phiM → Nat
  sqDoubleOrd : Fin phiM → Nat
  sqDoubleOrd_zero_on_right_half : ∀ χ : Fin phiM, sqDoubleOrd χ = 0
  isRealChar : Fin phiM → Bool

/-- Explicit inhabited witness on `M = 24` (`φ(24) = 8`, matching `check_average.py`),
`β = 5/8`, `Re ρ = 3/4`, `2^{Re ρ - 1} ≈ 84/100 ∈ (0, 1)`, and zero strip multiplicities. -/
def exampleDyadicMeanSpec : DyadicMeanSpec where
  supplies_terms := conditionalBridgeTerms
  holds_on := [conditionalBridgeTerms]
  terms_recorded := List.Mem.head []
  modulus := 24
  modulus_pos := by decide
  phiM := 8
  phiM_pos := by decide
  beta := (5 : Q) / 8
  half_lt_beta := by with_unfolding_all decide
  beta_lt_one := by with_unfolding_all decide
  reRho := (3 : Q) / 4
  beta_lt_reRho := by with_unfolding_all decide
  reRho_lt_one := by with_unfolding_all decide
  two_pow_reRho_sub_one := (84 : Q) / 100
  two_pow_pos := by with_unfolding_all decide
  two_pow_lt_one := by with_unfolding_all decide
  logTwoApprox := (693 : Q) / 1000
  logTwoApprox_pos := by with_unfolding_all decide
  untwistedOrd := fun _ => 0
  sqDoubleOrd := fun _ => 0
  sqDoubleOrd_zero_on_right_half := fun _ => rfl
  isRealChar := fun _ => true

instance inhabited_dyadicMeanSpec : Inhabited DyadicMeanSpec :=
  ⟨exampleDyadicMeanSpec⟩

/-! ## 3. Odd-Power Parity Filter and Character Orthogonality (F06 / IC-3) -/

/-- For any multiplicative `χ : Nat → Q` with `χ 1 = 1`, `χ (p ^ j) = (χ p) ^ j`. -/
theorem mult_char_pow
    (χ : Nat → Q) (hOne : χ 1 = 1) (hMul : ∀ a b : Nat, χ (a * b) = χ a * χ b)
    (p j : Nat) : χ (p ^ j) = (χ p) ^ j := by
  induction j with
  | zero =>
    rw [Nat.pow_zero, Rat.pow_zero]
    exact hOne
  | succ m ih =>
    rw [Nat.pow_succ, hMul, ih, Rat.pow_succ]

/-- Even prime-power identity `χ (p ^ (2 * k)) = ((χ p) ^ 2) ^ k`. -/
theorem mult_char_even_pow
    (χ : Nat → Q) (hOne : χ 1 = 1) (hMul : ∀ a b : Nat, χ (a * b) = χ a * χ b)
    (p k : Nat) : χ (p ^ (2 * k)) = ((χ p) ^ 2) ^ k := by
  rw [mult_char_pow χ hOne hMul p (2 * k)]
  induction k with
  | zero =>
    rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | succ m ih =>
    have hEq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hEq, Rat.pow_succ, Rat.pow_succ, ih, Rat.pow_succ,
      Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.mul_assoc]
    exact (Rat.pow_succ (χ p * χ p) m).symm

/-- Even-exponent subtrahend coming from `(-L'/L)(2s, χ²)` at prime power `p ^ j`. -/
def evenPowerSubtrahend (χ : Nat → Q) (p j : Nat) : Q :=
  if j % 2 == 0 then ((χ p) ^ 2) ^ (halfNat j) else 0

/-- Parity-filtered prime-power coefficient `χ(p^j) - evenPowerSubtrahend χ p j`. -/
def parityFilteredCoeff (χ : Nat → Q) (p j : Nat) : Q :=
  χ (p ^ j) - evenPowerSubtrahend χ p j

/-- Finite orthogonal family of multiplicative Dirichlet characters modulo `M`. -/
structure OrthogonalCharFamily (M : Nat) where
  phiM : Nat
  phiM_pos : 0 < phiM
  chars : Fin phiM → Nat → Q
  char_one : ∀ c : Fin phiM, chars c 1 = 1
  char_mul : ∀ (c : Fin phiM) (a b : Nat), chars c (a * b) = chars c a * chars c b
  char_orthogonality :
    ∀ n : Nat,
      (finSum fun c : Fin phiM => chars c n) / (phiM : Q) =
        if n % M == 1 % M then 1 else 0

/-- F06 / IC-3 (`odd_power_parity_filter`):
(a) For every multiplicative character `χ : Nat → Q` (`χ 1 = 1`, `χ (a * b) = χ a * χ b`),
    subtracting the squared-character contribution cancels all even prime powers `j = 2 * k`
    identically (`χ (p ^ (2 * k)) - ((χ p) ^ 2) ^ k = 0` and `parityFilteredCoeff χ p (2 * k) = 0`)
    while retaining odd prime powers `j = 2 * k + 1` intact (`parityFilteredCoeff χ p (2 * k + 1) = χ (p ^ (2 * k + 1))`).
(b) Averaging `parityFilteredCoeff` across any `OrthogonalCharFamily M` projects onto odd prime
    powers in the principal congruence class `(p ^ j) % M == 1 % M` with `j % 2 == 1`. -/
theorem odd_power_parity_filter :
    (∀ (χ : Nat → Q),
      χ 1 = 1 →
      (∀ a b : Nat, χ (a * b) = χ a * χ b) →
      ∀ (p k : Nat),
        χ (p ^ (2 * k)) - ((χ p) ^ 2) ^ k = 0 ∧
        parityFilteredCoeff χ p (2 * k) = 0 ∧
        parityFilteredCoeff χ p (2 * k + 1) = χ (p ^ (2 * k + 1)) ∧
        parityFilteredCoeff χ p (2 * k + 1) = (χ p) ^ (2 * k + 1)) ∧
    (∀ (M : Nat) (F : OrthogonalCharFamily M) (p j : Nat),
      (finSum fun c : Fin F.phiM => parityFilteredCoeff (F.chars c) p j) / (F.phiM : Q) =
        if ((p ^ j) % M == 1 % M) && (j % 2 == 1) then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · intro χ hOne hMul p k
    have hEvenEq : χ (p ^ (2 * k)) = ((χ p) ^ 2) ^ k :=
      mult_char_even_pow χ hOne hMul p k
    have hDiffZero : χ (p ^ (2 * k)) - ((χ p) ^ 2) ^ k = 0 := by
      rw [hEvenEq, Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    have hModEven : ((2 * k) % 2 == 0) = true := by
      have hm : (2 * k) % 2 = 0 := by omega
      simp [hm]
    have hModOdd : (((2 * k + 1) % 2) == 0) = false := by
      have hm : (2 * k + 1) % 2 = 1 := by omega
      simp [hm]
    have hFiltEven : parityFilteredCoeff χ p (2 * k) = 0 := by
      unfold parityFilteredCoeff evenPowerSubtrahend
      rw [hModEven, if_pos rfl, halfNat_two_mul]
      exact hDiffZero
    have hFiltOdd : parityFilteredCoeff χ p (2 * k + 1) = χ (p ^ (2 * k + 1)) := by
      unfold parityFilteredCoeff evenPowerSubtrahend
      rw [hModOdd]
      simp [Rat.sub_eq_add_neg, Rat.neg_zero]
    exact ⟨hDiffZero, hFiltEven, hFiltOdd,
      hFiltOdd.trans (mult_char_pow χ hOne hMul p (2 * k + 1))⟩
  · intro M F p j
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · have hk : j = 2 * (halfNat j) := by
        have hDiv : ∀ n : Nat, n % 2 = 0 → n = 2 * halfNat n := by
          intro n
          induction n using Nat.strongRecOn with
          | ind n ih =>
            intro hn0
            match n with
            | 0 => rfl
            | 1 => omega
            | m + 2 =>
              have hm0 : m % 2 = 0 := by omega
              have ihm := ih m (by omega) hm0
              simp only [halfNat]
              omega
        exact hDiv j hj0
      have hTermZero : ∀ c : Fin F.phiM, parityFilteredCoeff (F.chars c) p j = 0 := by
        intro c
        rw [hk]
        unfold parityFilteredCoeff evenPowerSubtrahend
        have hm0 : ((2 * halfNat j) % 2 == 0) = true := by
          have hm : (2 * halfNat j) % 2 = 0 := by omega
          simp [hm]
        rw [hm0, if_pos rfl, halfNat_two_mul]
        rw [mult_char_even_pow (F.chars c) (F.char_one c) (F.char_mul c) p (halfNat j),
          Rat.sub_eq_add_neg, Rat.add_neg_cancel]
      rw [finSum_eq_zero hTermZero]
      have hLhs0 : (0 : Q) / (F.phiM : Q) = 0 := by
        rw [Rat.div_def, Rat.zero_mul]
      have hjOddFalse : (j % 2 == 1) = false := by
        simp [hj0]
      rw [hLhs0, hjOddFalse, Bool.and_false]
      rfl
    · have hTermKeep : ∀ c : Fin F.phiM,
          parityFilteredCoeff (F.chars c) p j = F.chars c (p ^ j) := by
        intro c
        unfold parityFilteredCoeff evenPowerSubtrahend
        have hmFalse : (j % 2 == 0) = false := by
          simp [hj1]
        rw [hmFalse]
        simp [Rat.sub_eq_add_neg, Rat.neg_zero]
      rw [finSum_congr hTermKeep, F.char_orthogonality (p ^ j)]
      have hjOddTrue : (j % 2 == 1) = true := by
        simp [hj1]
      rw [hjOddTrue, Bool.and_true]

/-! ### Constructive Finite Dirichlet Character Families (`M = 1, 3, 4, 8, 12, 24`) -/

def decForallFinProp :
    ∀ {n : Nat} (P : Fin n → Prop) (_ : ∀ i, Decidable (P i)), Decidable (∀ i : Fin n, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, P, inst =>
      match @decForallFinProp n (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => inst ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        inst ⟨n, Nat.lt_succ_self n⟩ with
      | isTrue hInit, isTrue hLast =>
          isTrue (fun i => by
            by_cases hi : i.val < n
            · exact hInit ⟨i.val, hi⟩
            · have hiLt := i.isLt
              have hVal : i.val = n := by omega
              have hEq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hVal
              exact hEq ▸ hLast)
      | isFalse hNotInit, _ =>
          isFalse (fun hAll => hNotInit (fun i => hAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      | _, isFalse hNotLast =>
          isFalse (fun hAll => hNotLast (hAll ⟨n, Nat.lt_succ_self n⟩))

instance instDecidableForallFin {n : Nat} (P : Fin n → Prop) [inst : ∀ i, Decidable (P i)] :
    Decidable (∀ i : Fin n, P i) :=
  decForallFinProp P inst

theorem sign_int_cast_mul (s t : Int)
    (hs : s = -1 ∨ s = 0 ∨ s = 1) (ht : t = -1 ∨ t = 0 ∨ t = 1) :
    ((s * t : Int) : Q) = (s : Q) * (t : Q) := by
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
    with_unfolding_all decide

/-- Helper constructing an `OrthogonalCharFamily M` from an exact `Int`-valued residue table
`Fin phiM → Fin M → Int` in `{-1, 0, 1}`, verifying multiplicativity over `Int` and orthogonality
over `Q` across all residues without external hypotheses. -/
def mkSignResidueCharFamily
    (M phiM : Nat)
    (hM : 0 < M)
    (hPhi : 0 < phiM)
    (table : Fin phiM → Fin M → Int)
    (hRange : ∀ (c : Fin phiM) (u : Fin M),
      table c u = -1 ∨ table c u = 0 ∨ table c u = 1)
    (hOne : ∀ c : Fin phiM, table c ⟨1 % M, Nat.mod_lt 1 hM⟩ = 1)
    (hMul : ∀ (c : Fin phiM) (u v : Fin M),
      table c ⟨(u.val * v.val) % M, Nat.mod_lt _ hM⟩ = table c u * table c v)
    (hOrth : ∀ r : Fin M,
      (finSum fun c : Fin phiM => (table c r : Q)) / (phiM : Q) =
        if r.val == 1 % M then 1 else 0) :
    OrthogonalCharFamily M where
  phiM := phiM
  phiM_pos := hPhi
  chars := fun c n => (table c ⟨n % M, Nat.mod_lt n hM⟩ : Q)
  char_one := by
    intro c
    rw [hOne c]
    rfl
  char_mul := by
    intro c a b
    have hMod : (a * b) % M = ((a % M) * (b % M)) % M := Nat.mul_mod a b M
    have hFin : (⟨(a * b) % M, Nat.mod_lt _ hM⟩ : Fin M) =
        ⟨((a % M) * (b % M)) % M, Nat.mod_lt _ hM⟩ := Fin.ext hMod
    let ua : Fin M := ⟨a % M, Nat.mod_lt a hM⟩
    let ub : Fin M := ⟨b % M, Nat.mod_lt b hM⟩
    rw [hFin, hMul c ua ub]
    exact sign_int_cast_mul (table c ua) (table c ub) (hRange c ua) (hRange c ub)
  char_orthogonality := fun n => hOrth ⟨n % M, Nat.mod_lt n hM⟩

def dirichletTableMod1 : Fin 1 → Fin 1 → Int := fun _ _ => 1

def dirichletTableMod3 : Fin 2 → Fin 3 → Int := fun c r =>
  if r.val == 0 then 0
  else if c.val == 0 then 1
  else if r.val == 1 then 1 else -1

def dirichletTableMod4 : Fin 2 → Fin 4 → Int := fun c r =>
  if r.val % 2 == 0 then 0
  else if c.val == 0 then 1
  else if r.val == 1 then 1 else -1

def dirichletTableMod8 : Fin 4 → Fin 8 → Int := fun c r =>
  if r.val % 2 == 0 then 0
  else
    let s3 : Int := if (c.val == 1 || c.val == 3) && (r.val == 3 || r.val == 7) then -1 else 1
    let s5 : Int := if (c.val == 2 || c.val == 3) && (r.val == 5 || r.val == 7) then -1 else 1
    s3 * s5

def dirichletCharsMod1 : OrthogonalCharFamily 1 :=
  mkSignResidueCharFamily 1 1 (by decide) (by decide) dirichletTableMod1
    (by decide) (by decide) (by decide) (by with_unfolding_all decide)

def dirichletCharsMod3 : OrthogonalCharFamily 3 :=
  mkSignResidueCharFamily 3 2 (by decide) (by decide) dirichletTableMod3
    (by decide) (by decide) (by decide) (by with_unfolding_all decide)

def dirichletCharsMod4 : OrthogonalCharFamily 4 :=
  mkSignResidueCharFamily 4 2 (by decide) (by decide) dirichletTableMod4
    (by decide) (by decide) (by decide) (by with_unfolding_all decide)

def dirichletCharsMod8 : OrthogonalCharFamily 8 :=
  mkSignResidueCharFamily 8 4 (by decide) (by decide) dirichletTableMod8
    (by decide) (by decide) (by decide) (by with_unfolding_all decide)

/-- Constructive Dirichlet character family modulo `12` (`φ(12) = 4`). -/
def dirichletTableMod12 : Fin 4 → Fin 12 → Int := fun c r =>
  dirichletTableMod4 ⟨if c.val < 2 then 0 else 1, by split <;> decide⟩
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩ *
    dirichletTableMod3 ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩
      ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩

def dirichletCharsMod12 : OrthogonalCharFamily 12 :=
  mkSignResidueCharFamily 12 4 (by decide) (by decide) dirichletTableMod12
    (by decide) (by decide) (by decide) (by with_unfolding_all decide)

theorem halfNat_lt_four_of_lt_eight : ∀ idx : Fin 8, halfNat idx.val < 4 := by
  decide

/-- Constructive Dirichlet character family modulo `24` (`φ(24) = 8`, matching `check_average.py`). -/
def dirichletTableMod24 : Fin 8 → Fin 24 → Int := fun c r =>
  dirichletTableMod8 ⟨halfNat c.val, halfNat_lt_four_of_lt_eight c⟩
      ⟨r.val % 8, Nat.mod_lt _ (by decide)⟩ *
    dirichletTableMod3 ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩
      ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩

def dirichletCharsMod24 : OrthogonalCharFamily 24 :=
  mkSignResidueCharFamily 24 8 (by decide) (by decide) dirichletTableMod24
    (by decide) (by decide) (by decide) (by with_unfolding_all decide)

/-- Concrete verification of `odd_power_parity_filter` on `M = 24` (`φ(24) = 8`):
- `5^2 = 25 ≡ 1 (mod 24)` has even exponent `j = 2` -> filtered average `= 0` (killed!).
- `5^3 = 125 ≡ 5 (mod 24)` has odd exponent `j = 3` -> filtered average `= 0` (`≢ 1 mod 24`).
- `73^1 = 73 ≡ 1 (mod 24)` has odd exponent `j = 1` -> filtered average `= 1` (survives!). -/
theorem mod24_parity_orthogonality_examples :
    (finSum fun c => parityFilteredCoeff (dirichletCharsMod24.chars c) 5 2) / (8 : Q) = 0 ∧
    (finSum fun c => parityFilteredCoeff (dirichletCharsMod24.chars c) 5 3) / (8 : Q) = 0 ∧
    (finSum fun c => parityFilteredCoeff (dirichletCharsMod24.chars c) 73 1) / (8 : Q) = 1 := by
  have h1 := odd_power_parity_filter.2 24 dirichletCharsMod24 5 2
  have h2 := odd_power_parity_filter.2 24 dirichletCharsMod24 5 3
  have h3 := odd_power_parity_filter.2 24 dirichletCharsMod24 73 1
  exact ⟨h1, h2, h3⟩

/-! ## 4. Mellin Kernel Support Across All `M ≥ 1` and Strip Positivity (F06 / IC-3) -/

/-- Prime-power smoothing weight `w_x(n) = max(1/n - 1/x, 0)` over exact `Q`. -/
def smoothingWeight (x : Q) (n : Nat) : Q :=
  posPart ((1 : Q) / (n : Q) - (1 : Q) / x)

/-- Exact rational Mellin dyadic kernel `K(s) = (2^{s-1} - 1) / (s * (s - 1))`. -/
def dyadicKernel (s two_pow_s_sub_one : Q) : Q :=
  (two_pow_s_sub_one - 1) / (s * (s - 1))

theorem two_le_pow_of_two_le {p j : Nat} (hp : 2 ≤ p) (hj : 1 ≤ j) :
    2 ≤ p ^ j := by
  cases j with
  | zero => omega
  | succ k =>
    clear hj
    induction k with
    | zero =>
      rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      exact hp
    | succ m ih =>
      rw [Nat.pow_succ]
      have hMul : 2 * 2 ≤ p ^ (m + 1) * p :=
        Nat.le_trans (Nat.mul_le_mul_left 2 hp) (Nat.mul_le_mul_right p ih)
      omega

/-- F06 / IC-3 (`dyadic_kernel_support_ge_one`):
1. Every prime power `n = p ^ j` (`2 ≤ p`, `1 ≤ j`) satisfies `2 ≤ p ^ j` and `(1 : Q) ≤ (p ^ j : Q) / 2`.
2. More generally, for every `n ≥ 2` (covering every prime power contributing to `S(x)` for **all**
   moduli `M ≥ 1`, resolving `auxiliary-primes.md` line 35), `(1 : Q) ≤ (n : Q) / 2`, and for all
   `x : Q` with `0 < x` and `x ≤ 1`, both `posPart (1 / n - 1 / (2 * x)) = 0` and
   `posPart (1 / n - 1 / x) = 0`.
3. For all `s : Q` with `1 / 2 < s < 1` and `0 < two_pow_s_sub_one < 1`, the Mellin dyadic kernel
   satisfies `0 < (two_pow_s_sub_one - 1) / (s * (s - 1))`. -/
theorem dyadic_kernel_support_ge_one :
    (∀ (p j : Nat), 2 ≤ p → 1 ≤ j →
      2 ≤ p ^ j ∧ (1 : Q) ≤ ((p ^ j : Nat) : Q) / 2) ∧
    (∀ (n : Nat), 2 ≤ n →
      (1 : Q) ≤ (n : Q) / 2 ∧
      ∀ (x : Q), 0 < x → x ≤ 1 →
        posPart ((1 : Q) / (n : Q) - (1 : Q) / (2 * x)) = 0 ∧
        posPart ((1 : Q) / (n : Q) - (1 : Q) / x) = 0) ∧
    (∀ (s two_pow_s_sub_one : Q),
      (1 : Q) / 2 < s → s < 1 →
      0 < two_pow_s_sub_one → two_pow_s_sub_one < 1 →
        0 < (two_pow_s_sub_one - 1) / (s * (s - 1))) := by
  have hSupportN : ∀ (n : Nat), 2 ≤ n →
      (1 : Q) ≤ (n : Q) / 2 ∧
      ∀ (x : Q), 0 < x → x ≤ 1 →
        posPart ((1 : Q) / (n : Q) - (1 : Q) / (2 * x)) = 0 ∧
        posPart ((1 : Q) / (n : Q) - (1 : Q) / x) = 0 := by
    intro n hn
    have hnQ : (2 : Q) ≤ (n : Q) := Rat.natCast_le_natCast.mpr hn
    have hHalfGeOne : (1 : Q) ≤ (n : Q) / 2 := by
      rw [q_le_div_iff (by decide : (0 : Q) < 2), Rat.one_mul]
      exact hnQ
    refine ⟨hHalfGeOne, ?_⟩
    intro x hxPos hxLe1
    have h2xPos : 0 < 2 * x := Rat.mul_pos (by decide : (0 : Q) < 2) hxPos
    have h2xLe2 : 2 * x ≤ 2 := by
      have hm := Rat.mul_le_mul_of_nonneg_left hxLe1 (by decide : (0 : Q) ≤ 2)
      rwa [Rat.mul_one] at hm
    have h2xLeN : 2 * x ≤ (n : Q) := Rat.le_trans h2xLe2 hnQ
    have hxLeN : x ≤ (n : Q) := Rat.le_trans hxLe1 (Rat.le_trans (by decide : (1 : Q) ≤ 2) hnQ)
    have hInv2x : (1 : Q) / (n : Q) ≤ (1 : Q) / (2 * x) :=
      q_div_le_div_of_nonneg_left (by decide : (0 : Q) ≤ 1) h2xPos h2xLeN
    have hInvX : (1 : Q) / (n : Q) ≤ (1 : Q) / x :=
      q_div_le_div_of_nonneg_left (by decide : (0 : Q) ≤ 1) hxPos hxLeN
    exact ⟨posPart_eq_zero_of_nonpos (q_sub_nonpos_of_le hInv2x),
      posPart_eq_zero_of_nonpos (q_sub_nonpos_of_le hInvX)⟩
  refine ⟨?_, hSupportN, ?_⟩
  · intro p j hp hj
    have hpj : 2 ≤ p ^ j := two_le_pow_of_two_le hp hj
    exact ⟨hpj, (hSupportN (p ^ j) hpj).1⟩
  · intro s two_pow_s_sub_one hsHalf hsLt1 _hPowPos hPowLt1
    have hsPos : 0 < s := q_lt_trans (by with_unfolding_all decide : (0 : Q) < (1 : Q) / 2) hsHalf
    have hOneSubPowPos : 0 < 1 - two_pow_s_sub_one := q_sub_pos_of_lt hPowLt1
    have hOneSubSPos : 0 < 1 - s := q_sub_pos_of_lt hsLt1
    have hDenNegPos : 0 < s * (1 - s) := Rat.mul_pos hsPos hOneSubSPos
    have hNumNeg : -(two_pow_s_sub_one - 1) = 1 - two_pow_s_sub_one := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
    have hDenNeg : -(s * (s - 1)) = s * (1 - s) := by
      rw [← Rat.mul_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        Rat.add_comm, ← Rat.sub_eq_add_neg]
    have hDenNe : s * (s - 1) ≠ 0 := by
      intro h0
      rw [h0, Rat.neg_zero] at hDenNeg
      exact (Rat.ne_of_gt hDenNegPos) hDenNeg.symm
    rw [← q_neg_div_neg (two_pow_s_sub_one - 1) (s * (s - 1)) hDenNe, hNumNeg, hDenNeg]
    exact q_div_pos hOneSubPowPos hDenNegPos

/-- Sharpness witness at `n = 2` (`p = 2, j = 1`, active when `M = 1` or `M = 2`):
at `x = 1` the `2x` weight still vanishes (`n / 2 = 1`), whereas at `x = 3 / 2 > 1` it is `1 / 6 > 0`. -/
theorem dyadic_kernel_support_sharp_at_two :
    smoothingWeight (2 * 1) 2 = 0 ∧
    smoothingWeight (2 * ((3 : Q) / 2)) 2 = (1 : Q) / 6 := by
  with_unfolding_all decide

/-! ## 5. Global `IsPolar` Simple-Pole Residue Algebra and Zero Exclusion (F06 / IC-3) -/

/-- Formal derivative of `(w - a) ^ m` with respect to `w`. -/
def powDerivW (w a : Q) : Nat → Q
  | 0 => 0
  | m + 1 => ((m + 1 : Nat) : Q) * (w - a) ^ m

/-- Evaluation of `(F'/F)(2z)` where `F(w) = (w - 2ρ)^m * g(w)` (`g(2ρ) = gVal ≠ 0`),
demonstrating how the squared-character logarithmic derivative `(E'_{χ²}/E_{χ²})(2z)` behaves
around a zero of arbitrary multiplicity `m : Nat` (including `m ≥ 2` on `0 < Re ρ ≤ 1/2`). -/
def scaledLogDerivTwoS (m : Nat) (z rho gVal gDerivVal : Q) : Q :=
  (powDerivW (2 * z) (2 * rho) m * gVal + (2 * z - 2 * rho) ^ m * gDerivVal) /
    ((2 * z - 2 * rho) ^ m * gVal)

theorem q_mul_div_assoc (a b c : Q) : a * (b / c) = (a * b) / c := by
  rw [Rat.div_def b c, Rat.div_def (a * b) c, Rat.mul_assoc]

theorem pow_ne_zero_of_ne_zero {x : Q} (hx : x ≠ 0) (m : Nat) : x ^ m ≠ 0 := by
  induction m with
  | zero =>
    rw [Rat.pow_zero]
    with_unfolding_all decide
  | succ k ih =>
    rw [Rat.pow_succ]
    intro h0
    exact hx (q_mul_eq_zero_right ih h0)

/-- Full right-half-plane (`Re ρ > 0`) simple-pole residue model `r_G(ρ)` of `Φ_G(s)` over `Q`,
matching `grh_explorer_survey_2` §2 Step 1:
- vanishes at `ρ = 1` (`isAtOne = true`),
- combines `ord_ρ E_χ - (1/2) * ord_{2ρ} E_{χ²} + (1/2) * 1_{χ²=1 ∧ ρ=1/2}` across `χ mod M`. -/
def dyadicMeanResidue
    (phiM : Nat) (K_rho reRho : Q) (isAtOne : Bool)
    (ordE ordE2 : Fin phiM → Nat) (isRealChar : Fin phiM → Bool) : Q :=
  if isAtOne then 0
  else
    (K_rho / (phiM : Q)) *
      finSum (fun χ : Fin phiM =>
        (ordE χ : Q) - ((ordE2 χ : Q) / 2) +
          (if isRealChar χ && decide (reRho = (1 : Q) / 2) then (1 : Q) / 2 else 0))

/-- F06 / IC-3 (`isPolar_dyadicMean_residue_order`):
(a) Simple-pole order (`≤ 1`) and exact residue `(m : Q) / 2` for `(E'_{χ²}/E_{χ²})(2z)` at a
    zero of arbitrary multiplicity `m : Nat` (including `m ≥ 2` on `0 < Re ρ ≤ 1/2`), plus
    residue `1 / 2` for `1 / (2z - 1)` at `z → 1/2` (resolving `auxiliary-primes.md` line 45 so
    upstream global `PolarLandau.IsPolar` applies on `Re s > 0`).
(b) Exact pole cancellation at `s = 1` (`K_one / phiM - K_one / phiM = 0` and Laurent difference
    `K_one / (phiM * (s - 1)) - (K_one + (s - 1) * K_slope) / (phiM * (s - 1)) = -K_slope / phiM`).
(c) On `{Re ρ > 1/2, ρ ≠ 1}` where `∀ χ, ord_{2ρ} E_{χ²} = 0`, `dyadicMeanResidue` equals
    `(K_rho / phiM) * ∑ χ, ord_ρ E_χ`, which is `≥ 0` whenever `0 < K_rho` and `0 < phiM`.
(d) Under Landau residue vanishing `r_G = 0` with `K_rho ≠ 0` and `0 < phiM`, every character's
    untwisted zero multiplicity satisfies `ord_ρ E_χ = 0` (`ZeroFreeTwist`-free deduction). -/
theorem isPolar_dyadicMean_residue_order :
    (∀ (m : Nat) (z rho gVal gDerivVal : Q),
      z ≠ rho → gVal ≠ 0 →
        (z - rho) * scaledLogDerivTwoS m z rho gVal gDerivVal =
          (m : Q) / 2 + (z - rho) * (gDerivVal / gVal)) ∧
    (∀ (z : Q), z ≠ (1 : Q) / 2 →
      (z - (1 : Q) / 2) * ((1 : Q) / (2 * z - 1)) = (1 : Q) / 2) ∧
    (∀ (phiM : Nat) (K_one K_slope s : Q),
      0 < phiM → s ≠ 1 →
        K_one / (phiM : Q) - K_one / (phiM : Q) = 0 ∧
        K_one / ((phiM : Q) * (s - 1)) -
            (K_one + (s - 1) * K_slope) / ((phiM : Q) * (s - 1)) =
          -K_slope / (phiM : Q)) ∧
    (∀ (phiM : Nat) (K_rho reRho : Q) (ordE ordE2 : Fin phiM → Nat)
        (isRealChar : Fin phiM → Bool),
      (1 : Q) / 2 < reRho →
      (∀ χ : Fin phiM, ordE2 χ = 0) →
        dyadicMeanResidue phiM K_rho reRho false ordE ordE2 isRealChar =
          (K_rho / (phiM : Q)) * finSum (fun χ : Fin phiM => (ordE χ : Q)) ∧
        (0 < phiM → 0 < K_rho →
          0 ≤ dyadicMeanResidue phiM K_rho reRho false ordE ordE2 isRealChar) ∧
        (0 < phiM → K_rho ≠ 0 →
          dyadicMeanResidue phiM K_rho reRho false ordE ordE2 isRealChar = 0 →
          ∀ χ : Fin phiM, ordE χ = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m z rho gVal gDerivVal hzNe hgNe
    have hSubNe : z - rho ≠ 0 := by
      intro h0
      apply hzNe
      calc z = (z - rho) + rho := Rat.sub_add_cancel.symm
        _ = 0 + rho := by rw [h0]
        _ = rho := q_zero_add rho
    have hTwoDiff : 2 * z - 2 * rho = 2 * (z - rho) := (q_mul_sub 2 z rho).symm
    have hTwoSubNe : 2 * z - 2 * rho ≠ 0 := by
      rw [hTwoDiff]
      intro h0
      exact hSubNe (q_mul_eq_zero_right (by decide : (2 : Q) ≠ 0) h0)
    cases m with
    | zero =>
      unfold scaledLogDerivTwoS powDerivW
      simp only [Rat.zero_mul, q_zero_add, Rat.pow_zero, Rat.one_mul]
      have hZeroDiv : ((0 : Nat) : Q) / 2 = 0 := by with_unfolding_all decide
      rw [hZeroDiv, q_zero_add]
    | succ k =>
      unfold scaledLogDerivTwoS powDerivW
      let wDiff : Q := 2 * z - 2 * rho
      have hwSuccNe : wDiff ^ (k + 1) ≠ 0 := pow_ne_zero_of_ne_zero hTwoSubNe (k + 1)
      have hDenNe : wDiff ^ (k + 1) * gVal ≠ 0 := by
        intro h0
        exact hgNe (q_mul_eq_zero_right hwSuccNe h0)
      rw [q_mul_div_assoc]
      apply q_div_eq_of_mul_eq hDenNe
      rw [Rat.add_mul, Rat.pow_succ wDiff k]
      have hTerm1 :
          (((k + 1 : Nat) : Q) / 2) * ((wDiff ^ k * wDiff) * gVal) =
          (z - rho) * (((k + 1 : Nat) : Q) * wDiff ^ k * gVal) := by
        have hw2 : wDiff ^ k * wDiff = (2 * (z - rho)) * wDiff ^ k := by
          calc wDiff ^ k * wDiff = wDiff * wDiff ^ k := Rat.mul_comm _ _
            _ = (2 * (z - rho)) * wDiff ^ k := by
              dsimp only [wDiff]
              rw [hTwoDiff]
        rw [hw2]
        calc (((k + 1 : Nat) : Q) / 2) * (((2 * (z - rho)) * wDiff ^ k) * gVal)
            = ((((k + 1 : Nat) : Q) / 2) * 2) * ((z - rho) * (wDiff ^ k * gVal)) := by
              simp only [Rat.mul_assoc]
          _ = ((k + 1 : Nat) : Q) * ((z - rho) * (wDiff ^ k * gVal)) := by
              rw [Rat.div_mul_cancel (by decide : (2 : Q) ≠ 0)]
          _ = (z - rho) * (((k + 1 : Nat) : Q) * wDiff ^ k * gVal) := by
              rw [← Rat.mul_assoc ((k + 1 : Nat) : Q) (z - rho) _,
                Rat.mul_comm ((k + 1 : Nat) : Q) (z - rho),
                Rat.mul_assoc (z - rho) ((k + 1 : Nat) : Q) _,
                ← Rat.mul_assoc ((k + 1 : Nat) : Q) (wDiff ^ k) gVal]
      have hTerm2 :
          ((z - rho) * (gDerivVal / gVal)) * ((wDiff ^ k * wDiff) * gVal) =
          (z - rho) * ((wDiff ^ k * wDiff) * gDerivVal) := by
        calc ((z - rho) * (gDerivVal / gVal)) * ((wDiff ^ k * wDiff) * gVal)
            = (z - rho) * ((gDerivVal / gVal) * (gVal * (wDiff ^ k * wDiff))) := by
              rw [Rat.mul_comm (wDiff ^ k * wDiff) gVal]
              simp only [Rat.mul_assoc]
          _ = (z - rho) * (((gDerivVal / gVal) * gVal) * (wDiff ^ k * wDiff)) := by
              rw [← Rat.mul_assoc (gDerivVal / gVal) gVal _]
          _ = (z - rho) * (gDerivVal * (wDiff ^ k * wDiff)) := by
              rw [Rat.div_mul_cancel hgNe]
          _ = (z - rho) * ((wDiff ^ k * wDiff) * gDerivVal) := by
              rw [Rat.mul_comm gDerivVal (wDiff ^ k * wDiff)]
      rw [hTerm1, hTerm2, ← Rat.mul_add]
  · intro z hzNe
    have hSubNe : z - (1 : Q) / 2 ≠ 0 := by
      intro h0
      apply hzNe
      calc z = (z - (1 : Q) / 2) + (1 : Q) / 2 := Rat.sub_add_cancel.symm
        _ = 0 + (1 : Q) / 2 := by rw [h0]
        _ = (1 : Q) / 2 := q_zero_add _
    have hTwoZ : 2 * z - 1 = 2 * (z - (1 : Q) / 2) := by
      rw [q_mul_sub]
      have hTwoHalf : (2 : Q) * ((1 : Q) / 2) = 1 := by with_unfolding_all decide
      rw [hTwoHalf]
    have hDenNe : 2 * z - 1 ≠ 0 := by
      rw [hTwoZ]
      intro h0
      exact hSubNe (q_mul_eq_zero_right (by decide : (2 : Q) ≠ 0) h0)
    rw [q_mul_div_assoc, Rat.mul_one]
    apply q_div_eq_of_mul_eq hDenNe
    rw [hTwoZ, ← Rat.mul_assoc]
    have hHalfTwo : ((1 : Q) / 2) * 2 = 1 := by with_unfolding_all decide
    rw [hHalfTwo, Rat.one_mul]
  · intro phiM K_one K_slope s hPhi hsNe
    have hCancel : K_one / (phiM : Q) - K_one / (phiM : Q) = 0 := by
      rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    refine ⟨hCancel, ?_⟩
    have hPhiNe : (phiM : Q) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hPhi)
    have hsSubNe : s - 1 ≠ 0 := by
      intro h0
      apply hsNe
      calc s = (s - 1) + 1 := Rat.sub_add_cancel.symm
        _ = 0 + 1 := by rw [h0]
        _ = 1 := q_zero_add 1
    have hDenNe : (phiM : Q) * (s - 1) ≠ 0 := by
      intro h0
      exact hsSubNe (q_mul_eq_zero_right hPhiNe h0)
    have hDiffNum :
        K_one / ((phiM : Q) * (s - 1)) -
            (K_one + (s - 1) * K_slope) / ((phiM : Q) * (s - 1)) =
          (-(s - 1) * K_slope) / ((phiM : Q) * (s - 1)) := by
      rw [Rat.div_def, Rat.div_def, ← q_sub_mul, ← Rat.div_def]
      congr 1
      rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel,
        q_zero_add, Rat.neg_mul]
    rw [hDiffNum]
    apply q_div_eq_of_mul_eq hDenNe
    calc (-K_slope / (phiM : Q)) * ((phiM : Q) * (s - 1))
        = ((-K_slope / (phiM : Q)) * (phiM : Q)) * (s - 1) := (Rat.mul_assoc _ _ _).symm
      _ = (-K_slope) * (s - 1) := by rw [Rat.div_mul_cancel hPhiNe]
      _ = -(s - 1) * K_slope := by
          rw [Rat.neg_mul, Rat.neg_mul, Rat.mul_comm K_slope (s - 1)]
  · intro phiM K_rho reRho ordE ordE2 isRealChar hGtHalf hOrd2Zero
    have hNeHalf : reRho ≠ (1 : Q) / 2 := (Rat.ne_of_gt hGtHalf)
    have hSimp :
        dyadicMeanResidue phiM K_rho reRho false ordE ordE2 isRealChar =
          (K_rho / (phiM : Q)) * finSum (fun χ : Fin phiM => (ordE χ : Q)) := by
      unfold dyadicMeanResidue
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply finSum_congr
      intro χ
      have hDecFalse : decide (reRho = (1 : Q) / 2) = false :=
        decide_eq_false hNeHalf
      rw [hOrd2Zero χ, hDecFalse, Bool.and_false]
      have hZeroHalf : ((0 : Nat) : Q) / 2 = 0 := by with_unfolding_all decide
      rw [hZeroHalf, Rat.sub_eq_add_neg, Rat.neg_zero, q_add_zero]
      simp [q_add_zero]
    refine ⟨hSimp, ?_, ?_⟩
    · intro hPhi hKPos
      rw [hSimp]
      exact Rat.mul_nonneg
        (q_div_nonneg (Rat.le_of_lt hKPos) (Rat.natCast_pos.mpr hPhi))
        (finSum_nonneg (fun _ => Rat.natCast_nonneg))
    · intro hPhi hKNe hResZero
      rw [hSimp] at hResZero
      have hPhiNe : (phiM : Q) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hPhi)
      have hCoeffNe : K_rho / (phiM : Q) ≠ 0 := q_div_ne_zero hKNe hPhiNe
      have hSumZero : finSum (fun χ : Fin phiM => (ordE χ : Q)) = 0 :=
        q_mul_eq_zero_right hCoeffNe hResZero
      exact (finSum_natCast_eq_zero_iff ordE).mp hSumZero

/-- Derived kernel and residue on `DyadicMeanSpec`, plus conditional zero-freeness deduction. -/
def DyadicMeanSpec.kernelVal (S : DyadicMeanSpec) : Q :=
  dyadicKernel S.reRho S.two_pow_reRho_sub_one

def DyadicMeanSpec.residueAtRho (S : DyadicMeanSpec) : Q :=
  dyadicMeanResidue S.phiM S.kernelVal S.reRho false S.untwistedOrd S.sqDoubleOrd S.isRealChar

theorem DyadicMeanSpec.kernelVal_pos (S : DyadicMeanSpec) :
    0 < S.kernelVal :=
  dyadic_kernel_support_ge_one.2.2 S.reRho S.two_pow_reRho_sub_one
    (q_lt_trans S.half_lt_beta S.beta_lt_reRho) S.reRho_lt_one S.two_pow_pos S.two_pow_lt_one

theorem DyadicMeanSpec.untwistedOrd_eq_zero_of_residue_zero
    (S : DyadicMeanSpec) (hLandau : S.residueAtRho = 0) :
    ∀ χ : Fin S.phiM, S.untwistedOrd χ = 0 :=
  (isPolar_dyadicMean_residue_order.2.2.2 S.phiM S.kernelVal S.reRho S.untwistedOrd S.sqDoubleOrd
    S.isRealChar (q_lt_trans S.half_lt_beta S.beta_lt_reRho)
    S.sqDoubleOrd_zero_on_right_half).2.2 S.phiM_pos (Rat.ne_of_gt S.kernelVal_pos) hLandau

/-! ## 6. Obstruction 1: Off-Line Zero Violates `DyadicMeanBound` (F07 / IC-3) -/

/-- F07 / IC-3 (`offline_zero_violates_dyadicMeanBound`):
If some character `χ0 : Fin phiM` has `1 ≤ ordE χ0` at an off-line zero `ρ0` where `0 < K_rho0`
and `0 < phiM`, then `K_rho0 / phiM ≤ r_G`, `0 < r_G`, and for every scale-growth witness
`growth > phiM / K_rho0` (representing `x^{ρ0 - β} > 1 / r_G`), `1 < r_G * growth`
(refuting `G(M, x) ≤ x^{β - 1}` and witnessing equivalence between `DyadicMeanBound` and
strip zero-freeness under `IsPolar`). -/
theorem offline_zero_violates_dyadicMeanBound
    (phiM : Nat) (hPhi : 0 < phiM)
    (K_rho0 : Q) (hK : 0 < K_rho0)
    (ordE : Fin phiM → Nat)
    (χ0 : Fin phiM) (hOrd : 1 ≤ ordE χ0) :
    let r_G : Q := (K_rho0 / (phiM : Q)) * finSum (fun χ : Fin phiM => (ordE χ : Q))
    K_rho0 / (phiM : Q) ≤ r_G ∧
      0 < r_G ∧
      ∀ growth : Q, (phiM : Q) / K_rho0 < growth →
        1 < r_G * growth ∧
        ∀ xPowBetaSubOne : Q, 0 < xPowBetaSubOne →
          xPowBetaSubOne < r_G * (growth * xPowBetaSubOne) := by
  dsimp only
  let r_G : Q := (K_rho0 / (phiM : Q)) * finSum (fun χ : Fin phiM => (ordE χ : Q))
  have hPhiQPos : (0 : Q) < (phiM : Q) := Rat.natCast_pos.mpr hPhi
  have hPhiNe : (phiM : Q) ≠ 0 := Rat.ne_of_gt hPhiQPos
  have hKNe : K_rho0 ≠ 0 := Rat.ne_of_gt hK
  have hRatioPos : 0 < K_rho0 / (phiM : Q) := q_div_pos hK hPhiQPos
  have hOneLeOrd : (1 : Q) ≤ (ordE χ0 : Q) := Rat.natCast_le_natCast.mpr hOrd
  have hOrdLeSum : (ordE χ0 : Q) ≤ finSum (fun χ : Fin phiM => (ordE χ : Q)) :=
    finSum_ge_at (fun χ => (ordE χ : Q)) (fun _ => Rat.natCast_nonneg) χ0
  have hOneLeSum : (1 : Q) ≤ finSum (fun χ : Fin phiM => (ordE χ : Q)) :=
    Rat.le_trans hOneLeOrd hOrdLeSum
  have hRatioLeRG : K_rho0 / (phiM : Q) ≤ r_G := by
    have hm := Rat.mul_le_mul_of_nonneg_left hOneLeSum (Rat.le_of_lt hRatioPos)
    rwa [Rat.mul_one] at hm
  have hRGPos : 0 < r_G := q_lt_of_lt_of_le hRatioPos hRatioLeRG
  refine ⟨hRatioLeRG, hRGPos, ?_⟩
  intro growth hGrowth
  have hInvPos : 0 < (phiM : Q) / K_rho0 := q_div_pos hPhiQPos hK
  have hGrowthPos : 0 < growth := q_lt_trans hInvPos hGrowth
  have hStrict1 : (K_rho0 / (phiM : Q)) * ((phiM : Q) / K_rho0) <
      (K_rho0 / (phiM : Q)) * growth :=
    Rat.mul_lt_mul_of_pos_left hGrowth hRatioPos
  have hProdOne : (K_rho0 / (phiM : Q)) * ((phiM : Q) / K_rho0) = 1 := by
    calc (K_rho0 / (phiM : Q)) * ((phiM : Q) / K_rho0)
        = (((K_rho0 / (phiM : Q)) * (phiM : Q)) / K_rho0) := by
          rw [Rat.div_def ((phiM : Q)) K_rho0, ← Rat.mul_assoc, ← Rat.div_def]
      _ = K_rho0 / K_rho0 := by rw [Rat.div_mul_cancel hPhiNe]
      _ = 1 := q_div_eq_of_mul_eq hKNe (Rat.one_mul K_rho0)
  rw [hProdOne] at hStrict1
  have hStep2 : (K_rho0 / (phiM : Q)) * growth ≤ r_G * growth :=
    Rat.mul_le_mul_of_nonneg_right hRatioLeRG (Rat.le_of_lt hGrowthPos)
  have hGtOne : 1 < r_G * growth := q_lt_of_lt_of_le hStrict1 hStep2
  refine ⟨hGtOne, ?_⟩
  intro xPowBetaSubOne hxPos
  have hm := Rat.mul_lt_mul_of_pos_right hGtOne hxPos
  rwa [Rat.one_mul, Rat.mul_assoc] at hm

/-- Exact equivalence between `r_G = 0` and `∀ χ, ord_ρ E_χ = 0` when `0 < phiM` and `0 < K_rho`. -/
theorem strip_zero_free_iff_residue_zero
    (phiM : Nat) (hPhi : 0 < phiM)
    (K_rho : Q) (hK : 0 < K_rho)
    (ordE : Fin phiM → Nat) :
    (∀ χ : Fin phiM, ordE χ = 0) ↔
      (K_rho / (phiM : Q)) * finSum (fun χ : Fin phiM => (ordE χ : Q)) = 0 := by
  constructor
  · intro hAll
    rw [(finSum_natCast_eq_zero_iff ordE).mpr hAll, Rat.mul_zero]
  · intro hZero
    have hCoeffNe : K_rho / (phiM : Q) ≠ 0 :=
      q_div_ne_zero (Rat.ne_of_gt hK) (Rat.ne_of_gt (Rat.natCast_pos.mpr hPhi))
    exact (finSum_natCast_eq_zero_iff ordE).mp (q_mul_eq_zero_right hCoeffNe hZero)

/-! ## 7. Obstruction 2: Conductor-Dividing-`M` Collapse and Shimura-Taniyama Slopes (F08 / IC-3) -/

theorem mult_int_char_pow
    (χ_K : Nat → Int) (hOne : χ_K 1 = 1) (hMul : ∀ a b : Nat, χ_K (a * b) = χ_K a * χ_K b)
    (p j : Nat) : χ_K (p ^ j) = intPow (χ_K p) j := by
  induction j with
  | zero => exact hOne
  | succ m ih =>
    rw [Nat.pow_succ, hMul, ih, intPow]

/-- F08 / IC-3 (`conductor_dvd_modulus_kills_localAsk`):
For any `M ≥ 1` and any `M`-periodic multiplicative quadratic character `χ_K : Nat → Int`
(`χ_K 1 = 1`, `χ_K (a * b) = χ_K a * χ_K b`, `χ_K p = 1 ∨ χ_K p = -1`), every prime `p` and
odd exponent `j = 2 * k + 1` with `(p ^ (2 * k + 1)) % M = 1 % M` forces `χ_K p = 1`,
`1 - χ_K p = 0`, and `(((1 - χ_K p : Int) : Q) / 2) * w = 0` (`localAsk = 0` identically). -/
theorem conductor_dvd_modulus_kills_localAsk
    (M : Nat) (_hM : 1 ≤ M)
    (χ_K : Nat → Int)
    (hPer : ∀ a b : Nat, a % M = b % M → χ_K a = χ_K b)
    (hOne : χ_K 1 = 1)
    (hMul : ∀ a b : Nat, χ_K (a * b) = χ_K a * χ_K b)
    (p k : Nat)
    (hQuad : χ_K p = 1 ∨ χ_K p = -1)
    (hCongr : (p ^ (2 * k + 1)) % M = 1 % M) :
    χ_K p = 1 ∧
      1 - χ_K p = 0 ∧
      ∀ localWeight : Q, (((1 - χ_K p : Int) : Q) / 2) * localWeight = 0 := by
  have hPowOne : χ_K (p ^ (2 * k + 1)) = 1 := by
    rw [hPer (p ^ (2 * k + 1)) 1 hCongr, hOne]
  have hPowEval : χ_K (p ^ (2 * k + 1)) = intPow (χ_K p) (2 * k + 1) :=
    mult_int_char_pow χ_K hOne hMul p (2 * k + 1)
  have hChiOne : χ_K p = 1 := by
    rcases hQuad with hp1 | hpNeg1
    · exact hp1
    · rw [hpNeg1, intPow_neg_one_odd k] at hPowEval
      rw [hPowOne] at hPowEval
      exact False.elim ((by decide : (1 : Int) ≠ -1) hPowEval)
  have hSubZero : 1 - χ_K p = 0 := by
    rw [hChiOne]
    decide
  refine ⟨hChiOne, hSubZero, ?_⟩
  intro localWeight
  rw [hSubZero]
  have hZeroMul : (((0 : Int) : Q) / 2) * localWeight = 0 := by
    have h0 : ((0 : Int) : Q) / 2 = 0 := by with_unfolding_all decide
    rw [h0, Rat.zero_mul]
  exact hZeroMul

/-- Shimura-Taniyama rational Frobenius slope `card (D_v ∩ Phi) / card D_v` for a CM type `Phi`
and decomposition subgroup `D_v` inside a finite abelian Galois group `Fin gOrder`. -/
def shimuraTaniyamaSlope {gOrder : Nat} (Phi D_v : Fin gOrder → Bool) : Q :=
  (finCard (finInter D_v Phi) : Q) / (finCard D_v : Q)

/-- F08 / IC-3 (`shimura_taniyama_ordinary_of_split`):
For any finite Galois group `Fin gOrder` (`0 < gOrder`), CM type `Phi`, and decomposition
subgroup `D_v`:
1. Complete splitting `finCard D_v = 1` (occurring at every `p ≡ 1 (mod M)` when `F ⊆ Q(ζ_M)`)
   forces ordinary reduction: `(slope = 0 ∨ slope = 1) ∧ slope ≠ 1 / 2`.
2. Attaining supersingular height-2 slope `slope = 1 / 2` requires `2 ≤ finCard D_v`
   (a non-split prime requiring ramification outside `M`). -/
theorem shimura_taniyama_ordinary_of_split
    (gOrder : Nat) (_hg : 0 < gOrder)
    (Phi D_v : Fin gOrder → Bool) :
    (finCard D_v = 1 →
      (shimuraTaniyamaSlope Phi D_v = 0 ∨ shimuraTaniyamaSlope Phi D_v = 1) ∧
        shimuraTaniyamaSlope Phi D_v ≠ (1 : Q) / 2) ∧
    (shimuraTaniyamaSlope Phi D_v = (1 : Q) / 2 → 2 ≤ finCard D_v) := by
  have hCard1 :
      finCard D_v = 1 →
        (shimuraTaniyamaSlope Phi D_v = 0 ∨ shimuraTaniyamaSlope Phi D_v = 1) ∧
          shimuraTaniyamaSlope Phi D_v ≠ (1 : Q) / 2 := by
    intro hOne
    have hInterLe : finCard (finInter D_v Phi) ≤ 1 := by
      rw [← hOne]
      exact finCard_inter_le_left D_v Phi
    unfold shimuraTaniyamaSlope
    rw [hOne]
    have hCases : finCard (finInter D_v Phi) = 0 ∨ finCard (finInter D_v Phi) = 1 := by omega
    rcases hCases with h0 | h1
    · rw [h0]
      have hVal0 : ((0 : Nat) : Q) / ((1 : Nat) : Q) = 0 := by with_unfolding_all decide
      rw [hVal0]
      exact ⟨Or.inl rfl, by with_unfolding_all decide⟩
    · rw [h1]
      have hVal1 : ((1 : Nat) : Q) / ((1 : Nat) : Q) = 1 := by with_unfolding_all decide
      rw [hVal1]
      exact ⟨Or.inr rfl, by with_unfolding_all decide⟩
  refine ⟨hCard1, ?_⟩
  intro hHalf
  match hDv : finCard D_v with
  | 0 =>
    have hInter0 : finCard (finInter D_v Phi) = 0 := by
      have hLe := finCard_inter_le_left D_v Phi
      omega
    unfold shimuraTaniyamaSlope at hHalf
    rw [hDv, hInter0] at hHalf
    have hZeroDiv : ((0 : Nat) : Q) / ((0 : Nat) : Q) = 0 := by with_unfolding_all decide
    rw [hZeroDiv] at hHalf
    exact False.elim ((by with_unfolding_all decide : (0 : Q) ≠ (1 : Q) / 2) hHalf)
  | 1 =>
    exact False.elim ((hCard1 hDv).2 hHalf)
  | m + 2 =>
    omega

/-- Contrast witness at `gOrder = 2` (imaginary-quadratic CM field `K = Q(√(-d))`, `d ∤ M`, at an
inert prime `p` where `D_v` has cardinality `2` and `Phi` picks `1` embedding):
`shimuraTaniyamaSlope` attains exact supersingular slope `1 / 2`. -/
theorem inert_quadratic_cm_attains_slope_half :
    let Phi : Fin 2 → Bool := fun i => i.val == 0
    let D_v : Fin 2 → Bool := fun _ => true
    finCard D_v = 2 ∧
      finCard (finInter D_v Phi) = 1 ∧
      shimuraTaniyamaSlope Phi D_v = (1 : Q) / 2 := by
  with_unfolding_all decide

/-! ## 8. Obstruction 3: Fixed-`d0` Congruence Uniformity Failure (F08 / IC-3) -/

/-- F08 / IC-3 (`fixed_cm_prime_congruence_obstruction`):
For every fixed `d0 : Nat` with `2 ≤ d0`, setting `q := d0` and `N0 := 18480 * q` yields
`¬ (N0 ∣ 2 * (d0 + 1))` (refuting uniform `Parameters.d_congr` across target moduli `q`). -/
theorem fixed_cm_prime_congruence_obstruction
    (d0 : Nat) (hd0 : 2 ≤ d0) :
    let q := d0
    let N0 := 18480 * q
    ¬ (N0 ∣ 2 * (d0 + 1)) := by
  dsimp only
  intro hDvd
  rcases hDvd with ⟨k, hk⟩
  cases k with
  | zero =>
    rw [Nat.mul_zero] at hk
    omega
  | succ m =>
    have hGe : 18480 * d0 ≤ (18480 * d0) * (m + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [← hk] at hGe
    omega

/-! ## 9. Obstruction 4: Mean-Producer Barriers (F08 / IC-3) -/

/-- Explicit rational remainder witness `signReversalR` satisfying `R(x) ≤ 1 / x` for all `x ≥ 1`
while oscillating negative at even arguments `2 * x`. -/
def signReversalR (x : Nat) : Q :=
  if x % 2 == 1 then (1 : Q) / (x : Q) else -(2 : Q)

/-- Positive decaying upper-bound function `signReversalB x = 1 / x`. -/
def signReversalB (x : Nat) : Q :=
  (1 : Q) / (x : Q)

/-- F08 / IC-3 (`dyadic_sign_reversal_counterexample`):
Explicit `R_fn : Nat → Q`, positive decaying bound `B_fn : Nat → Q`, and `x0 ≥ 1` such that
`(∀ x ≥ 1, R_fn x ≤ B_fn x) ∧ (∀ x ≥ 1, 0 < B_fn x) ∧ B_fn x0 < R_fn x0 - R_fn (2 * x0)`
(holding at `x0 = 1` and at every odd scale `x0 = 2 * k + 1`, refuting deduction of
`G(M, x) ≤ x^{β - 1}` from the one-sided `star_inequality` upper bound). -/
theorem dyadic_sign_reversal_counterexample :
    (∀ x : Nat, 1 ≤ x → signReversalR x ≤ signReversalB x) ∧
    (∀ x : Nat, 1 ≤ x → 0 < signReversalB x) ∧
    signReversalB 1 < signReversalR 1 - signReversalR (2 * 1) ∧
    (∀ k : Nat,
      signReversalB (2 * k + 1) <
        signReversalR (2 * k + 1) - signReversalR (2 * (2 * k + 1))) ∧
    (∃ (R_fn B_fn : Nat → Q) (x0 : Nat),
      1 ≤ x0 ∧
      (∀ x : Nat, 1 ≤ x → R_fn x ≤ B_fn x) ∧
      (∀ x : Nat, 1 ≤ x → 0 < B_fn x) ∧
      B_fn x0 < R_fn x0 - R_fn (2 * x0)) := by
  have hBPos : ∀ x : Nat, 1 ≤ x → 0 < signReversalB x := by
    intro x hx
    unfold signReversalB
    exact q_div_pos (by decide : (0 : Q) < 1) (Rat.natCast_pos.mpr (by omega))
  have hRLeB : ∀ x : Nat, 1 ≤ x → signReversalR x ≤ signReversalB x := by
    intro x hx
    unfold signReversalR signReversalB
    split
    · exact Rat.le_refl
    · exact Rat.le_trans (by decide : -(2 : Q) ≤ 0) (Rat.le_of_lt (hBPos x hx))
  have hOddFail : ∀ k : Nat,
      signReversalB (2 * k + 1) <
        signReversalR (2 * k + 1) - signReversalR (2 * (2 * k + 1)) := by
    intro k
    unfold signReversalR signReversalB
    have hOdd : ((2 * k + 1) % 2 == 1) = true := by
      have hm : (2 * k + 1) % 2 = 1 := by omega
      simp [hm]
    have hEven : ((2 * (2 * k + 1)) % 2 == 1) = false := by
      have hm : (2 * (2 * k + 1)) % 2 = 0 := by omega
      simp [hm]
    rw [hOdd, hEven]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hTwoPos : (0 : Q) < -( -(2 : Q) ) := by decide
    have hLtAdd :
        (1 : Q) / ((2 * k + 1 : Nat) : Q) <
          (1 : Q) / ((2 * k + 1 : Nat) : Q) - -(2 : Q) := by
      rw [Rat.sub_eq_add_neg]
      have hm := (Rat.add_lt_add_left (c := (1 : Q) / ((2 * k + 1 : Nat) : Q))).mpr hTwoPos
      rwa [q_add_zero] at hm
    exact hLtAdd
  exact ⟨hRLeB, hBPos, hOddFail 0, hOddFail, ⟨signReversalR, signReversalB, 1,
    by decide, hRLeB, hBPos, hOddFail 0⟩⟩

/-! ### Constructive Pigeonhole Principle and Zero-Sum Shortfall on `Fin p_units` -/

/-- Drop occurrences of the top element `n` and cast remaining elements of `Fin (n + 1)` to `Fin n`. -/
def dropLastFin (n : Nat) : List (Fin (n + 1)) → List (Fin n)
  | [] => []
  | x :: xs =>
      if h : x.val < n then ⟨x.val, h⟩ :: dropLastFin n xs
      else dropLastFin n xs

theorem dropLastFin_length_le (n : Nat) :
    ∀ xs : List (Fin (n + 1)), (dropLastFin n xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [dropLastFin]
    split
    · simp only [List.length]
      exact Nat.succ_le_succ (dropLastFin_length_le n xs)
    · simp only [List.length]
      exact Nat.le_succ_of_le (dropLastFin_length_le n xs)

theorem dropLastFin_length_lt_of_mem (n : Nat) :
    ∀ xs : List (Fin (n + 1)),
      (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ xs →
      (dropLastFin n xs).length < xs.length
  | [], hMem => nomatch hMem
  | x :: xs, hMem => by
    simp only [dropLastFin]
    by_cases hx : x.val < n
    · rw [dif_pos hx]
      have hNe : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ x := by
        intro hEq
        have hv : n = x.val := congrArg Fin.val hEq
        omega
      have hInTail : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ xs := by
        cases hMem with
        | head => exact False.elim (hNe rfl)
        | tail _ ht => exact ht
      simp only [List.length]
      exact Nat.succ_lt_succ (dropLastFin_length_lt_of_mem n xs hInTail)
    · rw [dif_neg hx]
      simp only [List.length]
      exact Nat.lt_succ_of_le (dropLastFin_length_le n xs)

theorem mem_dropLastFin_of_mem {n : Nat} {x : Fin (n + 1)} (hx : x.val < n) :
    ∀ xs : List (Fin (n + 1)), x ∈ xs → (⟨x.val, hx⟩ : Fin n) ∈ dropLastFin n xs
  | [], hMem => nomatch hMem
  | _ :: ys, hMem => by
    cases hMem with
    | head =>
      simp only [dropLastFin, dif_pos hx]
      exact List.Mem.head _
    | tail _ ht =>
      simp only [dropLastFin]
      split
      · exact List.Mem.tail _ (mem_dropLastFin_of_mem hx ys ht)
      · exact mem_dropLastFin_of_mem hx ys ht

def decMemList {α : Type} [DecidableEq α] (a : α) : (xs : List α) → Decidable (a ∈ xs)
  | [] => isFalse (fun h => nomatch h)
  | x :: xs =>
      if hEq : a = x then isTrue (hEq ▸ List.Mem.head xs)
      else
        match decMemList a xs with
        | isTrue hIn => isTrue (List.Mem.tail x hIn)
        | isFalse hNotIn => isFalse (fun h => by
            cases h with
            | head => exact hEq rfl
            | tail _ ht => exact hNotIn ht)

theorem list_pigeonhole_uncovered :
    ∀ {n : Nat} (xs : List (Fin n)), xs.length < n → ∃ u : Fin n, ∀ x : Fin n, x ∈ xs → x ≠ u
  | 0, _, hLt => nomatch hLt
  | n + 1, xs, hLt => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    match decMemList last xs with
    | isFalse hNotIn =>
      refine ⟨last, ?_⟩
      intro x hxIn hEq
      exact hNotIn (hEq ▸ hxIn)
    | isTrue hIn =>
      have hShrunkLt : (dropLastFin n xs).length < n := by
        have h1 := dropLastFin_length_lt_of_mem n xs hIn
        omega
      rcases list_pigeonhole_uncovered (dropLastFin n xs) hShrunkLt with ⟨u', hu'⟩
      refine ⟨⟨u'.val, Nat.lt_succ_of_lt u'.isLt⟩, ?_⟩
      intro x hxIn hEq
      have hv : x.val = u'.val := congrArg Fin.val hEq
      have hxLt : x.val < n := hv ▸ u'.isLt
      have hMem' : (⟨x.val, hxLt⟩ : Fin n) ∈ dropLastFin n xs :=
        mem_dropLastFin_of_mem hxLt xs hxIn
      have hEq' : (⟨x.val, hxLt⟩ : Fin n) = u' := Fin.ext hv
      exact hu' ⟨x.val, hxLt⟩ hMem' hEq'

/-- Enumerate `sample : Fin m → α` into a list of length `m`. -/
def finToList {α : Type} : {m : Nat} → (Fin m → α) → List α
  | 0, _ => []
  | m + 1, f => f ⟨m, Nat.lt_succ_self m⟩ :: finToList (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem finToList_length {α : Type} : ∀ {m : Nat} (f : Fin m → α), (finToList f).length = m
  | 0, _ => rfl
  | m + 1, f => by
    simp only [finToList, List.length, finToList_length]

theorem mem_finToList {α : Type} : ∀ {m : Nat} (f : Fin m → α) (i : Fin m), f i ∈ finToList f
  | 0, _, i => Fin.elim0 i
  | m + 1, f, i => by
    simp only [finToList]
    by_cases hi : i.val = m
    · have hEq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
      subst hEq
      exact List.Mem.head _
    · have hLt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hi
      have hSub := mem_finToList (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hLt⟩
      have hValEq : f ⟨i.val, Nat.lt_succ_of_lt hLt⟩ = f i := by congr 1
      rw [hValEq] at hSub
      exact List.Mem.tail _ hSub

/-- Constructive finite pigeonhole principle: any `sample : Fin m → Fin p_units` with
`m < p_units` misses at least one residue class `u : Fin p_units`. -/
theorem fin_pigeonhole_uncovered {p_units m : Nat} (hm : m < p_units)
    (sample : Fin m → Fin p_units) :
    ∃ u : Fin p_units, ∀ i : Fin m, sample i ≠ u := by
  have hLen : (finToList sample).length < p_units := by
    rw [finToList_length]
    exact hm
  rcases list_pigeonhole_uncovered (finToList sample) hLen with ⟨u, hu⟩
  exact ⟨u, fun i => hu (sample i) (mem_finToList sample i)⟩

/-- Explicit zero-sum class test function placing `+1` at `posClass` and `-1` at `negClass`. -/
def zeroSumPairFn {n : Nat} (posClass negClass : Fin n) : Fin n → Q :=
  fun v => (if v = posClass then (1 : Q) else 0) + (if v = negClass then -(1 : Q) else 0)

theorem finSum_zeroSumPairFn {n : Nat} (posClass negClass : Fin n) :
    finSum (zeroSumPairFn posClass negClass) = 0 := by
  unfold zeroSumPairFn
  rw [finSum_add, finSum_delta posClass (1 : Q), finSum_delta negClass (-(1 : Q))]
  exact Rat.add_neg_cancel 1

/-- Empirical sample average of `w : Fin p_units → Q` (`0` when `m = 0`). -/
def sampleMean {p_units m : Nat} (w : Fin p_units → Q) (sample : Fin m → Fin p_units) : Q :=
  if m == 0 then 0
  else (finSum fun i : Fin m => w (sample i)) / (m : Q)

/-- F08 / IC-3 (`threshold_cardinality_shortfall`):
Over `Fin p_units` (`2 ≤ p_units`, modeling `(Z/pZ)^×` of order `p - 1`), for every sample
`sample : Fin m → Fin p_units` of cardinality `m < p_units`:
1. There exists an uncovered unit class `u : Fin p_units` (`∀ i, sample i ≠ u`).
2. There exists an explicit zero-sum rational class test function `f : Fin p_units → Q`
   (`finSum f = 0`, `f posClass = 1`, `f u = -1`) such that whenever `0 < m`, both the sample
   sum `finSum (fun i => f (sample i))` and the sample mean `sampleMean f sample` are strictly
   positive (`≥ 1 / m > 0`), and for **all** `m < p_units` (including `m = 0`), the shifted
   reciprocity weight `w v := 1 - f v` has uniform group mean `1` across `Fin p_units` while
   its empirical sample mean is strictly `< 1` (obstructing equidistribution when
   `AdmissibleData.scale` restricts admissible primes `d` to `< p - 1`). -/
theorem threshold_cardinality_shortfall
    (p_units m : Nat) (hp : 2 ≤ p_units) (hm : m < p_units)
    (sample : Fin m → Fin p_units) :
    ∃ (u : Fin p_units) (f : Fin p_units → Q),
      (∀ i : Fin m, sample i ≠ u) ∧
      finSum f = 0 ∧
      (∃ v : Fin p_units, f v = 1) ∧
      f u = -(1 : Q) ∧
      (0 < m →
        (1 : Q) ≤ finSum (fun i : Fin m => f (sample i)) ∧
        0 < finSum (fun i : Fin m => f (sample i)) ∧
        0 < (finSum fun i : Fin m => f (sample i)) / (m : Q)) ∧
      ((finSum fun v : Fin p_units => (1 : Q) - f v) / (p_units : Q) = 1 ∧
        sampleMean (fun v => (1 : Q) - f v) sample < 1) := by
  rcases fin_pigeonhole_uncovered hm sample with ⟨u, hu⟩
  cases m with
  | zero =>
    let altClass : Fin p_units :=
      if u.val == 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hAltNeU : altClass ≠ u := by
      unfold altClass
      by_cases hu0 : u.val = 0
      · have hb : (u.val == 0) = true := by simp [hu0]
        rw [hb, if_pos rfl]
        intro hEq
        have hv : 1 = u.val := congrArg Fin.val hEq
        omega
      · have hb : (u.val == 0) = false := by simp [hu0]
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro hEq
        have hv : 0 = u.val := congrArg Fin.val hEq
        exact hu0 hv.symm
    let f : Fin p_units → Q := zeroSumPairFn altClass u
    have hfZero : finSum f = 0 := finSum_zeroSumPairFn altClass u
    have hfAlt : f altClass = 1 := by
      unfold f zeroSumPairFn
      simp [hAltNeU]
    have hfU : f u = -(1 : Q) := by
      unfold f zeroSumPairFn
      have hNeSymm : u ≠ altClass := fun hEq => hAltNeU hEq.symm
      simp [hNeSymm]
    have hUniformMean :
        (finSum fun v : Fin p_units => (1 : Q) - f v) / (p_units : Q) = 1 := by
      rw [finSum_sub, finSum_const 1, Rat.mul_one, hfZero,
        Rat.sub_eq_add_neg, Rat.neg_zero, q_add_zero]
      have hpNe : (p_units : Q) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
      exact q_div_eq_of_mul_eq hpNe (Rat.one_mul _)
    have hSampleMean0 : sampleMean (fun v => (1 : Q) - f v) sample < 1 := by
      unfold sampleMean
      simp only [beq_self_eq_true, ↓reduceIte]
      decide
    exact ⟨u, f, hu, hfZero, ⟨altClass, hfAlt⟩, hfU,
      (fun hm0 => nomatch hm0), ⟨hUniformMean, hSampleMean0⟩⟩
  | succ k =>
    let i0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    let posClass : Fin p_units := sample i0
    have hPosNeU : posClass ≠ u := hu i0
    let f : Fin p_units → Q := zeroSumPairFn posClass u
    have hfZero : finSum f = 0 := finSum_zeroSumPairFn posClass u
    have hfPos : f posClass = 1 := by
      unfold f zeroSumPairFn
      simp [hPosNeU]
    have hfU : f u = -(1 : Q) := by
      unfold f zeroSumPairFn
      have hNeSymm : u ≠ posClass := fun hEq => hPosNeU hEq.symm
      simp [hNeSymm]
    have hSampleTermNonneg : ∀ i : Fin (k + 1), 0 ≤ f (sample i) := by
      intro i
      unfold f zeroSumPairFn
      have hiNeU : sample i ≠ u := hu i
      simp only [hiNeU, ↓reduceIte, q_add_zero]
      split
      · decide
      · exact Rat.le_refl
    have hSampleGeOne : (1 : Q) ≤ finSum (fun i : Fin (k + 1) => f (sample i)) := by
      have hGeAt := finSum_ge_at (fun i : Fin (k + 1) => f (sample i)) hSampleTermNonneg i0
      change f posClass ≤ finSum (fun i : Fin (k + 1) => f (sample i)) at hGeAt
      rwa [hfPos] at hGeAt
    have hSamplePos : 0 < finSum (fun i : Fin (k + 1) => f (sample i)) :=
      q_lt_of_lt_of_le (by decide : (0 : Q) < 1) hSampleGeOne
    have hmQPos : (0 : Q) < ((k + 1 : Nat) : Q) := Rat.natCast_pos.mpr (Nat.zero_lt_succ k)
    have hmQNe : ((k + 1 : Nat) : Q) ≠ 0 := Rat.ne_of_gt hmQPos
    have hMeanPos : 0 < (finSum fun i : Fin (k + 1) => f (sample i)) / ((k + 1 : Nat) : Q) :=
      q_div_pos hSamplePos hmQPos
    have hUniformMean :
        (finSum fun v : Fin p_units => (1 : Q) - f v) / (p_units : Q) = 1 := by
      rw [finSum_sub, finSum_const 1, Rat.mul_one, hfZero,
        Rat.sub_eq_add_neg, Rat.neg_zero, q_add_zero]
      have hpNe : (p_units : Q) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
      exact q_div_eq_of_mul_eq hpNe (Rat.one_mul _)
    have hSampleMeanLt1 : sampleMean (fun v => (1 : Q) - f v) sample < 1 := by
      unfold sampleMean
      have hmFalse : ((k + 1) == 0) = false := by simp
      rw [hmFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [finSum_sub, finSum_const 1, Rat.mul_one]
      have hSplit :
          (((k + 1 : Nat) : Q) - finSum (fun i : Fin (k + 1) => f (sample i))) /
            ((k + 1 : Nat) : Q) =
          1 - (finSum fun i : Fin (k + 1) => f (sample i)) / ((k + 1 : Nat) : Q) := by
        apply q_div_eq_of_mul_eq hmQNe
        rw [q_sub_mul, Rat.one_mul, Rat.div_mul_cancel hmQNe]
      rw [hSplit, Rat.sub_eq_add_neg]
      have hNegLt : -((finSum fun i : Fin (k + 1) => f (sample i)) / ((k + 1 : Nat) : Q)) < 0 := by
        have hm1 := (Rat.add_lt_add_right
          (c := -((finSum fun i : Fin (k + 1) => f (sample i)) / ((k + 1 : Nat) : Q)))).mpr hMeanPos
        rwa [q_zero_add, Rat.add_neg_cancel] at hm1
      have hm2 := (Rat.add_lt_add_left (c := (1 : Q))).mpr hNegLt
      rwa [q_add_zero] at hm2
    exact ⟨u, f, hu, hfZero, ⟨posClass, hfPos⟩, hfU,
      (fun _ => ⟨hSampleGeOne, hSamplePos, hMeanPos⟩), ⟨hUniformMean, hSampleMeanLt1⟩⟩

/-- F08 / IC-3 (`finite_twist_average_negative_pole`):
For any finite auxiliary-prime count `R_count ≥ 1` and twist zero multiplicities
`twistOrd : Fin R_count → Nat` with `untwistedOrd = 0`:
1. Whenever some twist has `1 ≤ twistOrd r0`, the finite-average residue factor satisfies
   `(untwistedOrd : Q) - (finNatSum twistOrd : Q) / (R_count : Q) < 0`
   (producing a negative real pole that blocks `IsPolar.landau`).
2. Nonnegativity `0 ≤ (untwistedOrd : Q) - (finNatSum twistOrd : Q) / (R_count : Q)` holds
   if and only if `∀ r : Fin R_count, twistOrd r = 0` (recovering the `ZeroFreeTwist` requirement). -/
theorem finite_twist_average_negative_pole
    (R_count : Nat) (hR : 1 ≤ R_count)
    (untwistedOrd : Nat) (hUntwisted : untwistedOrd = 0)
    (twistOrd : Fin R_count → Nat) :
    ((∃ r0 : Fin R_count, 1 ≤ twistOrd r0) →
      (untwistedOrd : Q) - (finNatSum twistOrd : Q) / (R_count : Q) < 0) ∧
    (0 ≤ (untwistedOrd : Q) - (finNatSum twistOrd : Q) / (R_count : Q) ↔
      ∀ r : Fin R_count, twistOrd r = 0) := by
  subst hUntwisted
  have hRQPos : (0 : Q) < (R_count : Q) := Rat.natCast_pos.mpr (by omega)
  have hRQNe : (R_count : Q) ≠ 0 := Rat.ne_of_gt hRQPos
  have hZeroSub : ∀ z : Q, ((0 : Nat) : Q) - z = -z := by
    intro z
    rw [Rat.sub_eq_add_neg]
    exact q_zero_add (-z)
  refine ⟨?_, ?_⟩
  · intro ⟨r0, hr0⟩
    have hGe : 1 ≤ finNatSum twistOrd :=
      Nat.le_trans hr0 (finNatSum_ge_at twistOrd r0)
    have hSumPos : (0 : Q) < (finNatSum twistOrd : Q) :=
      Rat.natCast_pos.mpr (by omega)
    have hDivPos : 0 < (finNatSum twistOrd : Q) / (R_count : Q) :=
      q_div_pos hSumPos hRQPos
    rw [hZeroSub]
    have hm := (Rat.add_lt_add_right
      (c := -((finNatSum twistOrd : Q) / (R_count : Q)))).mpr hDivPos
    rwa [q_zero_add, Rat.add_neg_cancel] at hm
  · constructor
    · intro hNonneg r
      by_cases hr : twistOrd r = 0
      · exact hr
      · have hrPos : 1 ≤ twistOrd r := by omega
        have hGe : 1 ≤ finNatSum twistOrd :=
          Nat.le_trans hrPos (finNatSum_ge_at twistOrd r)
        have hDivPos : 0 < (finNatSum twistOrd : Q) / (R_count : Q) :=
          q_div_pos (Rat.natCast_pos.mpr (by omega)) hRQPos
        rw [hZeroSub] at hNonneg
        have hm := (Rat.add_le_add_right
          (c := (finNatSum twistOrd : Q) / (R_count : Q))).mpr hNonneg
        rw [q_zero_add, Rat.neg_add_cancel] at hm
        exact False.elim (Rat.not_le.mpr hDivPos hm)
    · intro hAllZero
      rw [finNatSum_cast_eq_finSum, (finSum_natCast_eq_zero_iff twistOrd).mpr hAllZero]
      have h0 : (0 : Q) / (R_count : Q) = 0 := q_div_eq_of_mul_eq hRQNe (Rat.zero_mul _)
      rw [h0, hZeroSub, Rat.neg_zero]
      exact Rat.le_refl

#print axioms conditional_vs_cm_terms_distinct
#print axioms odd_power_parity_filter
#print axioms mod24_parity_orthogonality_examples
#print axioms dyadic_kernel_support_ge_one
#print axioms dyadic_kernel_support_sharp_at_two
#print axioms isPolar_dyadicMean_residue_order
#print axioms DyadicMeanSpec.kernelVal_pos
#print axioms DyadicMeanSpec.untwistedOrd_eq_zero_of_residue_zero
#print axioms offline_zero_violates_dyadicMeanBound
#print axioms strip_zero_free_iff_residue_zero
#print axioms conductor_dvd_modulus_kills_localAsk
#print axioms shimura_taniyama_ordinary_of_split
#print axioms inert_quadratic_cm_attains_slope_half
#print axioms fixed_cm_prime_congruence_obstruction
#print axioms dyadic_sign_reversal_counterexample
#print axioms threshold_cardinality_shortfall
#print axioms finite_twist_average_negative_pole

end GRH.CongruenceProgression
