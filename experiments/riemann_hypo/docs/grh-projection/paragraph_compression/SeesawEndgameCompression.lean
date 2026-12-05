import Init

set_option autoImplicit false

namespace GRH.SeesawEndgame

/-!
# CM Seesaw Endgame Positivity and Full-Rank Obstructions

Core Lean 4.33.0 formalization (`import Init` only) for Target 1 of the Dirichlet-GRH
compression study on `grh-compact`:
1. Exact rational representation of `AdmissibleData` terms (`Terms`, `supplies_terms`,
   `holds_on`), `nominalWeight`, `w0`, `jetSize`, `primeSum`, `dirCost`, and `mainHeight`.
2. Truncation of `primeSum` above `x1` and identical vanishing on non-thick places.
3. Constructive dyadic harmonic bound `harmonicSum (2 ^ r) ≤ 1 + r`, polylogarithmic scale
   domination, pointwise `19 * nominalWeight σ * logB` positivity margin on `dirCost`, and
   `0 ≤ mainHeight`.
4. Direct `star_inequality` derivation eliminating `abs_mainHeight_add_remainder_le`.
5. Structural obstructions to Route 1B (`n = d`): linear-algebraic `IsSpread` hyperplane
   countermodel over `Q^d` and `IndexLe` column-translate budget overflow.
-/

/-! ## 1. Exact Rational Arithmetic (`Q`), Positive Part, and Finite Sums -/

/-- Exact rational carrier backed by standard normalized `Rat` (`den ≠ 0`, coprime `num`/`den`). -/
abbrev Q : Type := Rat

@[simp] theorem q_zero_add (a : Q) : 0 + a = a := Rat.zero_add a
@[simp] theorem q_add_zero (a : Q) : a + 0 = a := Rat.add_zero a

theorem q_sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem q_mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

theorem q_add_right_comm (a b c : Q) : a + b + c = a + c + b := by
  rw [Rat.add_assoc, Rat.add_comm b c, ← Rat.add_assoc]

theorem q_mul_left_comm (a b c : Q) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

theorem q_lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr h1 (Rat.le_trans h2 hca))

theorem q_lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr h2 (Rat.le_trans hca h1))

theorem q_lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  q_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

theorem q_add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

theorem q_sub_le_sub {a b c d : Q} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact q_add_le_add h1 (Rat.neg_le_neg h2)

theorem q_sub_nonpos_of_le {a b : Q} (h : a ≤ b) : a - b ≤ 0 := by
  rw [Rat.sub_right_le_iff_le_add, q_zero_add]
  exact h

theorem q_sub_nonneg_of_le {a b : Q} (h : b ≤ a) : 0 ≤ a - b :=
  (Rat.le_iff_sub_nonneg b a).mp h

theorem q_mul_le_mul {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc) (Rat.mul_le_mul_of_nonneg_left h2 hb)

theorem q_sq_nonneg (a : Q) : 0 ≤ a ^ 2 := by
  rw [Rat.pow_succ, Rat.pow_one]
  rcases Rat.nonneg_total a with ha | hna
  · exact Rat.mul_nonneg ha ha
  · have h := Rat.mul_nonneg hna hna
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h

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

theorem q_div_le_div_right {a b c : Q} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab (q_inv_nonneg hc)

theorem q_div_le_div_of_nonneg_left {a b c : Q} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := q_lt_of_lt_of_le hb hbc
  rw [q_div_le_iff hc]
  have hab0 : 0 ≤ a / b := q_div_nonneg ha hb
  have hm := Rat.mul_le_mul_of_nonneg_left hbc hab0
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at hm

theorem q_div_one (a : Q) : a / 1 = a := by
  have h1 : (1 : Q) ≠ 0 := by decide
  calc a / 1 = (a * 1) / 1 := by rw [Rat.mul_one]
    _ = a := Rat.mul_div_cancel h1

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

theorem posPart_le_of_nonneg {z u : Q} (hu : 0 ≤ u) (hzu : z ≤ u) : posPart z ≤ u := by
  unfold posPart
  split
  · exact hzu
  · exact hu

/-- Exact sum over `Fin n`. -/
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
    simp only [finSum, ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩,
      q_add_zero]

theorem finSum_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ m ih =>
    simp only [finSum]
    exact Rat.add_nonneg (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → Q) :
    finSum f =
      finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
        f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem finSum_add {n : Nat} (f g : Fin n → Q) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    let sf := finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sg := finSum (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    change (sf + sg) + (f ⟨m, Nat.lt_succ_self m⟩ + g ⟨m, Nat.lt_succ_self m⟩) =
      (sf + f ⟨m, Nat.lt_succ_self m⟩) + (sg + g ⟨m, Nat.lt_succ_self m⟩)
    rw [Rat.add_assoc sf sg _, ← Rat.add_assoc sg, Rat.add_comm sg,
      Rat.add_assoc, ← Rat.add_assoc]

theorem finSum_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih, Rat.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih, Rat.add_mul]

/-- Exact sum of `f ν` over `1 ≤ ν ≤ N`. -/
def iccOneSum : Nat → (Nat → Q) → Q
  | 0, _ => 0
  | N + 1, f => iccOneSum N f + f (N + 1)

theorem iccOneSum_eq_zero {N : Nat} {f : Nat → Q}
    (h : ∀ ν : Nat, 1 ≤ ν → ν ≤ N → f ν = 0) : iccOneSum N f = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [iccOneSum]
    rw [ih (fun ν h1 hn => h ν h1 (Nat.le_succ_of_le hn)),
      h (n + 1) (by omega) (Nat.le_refl _), q_add_zero]

theorem iccOneSum_nonneg {N : Nat} {f : Nat → Q}
    (h : ∀ ν : Nat, 1 ≤ ν → ν ≤ N → 0 ≤ f ν) : 0 ≤ iccOneSum N f := by
  induction N with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [iccOneSum]
    exact Rat.add_nonneg (ih (fun ν h1 hn => h ν h1 (Nat.le_succ_of_le hn)))
      (h (n + 1) (by omega) (Nat.le_refl _))

theorem iccOneSum_mono_pointwise {N : Nat} {f g : Nat → Q}
    (h : ∀ ν : Nat, 1 ≤ ν → ν ≤ N → f ν ≤ g ν) : iccOneSum N f ≤ iccOneSum N g := by
  induction N with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [iccOneSum]
    exact q_add_le_add (ih (fun ν h1 hn => h ν h1 (Nat.le_succ_of_le hn)))
      (h (n + 1) (by omega) (Nat.le_refl _))

theorem iccOneSum_mono_len {a M : Nat} (ha : a ≤ M) (g : Nat → Q)
    (hNonneg : ∀ ν : Nat, 1 ≤ ν → ν ≤ M → 0 ≤ g ν) : iccOneSum a g ≤ iccOneSum M g := by
  induction M with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact Rat.le_refl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le ha with rfl | hlt
    · exact Rat.le_refl
    · have ha' : a ≤ m := Nat.le_of_lt_succ hlt
      have h1 := ih ha' (fun ν h1 hm => hNonneg ν h1 (Nat.le_succ_of_le hm))
      have h2 : iccOneSum m g ≤ iccOneSum m g + g (m + 1) := by
        have hg := hNonneg (m + 1) (by omega) (Nat.le_refl _)
        calc iccOneSum m g = iccOneSum m g + 0 := (q_add_zero _).symm
          _ ≤ iccOneSum m g + g (m + 1) := Rat.add_le_add_left.mpr hg
      exact Rat.le_trans h1 h2

theorem iccOneSum_eq_of_gt_zero {a M : Nat} (hM : M ≤ a) (f : Nat → Q)
    (hZero : ∀ ν : Nat, M < ν → ν ≤ a → f ν = 0) : iccOneSum a f = iccOneSum M f := by
  induction a with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0
    rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hM with rfl | hlt
    · rfl
    · have hMn : M ≤ n := Nat.le_of_lt_succ hlt
      simp only [iccOneSum]
      rw [hZero (n + 1) (by omega) (Nat.le_refl _), q_add_zero]
      exact ih hMn (fun ν hgt hle => hZero ν hgt (Nat.le_succ_of_le hle))

theorem iccOneSum_le_trunc {a M : Nat} {f g : Nat → Q}
    (hZero : ∀ ν : Nat, 1 ≤ ν → ν ≤ a → M < ν → f ν = 0)
    (hLe : ∀ ν : Nat, 1 ≤ ν → ν ≤ a → ν ≤ M → f ν ≤ g ν)
    (hNonneg : ∀ ν : Nat, 1 ≤ ν → ν ≤ M → 0 ≤ g ν) :
    iccOneSum a f ≤ iccOneSum M g := by
  by_cases haM : a ≤ M
  · have h1 : iccOneSum a f ≤ iccOneSum a g :=
      iccOneSum_mono_pointwise (fun ν h1 hle => hLe ν h1 hle (Nat.le_trans hle haM))
    exact Rat.le_trans h1 (iccOneSum_mono_len haM g hNonneg)
  · have hMa : M ≤ a := by omega
    have h1 : iccOneSum a f = iccOneSum M f :=
      iccOneSum_eq_of_gt_zero hMa f (fun ν hgt hle => hZero ν (by omega) hle hgt)
    rw [h1]
    exact iccOneSum_mono_pointwise (fun ν h1 hle => hLe ν h1 (Nat.le_trans hle hMa) hle)

theorem iccOneSum_mul_left (N : Nat) (c : Q) (f : Nat → Q) :
    iccOneSum N (fun ν => c * f ν) = c * iccOneSum N f := by
  induction N with
  | zero => simp [iccOneSum]
  | succ n ih =>
    simp only [iccOneSum, ih, Rat.mul_add]

theorem iccOneSum_add_tail_le (M K : Nat) (f : Nat → Q) (c : Q)
    (hTail : ∀ j : Nat, 1 ≤ j → j ≤ K → f (M + j) ≤ c) :
    iccOneSum (M + K) f ≤ iccOneSum M f + (K : Q) * c := by
  induction K with
  | zero =>
    simp [Nat.add_zero]
  | succ k ih =>
    have hEq : M + (k + 1) = (M + k) + 1 := by omega
    rw [hEq]
    simp only [iccOneSum]
    have hPrev := ih (fun j h1 hk => hTail j h1 (Nat.le_succ_of_le hk))
    have hLast : f (M + k + 1) ≤ c := by
      have hm : M + k + 1 = M + (k + 1) := by omega
      rw [hm]
      exact hTail (k + 1) (by omega) (Nat.le_refl _)
    have hStep : iccOneSum (M + k) f + f (M + k + 1) ≤ (iccOneSum M f + (k : Q) * c) + c :=
      q_add_le_add hPrev hLast
    have hRhs : (iccOneSum M f + (k : Q) * c) + c = iccOneSum M f + ((k + 1 : Nat) : Q) * c := by
      rw [Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul, Rat.add_assoc]
    rwa [hRhs] at hStep

/-! ## 2. `Terms` and `AdmissibleEndgameData` (F02 / IC-2) -/

/-- Contractual terms on which the CM seesaw endgame inequalities hold (`AGENTS.md § Terms`). -/
structure Terms where
  scopeTag : String := "grh-compact.cm-seesaw-endgame"
  scaleHierarchy : Bool := true
  principalPrimePairBounds : Bool := true
  vonMangoldtPrimeBounds : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Exact rational model of `AdmissibleData` (`Data P` in `grh-compact/src/New/Data/AdmissibleData.lean`)
supplying explicit `Terms` (`supplies_terms`, `holds_on`) and non-tautological scale, weight,
principal-prime, and prime-sum invariants. -/
structure AdmissibleEndgameData where
  supplies_terms : Terms
  holds_on : List Terms
  terms_recorded : supplies_terms ∈ holds_on
  nPlaces : Nat
  nPlaces_pos : 0 < nPlaces
  thick : Fin nPlaces → Bool
  placeShift : Nat → Fin nPlaces → Fin nPlaces
  a : Nat
  a_pos : 0 < a
  x : Q
  x1 : Q
  logX : Q
  logX1 : Q
  logB : Q
  floor_x1 : Nat
  r_x1 : Nat
  b1 : Nat
  b2 : Nat
  h2 : Nat
  m : Nat
  k : Nat
  rowDim : Nat
  rowDim_pos : 0 < rowDim
  remainder : Q
  budget : Q
  log1p_b2 : Q
  bSq : Q
  logX_nonneg : 0 ≤ logX
  scale_logX_logX1 : (1000000 : Q) * logX ≤ logX1
  one_le_x : 1 ≤ x
  x_le_x1 : x ≤ x1
  floor_x1_le : (floor_x1 : Q) ≤ x1
  lt_floor_x1_succ : x1 < ((floor_x1 + 1 : Nat) : Q)
  floor_x1_le_pow2 : floor_x1 ≤ 2 ^ r_x1
  r_x1_le_two_logX1 : (r_x1 : Q) ≤ 2 * logX1
  two_le_logX1 : 2 ≤ logX1
  logX1_pow6_le_logB : logX1 ^ 6 ≤ logB
  roundUp_b1 : (a : Q) / x ≤ (b1 : Q)
  roundUp_b2 : (a : Q) / x1 ≤ (b2 : Q)
  bSq_pos : 0 < bSq
  four_div_bSq_le_half : (4 : Q) / bSq ≤ (1 : Q) / 2
  budget_nonneg : 0 ≤ budget
  log1p_b2_nonneg : 0 ≤ log1p_b2
  star_budget_scale : 2 * (4 * (logB * budget) + 10 * log1p_b2 * budget) ≤ logB ^ 2 * budget
  log_factorial : Nat → Q
  log_factorial_nonneg : ∀ j : Nat, 0 ≤ log_factorial j
  log_gProd_div_bigOmega : Q
  gProd_div_bigOmega_lower : 20 * logB ≤ log_gProd_div_bigOmega
  lambdaCoeff : Nat → Q
  lambdaCoeff_nonneg : ∀ ν : Nat, 0 ≤ lambdaCoeff ν
  lambdaCoeff_le_two_logX1 : ∀ ν : Nat, 1 ≤ ν → ν ≤ floor_x1 → lambdaCoeff ν ≤ 2 * logX1

namespace AdmissibleEndgameData

/-- Place-dependent nominal jet weight `a / x` on `thick`, `a / x1` outside `thick`. -/
def nominalWeight (D : AdmissibleEndgameData) (σ : Fin D.nPlaces) : Q :=
  if D.thick σ then (D.a : Q) / D.x else (D.a : Q) / D.x1

/-- Integer step-0 jet weight `w 0 σ = (if thick σ then b1 else b2) + h2`. -/
def w0 (D : AdmissibleEndgameData) (σ : Fin D.nPlaces) : Nat :=
  (if D.thick σ then D.b1 else D.b2) + D.h2

/-- Archimedean jet size `log(j!) + j * log(gProd / bigOmega)`. -/
def jetSize (D : AdmissibleEndgameData) (j : Nat) : Q :=
  D.log_factorial j + (j : Q) * D.log_gProd_div_bigOmega

/-- Individual `ν`-summand of `D.primeSum y σ`. -/
def primeSumTerm (D : AdmissibleEndgameData) (y : Q) (σ : Fin D.nPlaces) (ν : Nat) : Q :=
  D.lambdaCoeff ν * posPart (y / (ν : Q) - D.nominalWeight (D.placeShift ν σ))

/-- Finite prime-power sum `∑_{ν=1}^a lambdaCoeff ν * (y / ν - nominalWeight (placeShift ν σ))⁺`. -/
def primeSum (D : AdmissibleEndgameData) (y : Q) (σ : Fin D.nPlaces) : Q :=
  iccOneSum D.a (D.primeSumTerm y σ)

/-- Total directional cost `∑_σ (jetSize (w0 σ) - primeSum (nominalWeight σ) σ)`. -/
def dirCost (D : AdmissibleEndgameData) : Q :=
  finSum (fun σ : Fin D.nPlaces => D.jetSize (D.w0 σ) - D.primeSum (D.nominalWeight σ) σ)

/-- Endgame main height `m * k * dirCost`. -/
def mainHeight (D : AdmissibleEndgameData) : Q :=
  (D.m : Q) * (D.k : Q) * D.dirCost

theorem x_pos (D : AdmissibleEndgameData) : 0 < D.x :=
  q_lt_of_lt_of_le (by decide : (0 : Q) < 1) D.one_le_x

theorem x1_pos (D : AdmissibleEndgameData) : 0 < D.x1 :=
  q_lt_of_lt_of_le D.x_pos D.x_le_x1

theorem logX1_nonneg (D : AdmissibleEndgameData) : 0 ≤ D.logX1 :=
  Rat.le_trans (by decide : (0 : Q) ≤ 2) D.two_le_logX1

theorem logB_nonneg (D : AdmissibleEndgameData) : 0 ≤ D.logB :=
  Rat.le_trans (Rat.pow_nonneg D.logX1_nonneg) D.logX1_pow6_le_logB

/-- Derived interval membership `a / x1 ≤ nominalWeight σ ≤ a / x ≤ a` (`Weights.lean`). -/
theorem nominalWeight_bounds (D : AdmissibleEndgameData) (σ : Fin D.nPlaces) :
    (D.a : Q) / D.x1 ≤ D.nominalWeight σ ∧
      D.nominalWeight σ ≤ (D.a : Q) / D.x ∧
      (D.a : Q) / D.x ≤ (D.a : Q) := by
  have ha0 : 0 ≤ (D.a : Q) := Rat.natCast_nonneg
  have hDivOrder : (D.a : Q) / D.x1 ≤ (D.a : Q) / D.x :=
    q_div_le_div_of_nonneg_left ha0 D.x_pos D.x_le_x1
  have hDivA : (D.a : Q) / D.x ≤ (D.a : Q) := by
    have h1 : (D.a : Q) / D.x ≤ (D.a : Q) / 1 :=
      q_div_le_div_of_nonneg_left ha0 (by decide : (0 : Q) < 1) D.one_le_x
    rwa [q_div_one] at h1
  unfold nominalWeight
  cases D.thick σ
  · exact ⟨Rat.le_refl, hDivOrder, hDivA⟩
  · exact ⟨hDivOrder, Rat.le_refl, hDivA⟩

theorem nominalWeight_nonneg (D : AdmissibleEndgameData) (σ : Fin D.nPlaces) :
    0 ≤ D.nominalWeight σ :=
  Rat.le_trans (q_div_nonneg Rat.natCast_nonneg D.x1_pos) (D.nominalWeight_bounds σ).1

theorem nominalWeight_le_a (D : AdmissibleEndgameData) (σ : Fin D.nPlaces) :
    D.nominalWeight σ ≤ (D.a : Q) :=
  Rat.le_trans (D.nominalWeight_bounds σ).2.1 (D.nominalWeight_bounds σ).2.2

/-- Derived rounding-up inequality `nominalWeight σ ≤ w0 σ` (not assumed as a field). -/
theorem nominalWeight_le_w0 (D : AdmissibleEndgameData) (σ : Fin D.nPlaces) :
    D.nominalWeight σ ≤ (D.w0 σ : Q) := by
  unfold nominalWeight w0
  rw [Rat.natCast_add]
  have hh2 : (0 : Q) ≤ (D.h2 : Q) := Rat.natCast_nonneg
  cases D.thick σ
  · calc (D.a : Q) / D.x1 ≤ (D.b2 : Q) := D.roundUp_b2
      _ = (D.b2 : Q) + 0 := (q_add_zero _).symm
      _ ≤ (D.b2 : Q) + (D.h2 : Q) := Rat.add_le_add_left.mpr hh2
  · calc (D.a : Q) / D.x ≤ (D.b1 : Q) := D.roundUp_b1
      _ = (D.b1 : Q) + 0 := (q_add_zero _).symm
      _ ≤ (D.b1 : Q) + (D.h2 : Q) := Rat.add_le_add_left.mpr hh2

end AdmissibleEndgameData

export AdmissibleEndgameData (nominalWeight w0 jetSize primeSumTerm primeSum dirCost mainHeight)

/-- Explicit realistic witness at `logX1 = 100`, `logB = 10^12`, `nPlaces = 2` (with both
thick and non-thick places and non-integer rational weights `134/5` and `134/65`),
demonstrating mutual consistency and non-vacuity of `AdmissibleEndgameData`. -/
def defaultTerms : Terms := {}

def exampleAdmissibleEndgameData : AdmissibleEndgameData where
  supplies_terms := defaultTerms
  holds_on := [defaultTerms]
  terms_recorded := List.Mem.head []
  nPlaces := 2
  nPlaces_pos := by decide
  thick := fun σ => σ.val == 0
  placeShift := fun ν σ => ⟨(σ.val + ν) % 2, Nat.mod_lt _ (by decide)⟩
  a := 67
  a_pos := by decide
  x := (5 : Q) / 2
  x1 := (65 : Q) / 2
  logX := (1 : Q) / 10000
  logX1 := 100
  logB := 1000000000000
  floor_x1 := 32
  r_x1 := 5
  b1 := 27
  b2 := 3
  h2 := 10
  m := 16
  k := 65
  rowDim := 100
  rowDim_pos := by decide
  remainder := 1
  budget := 100
  log1p_b2 := 7
  bSq := 1000
  logX_nonneg := q_div_nonneg (by decide) (by decide)
  scale_logX_logX1 := by
    rw [Rat.div_def, ← Rat.mul_assoc]
    have h : (1000000 : Q) * 1 = 100 * 10000 := by norm_cast
    rw [h, Rat.mul_assoc, Rat.mul_inv_cancel 10000 (by decide), Rat.mul_one]
    exact Rat.le_refl
  one_le_x := (q_le_div_iff (by decide : (0 : Q) < 2)).mpr (by norm_cast)
  x_le_x1 := q_div_le_div_right (by decide) (by decide)
  floor_x1_le := (q_le_div_iff (by decide : (0 : Q) < 2)).mpr (by norm_cast)
  lt_floor_x1_succ := (Rat.div_lt_iff (by decide : (0 : Q) < 2)).mpr (by norm_cast)
  floor_x1_le_pow2 := by decide
  r_x1_le_two_logX1 := by norm_cast
  two_le_logX1 := by decide
  logX1_pow6_le_logB := by norm_cast
  roundUp_b1 := by
    rw [q_div_le_iff (q_div_pos (by decide : (0 : Q) < 5) (by decide : (0 : Q) < 2)),
      Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def, q_le_div_iff (by decide : (0 : Q) < 2)]
    norm_cast
  roundUp_b2 := by
    rw [q_div_le_iff (q_div_pos (by decide : (0 : Q) < 65) (by decide : (0 : Q) < 2)),
      Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def, q_le_div_iff (by decide : (0 : Q) < 2)]
    norm_cast
  bSq_pos := by decide
  four_div_bSq_le_half := by
    rw [q_div_le_iff (by decide : (0 : Q) < 1000), Rat.div_def, Rat.one_mul,
      Rat.mul_comm (2 : Q)⁻¹, ← Rat.div_def, q_le_div_iff (by decide : (0 : Q) < 2)]
    norm_cast
  budget_nonneg := by decide
  log1p_b2_nonneg := by decide
  star_budget_scale := by norm_cast
  log_factorial := fun j => (j : Q)
  log_factorial_nonneg := fun _ => Rat.natCast_nonneg
  log_gProd_div_bigOmega := 21000000000000
  gProd_div_bigOmega_lower := by norm_cast
  lambdaCoeff := fun ν => if 2 ≤ ν ∧ ν ≤ 32 then (3 : Q) else 0
  lambdaCoeff_nonneg := by
    intro ν
    split
    · decide
    · exact Rat.le_refl
  lambdaCoeff_le_two_logX1 := by
    intro ν _ _
    split <;> norm_cast

instance inhabited_admissibleEndgameData : Inhabited AdmissibleEndgameData :=
  ⟨exampleAdmissibleEndgameData⟩

/-- Non-triviality check on `exampleAdmissibleEndgameData`: at the thick place `σ = 0`,
`primeSum (nominalWeight 0) 0` is strictly positive, while at `σ = 1` it vanishes. -/
theorem exampleAdmissibleEndgameData_primeSum_thick_pos :
    0 < exampleAdmissibleEndgameData.primeSum
      (exampleAdmissibleEndgameData.nominalWeight ⟨0, by decide⟩) ⟨0, by decide⟩ := by
  let D := exampleAdmissibleEndgameData
  let σ0 : Fin D.nPlaces := ⟨0, by decide⟩
  let y := D.nominalWeight σ0
  have hTerm3Pos : 0 < D.primeSumTerm y σ0 3 := by
    with_unfolding_all decide
  have hLeSum3 : D.primeSumTerm y σ0 3 ≤ iccOneSum 3 (D.primeSumTerm y σ0) := by
    have hNonneg12 : 0 ≤ iccOneSum 2 (D.primeSumTerm y σ0) :=
      iccOneSum_nonneg (fun ν _ _ =>
        Rat.mul_nonneg (D.lambdaCoeff_nonneg ν) (posPart_nonneg _))
    change D.primeSumTerm y σ0 3 ≤ iccOneSum 2 (D.primeSumTerm y σ0) + D.primeSumTerm y σ0 3
    calc D.primeSumTerm y σ0 3 = 0 + D.primeSumTerm y σ0 3 := (q_zero_add _).symm
      _ ≤ iccOneSum 2 (D.primeSumTerm y σ0) + D.primeSumTerm y σ0 3 :=
          Rat.add_le_add_right.mpr hNonneg12
  have hMono : iccOneSum 3 (D.primeSumTerm y σ0) ≤ D.primeSum y σ0 :=
    iccOneSum_mono_len (by decide : 3 ≤ D.a) _ (fun ν _ _ =>
      Rat.mul_nonneg (D.lambdaCoeff_nonneg ν) (posPart_nonneg _))
  exact q_lt_of_lt_of_le hTerm3Pos (Rat.le_trans hLeSum3 hMono)

/-! ## 3. Truncation Above `x1` and Vanishing Outside `thick` (F02 / IC-2) -/

/-- When `0 ≤ y ≤ D.a` and `D.x1 < ν`, `y / ν ≤ a / ν ≤ a / x1 ≤ nominalWeight τ`, so both
`posPart (y / ν - nominalWeight (placeShift ν σ))` and `D.primeSumTerm y σ ν` equal `0`. -/
theorem primeSum_term_eq_zero_of_gt
    (D : AdmissibleEndgameData) (y : Q) (σ : Fin D.nPlaces) (ν : Nat)
    (hy0 : 0 ≤ y) (hya : y ≤ (D.a : Q)) (hν : D.x1 < (ν : Q)) :
    posPart (y / (ν : Q) - D.nominalWeight (D.placeShift ν σ)) = 0 ∧
      D.primeSumTerm y σ ν = 0 := by
  have ha0 : 0 ≤ (D.a : Q) := Rat.le_trans hy0 hya
  have hν_pos : 0 < (ν : Q) := q_lt_trans D.x1_pos hν
  have h1 : y / (ν : Q) ≤ (D.a : Q) / (ν : Q) := q_div_le_div_right hya hν_pos
  have h2 : (D.a : Q) / (ν : Q) ≤ (D.a : Q) / D.x1 :=
    q_div_le_div_of_nonneg_left ha0 D.x1_pos (Rat.le_of_lt hν)
  have h3 : (D.a : Q) / D.x1 ≤ D.nominalWeight (D.placeShift ν σ) :=
    (D.nominalWeight_bounds (D.placeShift ν σ)).1
  have hle : y / (ν : Q) ≤ D.nominalWeight (D.placeShift ν σ) :=
    Rat.le_trans h1 (Rat.le_trans h2 h3)
  have hp : posPart (y / (ν : Q) - D.nominalWeight (D.placeShift ν σ)) = 0 :=
    posPart_eq_zero_of_nonpos (q_sub_nonpos_of_le hle)
  refine ⟨hp, ?_⟩
  unfold AdmissibleEndgameData.primeSumTerm
  rw [hp, Rat.mul_zero]

theorem primeSum_term_eq_zero_of_gt_floor
    (D : AdmissibleEndgameData) (y : Q) (σ : Fin D.nPlaces) (ν : Nat)
    (hy0 : 0 ≤ y) (hya : y ≤ (D.a : Q)) (hFloor : D.floor_x1 < ν) :
    D.primeSumTerm y σ ν = 0 := by
  have hSucc : D.floor_x1 + 1 ≤ ν := by omega
  have hCast : ((D.floor_x1 + 1 : Nat) : Q) ≤ (ν : Q) := Rat.natCast_le_natCast.mpr hSucc
  have hν : D.x1 < (ν : Q) := q_lt_of_lt_of_le D.lt_floor_x1_succ hCast
  exact (primeSum_term_eq_zero_of_gt D y σ ν hy0 hya hν).2

/-- At any non-thick place `σ` (`D.thick σ = false`), `D.nominalWeight σ = D.a / D.x1`, so
every summand `1 ≤ ν ≤ D.a` satisfies `y / ν ≤ y ≤ nominalWeight (placeShift ν σ)` and
`D.primeSum (D.nominalWeight σ) σ = 0` identically. -/
theorem primeSum_eq_zero_of_not_thick
    (D : AdmissibleEndgameData) (σ : Fin D.nPlaces) (hNotThick : D.thick σ = false) :
    D.primeSum (D.nominalWeight σ) σ = 0 := by
  unfold AdmissibleEndgameData.primeSum
  apply iccOneSum_eq_zero
  intro ν hν1 _
  have hy_eq : D.nominalWeight σ = (D.a : Q) / D.x1 := by
    unfold AdmissibleEndgameData.nominalWeight
    simp [hNotThick]
  have hy0 : 0 ≤ D.nominalWeight σ := D.nominalWeight_nonneg σ
  have hν_ge_one : (1 : Q) ≤ (ν : Q) := Rat.natCast_le_natCast.mpr hν1
  have hDiv1 : D.nominalWeight σ / (ν : Q) ≤ D.nominalWeight σ / 1 :=
    q_div_le_div_of_nonneg_left hy0 (by decide : (0 : Q) < 1) hν_ge_one
  rw [q_div_one] at hDiv1
  have hLower : (D.a : Q) / D.x1 ≤ D.nominalWeight (D.placeShift ν σ) :=
    (D.nominalWeight_bounds (D.placeShift ν σ)).1
  have hle : D.nominalWeight σ / (ν : Q) ≤ D.nominalWeight (D.placeShift ν σ) := by
    refine Rat.le_trans hDiv1 ?_
    rwa [hy_eq]
  unfold AdmissibleEndgameData.primeSumTerm
  rw [posPart_eq_zero_of_nonpos (q_sub_nonpos_of_le hle), Rat.mul_zero]

/-! ## 4. Constructive Dyadic Harmonic Bound and Scale Domination (F03 / IC-2) -/

/-- Exact rational harmonic sum `∑_{ν=1}^N (1 / ν)`. -/
def harmonicSum (N : Nat) : Q :=
  iccOneSum N (fun ν => (1 : Q) / (ν : Q))

/-- Exact rational check: `1 + 1/2 + 1/3 + 1/4 = 25/12` (confirming zero floor truncation). -/
theorem harmonicSum_four : harmonicSum 4 = (25 : Q) / 12 := by
  with_unfolding_all decide

/-- Constructive dyadic harmonic upper bound: `harmonicSum (2 ^ r) ≤ 1 + r` for all `r : Nat`. -/
theorem dyadic_harmonic_le (r : Nat) :
    harmonicSum (2 ^ r) ≤ 1 + (r : Q) := by
  induction r with
  | zero =>
    with_unfolding_all decide
  | succ k ih =>
    have hPowPos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    have hPowQPos : (0 : Q) < ((2 ^ k : Nat) : Q) := Rat.natCast_pos.mpr hPowPos
    have hPowTwo : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    unfold harmonicSum at ih ⊢
    rw [hPowTwo]
    have hStep := iccOneSum_add_tail_le (2 ^ k) (2 ^ k)
      (fun ν => (1 : Q) / (ν : Q)) ((1 : Q) / ((2 ^ k : Nat) : Q)) (by
        intro j hj1 _
        have hLeNat : 2 ^ k ≤ 2 ^ k + j := by omega
        exact q_div_le_div_of_nonneg_left (by decide : (0 : Q) ≤ 1) hPowQPos
          (Rat.natCast_le_natCast.mpr hLeNat))
    have hCancel : ((2 ^ k : Nat) : Q) * ((1 : Q) / ((2 ^ k : Nat) : Q)) = 1 := by
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.mul_inv_cancel _ (Rat.ne_of_gt hPowQPos)
    rw [hCancel] at hStep
    have hComb : iccOneSum (2 ^ k) (fun ν => (1 : Q) / (ν : Q)) + 1 ≤ (1 + (k : Q)) + 1 :=
      Rat.add_le_add_right.mpr ih
    have hRhs : (1 + (k : Q)) + 1 = 1 + ((k + 1 : Nat) : Q) := by
      rw [Rat.natCast_add, Rat.natCast_ofNat, Rat.add_assoc]
    exact Rat.le_trans hStep (hRhs ▸ hComb)

theorem harmonicSum_le_of_le_pow2 {N r : Nat} (hN : N ≤ 2 ^ r) :
    harmonicSum N ≤ 1 + (r : Q) := by
  unfold harmonicSum
  have hMono : iccOneSum N (fun ν => (1 : Q) / (ν : Q)) ≤
      iccOneSum (2 ^ r) (fun ν => (1 : Q) / (ν : Q)) :=
    iccOneSum_mono_len hN _ (fun ν hν1 _ =>
      q_div_nonneg (by decide : (0 : Q) ≤ 1) (Rat.natCast_pos.mpr (by omega)))
  exact Rat.le_trans hMono (dyadic_harmonic_le r)

/-- Dyadic polylogarithmic scale domination: for `2 ≤ logX1` and `logX1 ^ 6 ≤ logB`,
`2 * logX1 * (1 + 2 * logX1) ≤ logB`. -/
theorem scale_domination_polylog_dyadic {logX1 logB : Q}
    (h2 : 2 ≤ logX1) (h6 : logX1 ^ 6 ≤ logB) :
    2 * logX1 * (1 + 2 * logX1) ≤ logB := by
  have hz0 : 0 ≤ logX1 := Rat.le_trans (by decide : (0 : Q) ≤ 2) h2
  have hz1 : 1 ≤ logX1 := Rat.le_trans (by decide : (1 : Q) ≤ 2) h2
  have hLin : 1 + 2 * logX1 ≤ 3 * logX1 := by
    have hAdd : 1 + 2 * logX1 ≤ logX1 + 2 * logX1 := Rat.add_le_add_right.mpr hz1
    have hThree : logX1 + 2 * logX1 = 3 * logX1 := by
      calc logX1 + 2 * logX1 = 1 * logX1 + 2 * logX1 := by rw [Rat.one_mul]
        _ = (1 + 2) * logX1 := (Rat.add_mul 1 2 logX1).symm
        _ = 3 * logX1 := by rw [(by with_unfolding_all decide : (1 : Q) + 2 = 3)]
    exact hThree ▸ hAdd
  have h2z0 : 0 ≤ 2 * logX1 := Rat.mul_nonneg (by decide : (0 : Q) ≤ 2) hz0
  have hLhs : 2 * logX1 * (1 + 2 * logX1) ≤ 6 * (logX1 * logX1) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hLin h2z0
    have hEq : 2 * logX1 * (3 * logX1) = 6 * (logX1 * logX1) := by
      rw [← Rat.mul_assoc, Rat.mul_assoc 2 logX1 3, Rat.mul_comm logX1 3,
        ← Rat.mul_assoc 2 3 logX1, Rat.mul_assoc,
        (by with_unfolding_all decide : (2 : Q) * 3 = 6)]
    exact hEq ▸ hm
  have hSq4 : (4 : Q) ≤ logX1 * logX1 := by
    have hm := q_mul_le_mul h2 h2 (by decide : (0 : Q) ≤ 2) hz0
    rwa [(by with_unfolding_all decide : (2 : Q) * 2 = 4)] at hm
  have hSq0 : 0 ≤ logX1 * logX1 := Rat.mul_nonneg hz0 hz0
  have hPow4 : (16 : Q) ≤ (logX1 * logX1) * (logX1 * logX1) := by
    have hm := q_mul_le_mul hSq4 hSq4 (by decide : (0 : Q) ≤ 4) hSq0
    rwa [(by with_unfolding_all decide : (4 : Q) * 4 = 16)] at hm
  have h6le16 : (6 : Q) ≤ (logX1 * logX1) * (logX1 * logX1) :=
    Rat.le_trans (by decide : (6 : Q) ≤ 16) hPow4
  have hSixSq : 6 * (logX1 * logX1) ≤ ((logX1 * logX1) * (logX1 * logX1)) * (logX1 * logX1) :=
    Rat.mul_le_mul_of_nonneg_right h6le16 hSq0
  have hPow6Eq : ((logX1 * logX1) * (logX1 * logX1)) * (logX1 * logX1) = logX1 ^ 6 := by
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.mul_assoc]
  exact Rat.le_trans hLhs (Rat.le_trans (hPow6Eq ▸ hSixSq) h6)

/-- Standard polylogarithmic scale domination: `2 ≤ logX1` and `logX1 ^ 6 ≤ logB` yield
`2 * logX1 * (1 + logX1) ≤ logB`. -/
theorem scale_domination_polylog {logX1 logB : Q}
    (h2 : 2 ≤ logX1) (h6 : logX1 ^ 6 ≤ logB) :
    2 * logX1 * (1 + logX1) ≤ logB := by
  have hz0 : 0 ≤ logX1 := Rat.le_trans (by decide : (0 : Q) ≤ 2) h2
  have h2z0 : 0 ≤ 2 * logX1 := Rat.mul_nonneg (by decide : (0 : Q) ≤ 2) hz0
  have h1le2 : logX1 ≤ 2 * logX1 := by
    calc logX1 = 1 * logX1 := (Rat.one_mul _).symm
      _ ≤ 2 * logX1 := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Q) ≤ 2) hz0
  have hSub : 2 * logX1 * (1 + logX1) ≤ 2 * logX1 * (1 + 2 * logX1) :=
    Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.mpr h1le2) h2z0
  exact Rat.le_trans hSub (scale_domination_polylog_dyadic h2 h6)

/-! ## 5. Pointwise `19 * y * logB` Margin, `0 ≤ dirCost`, and `0 ≤ mainHeight` (F03 / IC-2) -/

theorem primeSum_le_nominalWeight_mul_logB
    (D : AdmissibleEndgameData) (σ : Fin D.nPlaces) :
    D.primeSum (D.nominalWeight σ) σ ≤ D.nominalWeight σ * D.logB := by
  let y := D.nominalWeight σ
  have hy0 : 0 ≤ y := D.nominalWeight_nonneg σ
  have hya : y ≤ (D.a : Q) := D.nominalWeight_le_a σ
  have h2log0 : 0 ≤ 2 * D.logX1 :=
    Rat.mul_nonneg (by decide : (0 : Q) ≤ 2) D.logX1_nonneg
  have hy2log0 : 0 ≤ (y * (2 * D.logX1)) := Rat.mul_nonneg hy0 h2log0
  have hTrunc : D.primeSum y σ ≤
      iccOneSum D.floor_x1 (fun ν => (y * (2 * D.logX1)) * ((1 : Q) / (ν : Q))) := by
    unfold AdmissibleEndgameData.primeSum
    refine iccOneSum_le_trunc ?_ ?_ ?_
    · intro ν _ _ hgt
      exact primeSum_term_eq_zero_of_gt_floor D y σ ν hy0 hya hgt
    · intro ν hν1 _ hle
      unfold AdmissibleEndgameData.primeSumTerm
      have hνPos : (0 : Q) < (ν : Q) := Rat.natCast_pos.mpr (by omega)
      have hLam : D.lambdaCoeff ν ≤ 2 * D.logX1 := D.lambdaCoeff_le_two_logX1 ν hν1 hle
      have hSub : y / (ν : Q) - D.nominalWeight (D.placeShift ν σ) ≤ y / (ν : Q) := by
        have hw0 := D.nominalWeight_nonneg (D.placeShift ν σ)
        calc y / (ν : Q) - D.nominalWeight (D.placeShift ν σ)
            ≤ y / (ν : Q) - 0 := q_sub_le_sub Rat.le_refl hw0
          _ = y / (ν : Q) := by rw [Rat.sub_eq_add_neg, Rat.neg_zero, q_add_zero]
      have hPosLe : posPart (y / (ν : Q) - D.nominalWeight (D.placeShift ν σ)) ≤
          y * ((1 : Q) / (ν : Q)) := by
        have hEqDiv : y / (ν : Q) = y * ((1 : Q) / (ν : Q)) := by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul]
        rw [← hEqDiv]
        exact posPart_le_of_nonneg (q_div_nonneg hy0 hνPos) hSub
      have hMul := q_mul_le_mul hLam hPosLe (posPart_nonneg _) h2log0
      have hRearr : (2 * D.logX1) * (y * ((1 : Q) / (ν : Q))) =
          (y * (2 * D.logX1)) * ((1 : Q) / (ν : Q)) := by
        rw [← Rat.mul_assoc, Rat.mul_comm (2 * D.logX1) y]
      exact hRearr ▸ hMul
    · intro ν hν1 _
      exact Rat.mul_nonneg hy2log0
        (q_div_nonneg (by decide : (0 : Q) ≤ 1) (Rat.natCast_pos.mpr (by omega)))
  rw [iccOneSum_mul_left] at hTrunc
  have hHarm : harmonicSum D.floor_x1 ≤ 1 + 2 * D.logX1 :=
    Rat.le_trans (harmonicSum_le_of_le_pow2 D.floor_x1_le_pow2)
      (Rat.add_le_add_left.mpr D.r_x1_le_two_logX1)
  have hStep1 : D.primeSum y σ ≤ (y * (2 * D.logX1)) * (1 + 2 * D.logX1) :=
    Rat.le_trans hTrunc (Rat.mul_le_mul_of_nonneg_left hHarm hy2log0)
  have hAssoc : (y * (2 * D.logX1)) * (1 + 2 * D.logX1) =
      y * (2 * D.logX1 * (1 + 2 * D.logX1)) :=
    Rat.mul_assoc _ _ _
  rw [hAssoc] at hStep1
  have hScale := scale_domination_polylog_dyadic D.two_le_logX1 D.logX1_pow6_le_logB
  exact Rat.le_trans hStep1 (Rat.mul_le_mul_of_nonneg_left hScale hy0)

/-- Pointwise positivity margin at every archimedean place `σ`:
`19 * D.nominalWeight σ * D.logB ≤ D.jetSize (D.w0 σ) - D.primeSum (D.nominalWeight σ) σ`. -/
theorem jetSize_sub_primeSum_margin
    (D : AdmissibleEndgameData) (σ : Fin D.nPlaces) :
    19 * D.nominalWeight σ * D.logB ≤
      D.jetSize (D.w0 σ) - D.primeSum (D.nominalWeight σ) σ := by
  let y := D.nominalWeight σ
  have hyw0 : y ≤ (D.w0 σ : Q) := D.nominalWeight_le_w0 σ
  have hw0_nonneg : 0 ≤ (D.w0 σ : Q) := Rat.natCast_nonneg
  have h20log0 : 0 ≤ 20 * D.logB :=
    Rat.mul_nonneg (by decide : (0 : Q) ≤ 20) D.logB_nonneg
  have hJetLower : 20 * y * D.logB ≤ D.jetSize (D.w0 σ) := by
    unfold AdmissibleEndgameData.jetSize
    have h1 : y * (20 * D.logB) ≤ (D.w0 σ : Q) * D.log_gProd_div_bigOmega :=
      q_mul_le_mul hyw0 D.gProd_div_bigOmega_lower h20log0 hw0_nonneg
    have hEq : 20 * y * D.logB = y * (20 * D.logB) := by
      rw [Rat.mul_comm 20 y, Rat.mul_assoc]
    rw [hEq]
    calc y * (20 * D.logB)
        = 0 + y * (20 * D.logB) := (q_zero_add _).symm
      _ ≤ D.log_factorial (D.w0 σ) + (D.w0 σ : Q) * D.log_gProd_div_bigOmega :=
          q_add_le_add (D.log_factorial_nonneg (D.w0 σ)) h1
  have hPrimeUpper : D.primeSum y σ ≤ y * D.logB :=
    primeSum_le_nominalWeight_mul_logB D σ
  have hDiff : 20 * y * D.logB - y * D.logB ≤ D.jetSize (D.w0 σ) - D.primeSum y σ :=
    q_sub_le_sub hJetLower hPrimeUpper
  have h19 : 20 * y * D.logB - y * D.logB = 19 * y * D.logB := by
    calc 20 * y * D.logB - y * D.logB
        = 20 * (y * D.logB) - 1 * (y * D.logB) := by rw [Rat.mul_assoc, Rat.one_mul]
      _ = (20 - 1) * (y * D.logB) := (q_sub_mul 20 1 (y * D.logB)).symm
      _ = 19 * (y * D.logB) := by rw [(by with_unfolding_all decide : (20 : Q) - 1 = 19)]
      _ = 19 * y * D.logB := (Rat.mul_assoc 19 y D.logB).symm
  rwa [h19] at hDiff

/-- Unconditional non-negativity `0 ≤ D.dirCost` on `AdmissibleEndgameData` terms. -/
theorem dirCost_nonneg (D : AdmissibleEndgameData) :
    0 ≤ D.dirCost := by
  unfold AdmissibleEndgameData.dirCost
  apply finSum_nonneg
  intro σ
  have h19_nonneg : 0 ≤ 19 * D.nominalWeight σ * D.logB :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Q) ≤ 19) (D.nominalWeight_nonneg σ))
      D.logB_nonneg
  exact Rat.le_trans h19_nonneg (jetSize_sub_primeSum_margin D σ)

/-- Unconditional non-negativity `0 ≤ D.mainHeight` on `AdmissibleEndgameData` terms. -/
theorem mainHeight_nonneg (D : AdmissibleEndgameData) :
    0 ≤ D.mainHeight := by
  unfold AdmissibleEndgameData.mainHeight
  exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (dirCost_nonneg D)

/-! ## 6. `star_inequality` Without `abs_mainHeight_add_remainder_le` (F04 / IC-2) -/

/-- Direct derivation of `star_inequality` over `Q` from `integral_forms_long`, `short_forms`,
`0 ≤ mainHeight`, `n ≤ d`, and `(1 - 4 / b2) * d ≤ n` (`4 / b2 ≤ 1 / 2`), with zero `|mainHeight|`
or `|R|` bound (eliminating `ShortAndEnough.abs_mainHeight_add_remainder_le` and `have crude`). -/
theorem star_inequality_without_crude
    (d n m R mainHeight L delta V b2 log1p_b2 budget logB : Q)
    (hLong : d * (mainHeight - 3 * L) ≤ V + 2 * delta)
    (hV : V ≤ n * (mainHeight - m * R + L))
    (hH0 : 0 ≤ mainHeight)
    (hL0 : 0 ≤ L)
    (hLog1p0 : 0 ≤ log1p_b2)
    (hBudget0 : 0 ≤ budget)
    (hn_le_d : n ≤ d)
    (hBig : (1 - (4 : Q) / b2) * d ≤ n)
    (hb2_half : (4 : Q) / b2 ≤ (1 : Q) / 2)
    (hb2_pos : 0 < b2)
    (hd_pos : 0 < d)
    (hDelta : delta ≤ 5 * d * log1p_b2 * budget)
    (hScale : 2 * (4 * L + 10 * log1p_b2 * budget) ≤ logB ^ 2 * budget) :
    0 < n ∧
      d ≤ 2 * n ∧
      m * R ≤ 2 * (4 * L + 10 * log1p_b2 * budget) ∧
      m * R ≤ logB ^ 2 * budget := by
  have _hb2_ratio_pos : 0 < (4 : Q) / b2 := q_div_pos (by decide : (0 : Q) < 4) hb2_pos
  have hHalfLe : (1 : Q) / 2 ≤ 1 - (4 : Q) / b2 := by
    have hSub := q_sub_le_sub (Rat.le_refl (a := (1 : Q))) hb2_half
    have hOneHalf : (1 : Q) - (1 : Q) / 2 = (1 : Q) / 2 := by with_unfolding_all decide
    rwa [hOneHalf] at hSub
  have hHalfD : ((1 : Q) / 2) * d ≤ n :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hHalfLe (Rat.le_of_lt hd_pos)) hBig
  have hd_le_2n : d ≤ 2 * n := by
    have hm := Rat.mul_le_mul_of_nonneg_left hHalfD (by decide : (0 : Q) ≤ 2)
    have hTwoHalf : 2 * (((1 : Q) / 2) * d) = d := by
      rw [← Rat.mul_assoc]
      have h2 : (2 : Q) * ((1 : Q) / 2) = 1 := by with_unfolding_all decide
      rw [h2, Rat.one_mul]
    rwa [hTwoHalf] at hm
  have hn_pos : 0 < n := by
    have h2n_pos : 0 < 2 * n := q_lt_of_lt_of_le hd_pos hd_le_2n
    exact (Rat.mul_pos_iff_of_pos_left (by decide : (0 : Q) < 2)).mp h2n_pos
  -- Coupled elimination of `V` and `mainHeight`
  have hComb1 : d * (mainHeight - 3 * L) ≤ n * (mainHeight - m * R + L) + 2 * delta :=
    Rat.le_trans hLong (Rat.add_le_add_right.mpr hV)
  have hHL_nonneg : 0 ≤ mainHeight + L := Rat.add_nonneg hH0 hL0
  have hnH_le_dH : n * (mainHeight + L) ≤ d * (mainHeight + L) :=
    Rat.mul_le_mul_of_nonneg_right hn_le_d hHL_nonneg
  have hRhsSplit : n * (mainHeight - m * R + L) = n * (mainHeight + L) - n * (m * R) := by
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-(m * R)) L, ← Rat.add_assoc,
      Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
  have hComb2 : d * (mainHeight - 3 * L) ≤ d * (mainHeight + L) - n * (m * R) + 2 * delta := by
    rw [hRhsSplit] at hComb1
    exact Rat.le_trans hComb1
      (Rat.add_le_add_right.mpr (q_sub_le_sub hnH_le_dH Rat.le_refl))
  have hMove : d * (mainHeight - 3 * L) + n * (m * R) ≤ d * (mainHeight + L) + 2 * delta := by
    have hm := (Rat.add_le_add_right (c := n * (m * R))).mpr hComb2
    have hSimp : (d * (mainHeight + L) - n * (m * R) + 2 * delta) + n * (m * R) =
        d * (mainHeight + L) + 2 * delta := by
      rw [Rat.add_assoc, Rat.add_comm (2 * delta), ← Rat.add_assoc, Rat.sub_add_cancel]
    rwa [hSimp] at hm
  have hCancelH : n * (m * R) ≤ d * (4 * L) + 2 * delta := by
    have hm := (Rat.add_le_add_left (c := -(d * mainHeight) + d * (3 * L))).mpr hMove
    have hLhsEq : (-(d * mainHeight) + d * (3 * L)) + (d * (mainHeight - 3 * L) + n * (m * R)) =
        n * (m * R) := by
      rw [q_mul_sub, Rat.sub_eq_add_neg,
        ← Rat.add_assoc (-(d * mainHeight) + d * (3 * L)) (d * mainHeight + -(d * (3 * L))) (n * (m * R))]
      have hZero : (-(d * mainHeight) + d * (3 * L)) + (d * mainHeight + -(d * (3 * L))) = 0 := by
        rw [Rat.add_assoc (-(d * mainHeight)) (d * (3 * L)),
          ← Rat.add_assoc (d * (3 * L)) (d * mainHeight),
          Rat.add_comm (d * (3 * L)) (d * mainHeight),
          Rat.add_assoc (d * mainHeight) (d * (3 * L)),
          Rat.add_neg_cancel, q_add_zero, Rat.neg_add_cancel]
      rw [hZero, q_zero_add]
    have hRhsEq : (-(d * mainHeight) + d * (3 * L)) + (d * (mainHeight + L) + 2 * delta) =
        d * (4 * L) + 2 * delta := by
      rw [Rat.mul_add,
        ← Rat.add_assoc (-(d * mainHeight) + d * (3 * L)) (d * mainHeight + d * L) (2 * delta)]
      have hMid : (-(d * mainHeight) + d * (3 * L)) + (d * mainHeight + d * L) = d * (4 * L) := by
        rw [Rat.add_comm (-(d * mainHeight)) (d * (3 * L)),
          Rat.add_assoc (d * (3 * L)) (-(d * mainHeight)) (d * mainHeight + d * L),
          ← Rat.add_assoc (-(d * mainHeight)) (d * mainHeight) (d * L),
          Rat.neg_add_cancel, q_zero_add, ← Rat.mul_add]
        have hL4 : 3 * L + L = 4 * L := by
          calc 3 * L + L = 3 * L + 1 * L := by rw [Rat.one_mul]
            _ = (3 + 1) * L := (Rat.add_mul 3 1 L).symm
            _ = 4 * L := by rw [(by norm_cast : (3 : Q) + 1 = 4)]
        rw [hL4]
      rw [hMid]
    rwa [hLhsEq, hRhsEq] at hm
  let E : Q := 4 * L + 10 * log1p_b2 * budget
  have h2Delta : 2 * delta ≤ d * (10 * log1p_b2 * budget) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hDelta (by decide : (0 : Q) ≤ 2)
    have hEq : 2 * (5 * d * log1p_b2 * budget) = d * (10 * log1p_b2 * budget) := by
      simp only [Rat.mul_assoc]
      rw [← Rat.mul_assoc 2 5 _, (by with_unfolding_all decide : (2 : Q) * 5 = 10),
        q_mul_left_comm 10 d _]
    exact hEq ▸ hm
  have hnmR_le_dE : n * (m * R) ≤ d * E := by
    have hm := Rat.le_trans hCancelH (Rat.add_le_add_left.mpr h2Delta)
    rwa [← Rat.mul_add] at hm
  have hE0 : 0 ≤ E :=
    Rat.add_nonneg (Rat.mul_nonneg (by decide : (0 : Q) ≤ 4) hL0)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Q) ≤ 10) hLog1p0) hBudget0)
  have hdE_le : d * E ≤ n * (2 * E) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hd_le_2n hE0
    rwa [Rat.mul_comm 2 n, Rat.mul_assoc] at hm
  have hmR_le_2E : m * R ≤ 2 * E :=
    Rat.le_of_mul_le_mul_left (Rat.le_trans hnmR_le_dE hdE_le) hn_pos
  exact ⟨hn_pos, hd_le_2n, hmR_le_2E, Rat.le_trans hmR_le_2E hScale⟩

/-- Instantiation of `star_inequality_without_crude` directly on `(D : AdmissibleEndgameData)`,
using the unconditionally derived `mainHeight_nonneg D`. -/
theorem AdmissibleEndgameData.star_inequality_of_data
    (D : AdmissibleEndgameData) (n delta V : Q)
    (hLong : (D.rowDim : Q) * (D.mainHeight - 3 * (D.logB * D.budget)) ≤ V + 2 * delta)
    (hV : V ≤ n * (D.mainHeight - (D.m : Q) * D.remainder + (D.logB * D.budget)))
    (hn_le_d : n ≤ (D.rowDim : Q))
    (hBig : (1 - (4 : Q) / D.bSq) * (D.rowDim : Q) ≤ n)
    (hDelta : delta ≤ 5 * (D.rowDim : Q) * D.log1p_b2 * D.budget) :
    0 < n ∧
      (D.rowDim : Q) ≤ 2 * n ∧
      (D.m : Q) * D.remainder ≤
        2 * (4 * (D.logB * D.budget) + 10 * D.log1p_b2 * D.budget) ∧
      (D.m : Q) * D.remainder ≤ D.logB ^ 2 * D.budget :=
  star_inequality_without_crude
    (D.rowDim : Q) n (D.m : Q) D.remainder D.mainHeight (D.logB * D.budget) delta V
    D.bSq D.log1p_b2 D.budget D.logB
    hLong hV (mainHeight_nonneg D) (Rat.mul_nonneg D.logB_nonneg D.budget_nonneg)
    D.log1p_b2_nonneg D.budget_nonneg hn_le_d hBig D.four_div_bSq_le_half D.bSq_pos
    (Rat.natCast_pos.mpr D.rowDim_pos) hDelta D.star_budget_scale

/-! ## 7. Route 1B (`n = d`) Obstructions: `IsSpread` Hyperplane Countermodel & Translate Blowup (F05 / IC-2) -/

/-- Exact `d`-dimensional rational vector space `Q^d`. -/
abbrev Vec (d : Nat) : Type := Fin d → Q

def zeroVec (d : Nat) : Vec d := fun _ => 0

def scaleVec {d : Nat} (c : Q) (v : Vec d) : Vec d := fun i => c * v i

/-- Standard basis vector `e_i ∈ Q^d`. -/
def basisVec (d : Nat) (i : Fin d) : Vec d :=
  fun j => if j = i then 1 else 0

/-- The `d - 1` coordinate inclusions `c ↦ c • e_s` (`0 ≤ s < d - 1`) into `{v ∈ Q^d | v_{d-1} = 0}`. -/
def coordIncl (d : Nat) (s : Fin (d - 1)) (c : Q) : Vec d :=
  scaleVec c (basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩)

/-- Canonical `d - 1` spanning generators of the coordinate hyperplane `{v ∈ Q^d | v_{d-1} = 0}`. -/
def hyperplaneGen (d : Nat) : Fin (d - 1) → Vec d :=
  fun s => coordIncl d s 1

/-- Exact rational linear combination `∑_{j : Fin k} coeff j • gen j`. -/
def linComb {d k : Nat} (coeff : Fin k → Q) (gen : Fin k → Vec d) : Vec d :=
  fun i => finSum (fun j : Fin k => coeff j * gen j i)

/-- Genuine linear-subspace membership `v ∈ span_Q(gen)`. -/
def inSpan {d k : Nat} (gen : Fin k → Vec d) (v : Vec d) : Prop :=
  ∃ coeff : Fin k → Q, v = linComb coeff gen

/-- Constructive search on `Fin n`, returning either a subtype witness or pointwise negation. -/
def findFin : {n : Nat} → (P : Fin n → Prop) → (∀ i, Decidable (P i)) →
    PSum {i : Fin n // P i} (∀ i : Fin n, ¬ P i)
  | 0, _, _ => PSum.inr (fun i => nomatch i)
  | n + 1, P, dec =>
    if hLast : P ⟨n, Nat.lt_succ_self n⟩ then
      PSum.inl ⟨⟨n, Nat.lt_succ_self n⟩, hLast⟩
    else
      match findFin (fun i : Fin n => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => dec ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | PSum.inl ⟨⟨idx, hlt⟩, hp⟩ =>
        PSum.inl ⟨⟨idx, Nat.lt_succ_of_lt hlt⟩, hp⟩
      | PSum.inr hNone =>
        PSum.inr (fun i => by
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with hEq | hlt
          · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hEq
            rw [hi]
            exact hLast
          · exact hNone ⟨i.val, hlt⟩)

instance decForallFin {n : Nat} (P : Fin n → Prop) [dec : ∀ i, Decidable (P i)] :
    Decidable (∀ i : Fin n, P i) := by
  match findFin (fun i => ¬ P i) (fun i => inferInstance) with
  | PSum.inl ⟨i, hnp⟩ =>
    exact isFalse (fun hAll => hnp (hAll i))
  | PSum.inr hAllNotNot =>
    exact isTrue (fun i => Decidable.of_not_not (hAllNotNot i))

instance decEqVec {d : Nat} : DecidableEq (Vec d) := fun u v =>
  if h : ∀ i : Fin d, u i = v i then
    isTrue (funext h)
  else
    isFalse (fun hEq => h (fun i => congrFun hEq i))

/-- Monotone index map skipping pivot column `p : Fin (k + 1)`. -/
def skipFin {k : Nat} (p : Fin (k + 1)) (j : Fin k) : Fin (k + 1) :=
  if j.val < p.val then
    ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  else
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem finSum_split_at {k : Nat} (p : Fin (k + 1)) (f : Fin (k + 1) → Q) :
    finSum f = f p + finSum (fun j : Fin k => f (skipFin p j)) := by
  induction k with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hp
    simp [finSum]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p.isLt) with hEq | hlt
    · have hp : p = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hEq
      subst hp
      rw [finSum_succ f]
      have hCongr : finSum (fun j : Fin (m + 1) =>
          f (skipFin ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j)) =
          finSum (fun i : Fin (m + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply finSum_congr
        intro j
        unfold skipFin
        simp [j.isLt]
      rw [hCongr, Rat.add_comm]
    · let p' : Fin (m + 1) := ⟨p.val, hlt⟩
      rw [finSum_succ f, finSum_succ (fun j : Fin (m + 1) => f (skipFin p j))]
      have ihApp := ih p' (fun i : Fin (m + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have hpEq : f ⟨p'.val, Nat.lt_succ_of_lt p'.isLt⟩ = f p := by
        congr 1
      rw [ihApp, hpEq]
      have hHead : finSum (fun i : Fin m =>
          f (skipFin p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
          finSum (fun j : Fin m => f ⟨(skipFin p' j).val, Nat.lt_succ_of_lt (skipFin p' j).isLt⟩) := by
        apply finSum_congr
        intro j
        unfold skipFin
        by_cases hj : j.val < p.val
        · simp [p', hj]
        · simp [p', hj]
      have hTail : f (skipFin p ⟨m, Nat.lt_succ_self m⟩) = f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
        unfold skipFin
        have hNotLt : ¬ (m < p.val) := by omega
        simp [hNotLt]
      rw [hHead, hTail, Rat.add_assoc]

/-- Pivot / Schur-complement elimination equivalence at a nonzero coordinate `g_p(i0) ≠ 0`:
for any vector `v`, `v ∈ span(gen)` iff `v - (v(i0) / g_p(i0)) • g_p` lies in the span of the
`k` pivot-eliminated generators `j ↦ g_{skip(p,j)} - (g_{skip(p,j)}(i0) / g_p(i0)) • g_p`. -/
theorem inSpan_pivot_elim_iff {d k : Nat}
    (gen : Fin (k + 1) → Vec d) (p : Fin (k + 1)) (i0 : Fin d)
    (hp : gen p i0 ≠ 0) (v : Vec d) :
    let gen' : Fin k → Vec d := fun j i =>
      gen (skipFin p j) i - (gen (skipFin p j) i0 / gen p i0) * gen p i
    let v' : Vec d := fun i => v i - (v i0 / gen p i0) * gen p i
    inSpan gen v ↔ inSpan gen' v' := by
  intro gen' v'
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j => c (skipFin p j), ?_⟩
    funext i
    have hSplitI := finSum_split_at p (fun q => c q * gen q i)
    have hSplitI0 := finSum_split_at p (fun q => c q * gen q i0)
    dsimp only [v', gen', linComb]
    rw [hSplitI, hSplitI0]
    -- Simplify `(c p * gen p i0 + S0) / gen p i0` to `c p + S0 / gen p i0`
    let S0 : Q := finSum (fun j : Fin k => c (skipFin p j) * gen (skipFin p j) i0)
    have hDivAdd : (c p * gen p i0 + S0) / gen p i0 = c p + S0 / gen p i0 := by
      rw [Rat.div_def, Rat.add_mul, Rat.mul_assoc (c p), Rat.mul_inv_cancel _ hp,
        Rat.mul_one, ← Rat.div_def]
    change (c p * gen p i + finSum (fun j : Fin k => c (skipFin p j) * gen (skipFin p j) i)) -
        ((c p * gen p i0 + S0) / gen p i0) * gen p i =
      finSum (fun j : Fin k =>
        c (skipFin p j) * (gen (skipFin p j) i - (gen (skipFin p j) i0 / gen p i0) * gen p i))
    rw [hDivAdd, Rat.add_mul, Rat.sub_eq_add_neg, Rat.neg_add,
      ← Rat.add_assoc, q_add_right_comm (c p * gen p i),
      Rat.add_neg_cancel, q_zero_add]
    have hS0Mul : -((S0 / gen p i0) * gen p i) =
        finSum (fun j : Fin k =>
          -(c (skipFin p j) * ((gen (skipFin p j) i0 / gen p i0) * gen p i))) := by
      have h1 : (S0 / gen p i0) * gen p i =
          finSum (fun j : Fin k =>
            c (skipFin p j) * ((gen (skipFin p j) i0 / gen p i0) * gen p i)) := by
        dsimp only [S0]
        rw [Rat.div_def, ← finSum_mul_right, ← finSum_mul_right]
        apply finSum_congr
        intro j
        rw [Rat.div_def,
          Rat.mul_assoc (c (skipFin p j)) (gen (skipFin p j) i0) (gen p i0)⁻¹,
          Rat.mul_assoc (c (skipFin p j)) (gen (skipFin p j) i0 * (gen p i0)⁻¹) (gen p i)]
      rw [h1]
      calc -(finSum (fun j : Fin k =>
              c (skipFin p j) * ((gen (skipFin p j) i0 / gen p i0) * gen p i)))
          = (-1 : Q) * finSum (fun j : Fin k =>
              c (skipFin p j) * ((gen (skipFin p j) i0 / gen p i0) * gen p i)) := by
              rw [Rat.neg_mul, Rat.one_mul]
        _ = finSum (fun j : Fin k =>
              (-1 : Q) * (c (skipFin p j) * ((gen (skipFin p j) i0 / gen p i0) * gen p i))) :=
              (finSum_mul_left _ _).symm
        _ = finSum (fun j : Fin k =>
              -(c (skipFin p j) * ((gen (skipFin p j) i0 / gen p i0) * gen p i))) := by
              apply finSum_congr
              intro j
              rw [Rat.neg_mul, Rat.one_mul]
    rw [hS0Mul, ← finSum_add]
    apply finSum_congr
    intro j
    rw [q_mul_sub, Rat.sub_eq_add_neg]
  · rintro ⟨c', hc'⟩
    -- Reconstruct full coefficient vector on `Fin (k + 1)`
    let cp : Q := v i0 / gen p i0 -
      finSum (fun j : Fin k => c' j * (gen (skipFin p j) i0 / gen p i0))
    let cFull : Fin (k + 1) → Q := fun q =>
      if hEq : q = p then cp
      else
        if hlt : q.val < p.val then
          c' ⟨q.val, by omega⟩
        else
          c' ⟨q.val - 1, by
            have hne : q.val ≠ p.val := fun he => hEq (Fin.ext he)
            omega⟩
    have hcFull_p : cFull p = cp := by simp [cFull]
    have hcFull_skip : ∀ j : Fin k, cFull (skipFin p j) = c' j := by
      intro j
      unfold skipFin cFull
      by_cases hj : j.val < p.val
      · have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)) ≠ p := by
          intro he
          have hv : j.val = p.val := congrArg Fin.val he
          omega
        simp [hj, hne]
      · have hne : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (k + 1)) ≠ p := by
          intro he
          have hv : j.val + 1 = p.val := congrArg Fin.val he
          omega
        have hNotLt : ¬ (j.val + 1 < p.val) := by omega
        simp [hj, hne, hNotLt]
    refine ⟨cFull, ?_⟩
    funext i
    dsimp only [linComb]
    rw [finSum_split_at p, hcFull_p]
    have hRestCongr : finSum (fun j : Fin k => cFull (skipFin p j) * gen (skipFin p j) i) =
        finSum (fun j : Fin k => c' j * gen (skipFin p j) i) := by
      apply finSum_congr
      intro j
      rw [hcFull_skip j]
    rw [hRestCongr]
    have hvi := congrFun hc' i
    dsimp only [v', gen', linComb] at hvi
    -- Expand `cp * gen p i + ∑ c' j * gen(skip p j) i`
    dsimp only [cp]
    rw [q_sub_mul, ← finSum_mul_right]
    have hSubSum : (v i0 / gen p i0) * gen p i -
        finSum (fun j : Fin k => (c' j * (gen (skipFin p j) i0 / gen p i0)) * gen p i) +
        finSum (fun j : Fin k => c' j * gen (skipFin p j) i) =
        (v i0 / gen p i0) * gen p i +
          finSum (fun j : Fin k =>
            c' j * (gen (skipFin p j) i - (gen (skipFin p j) i0 / gen p i0) * gen p i)) := by
      have hNeg : -(finSum (fun j : Fin k =>
            (c' j * (gen (skipFin p j) i0 / gen p i0)) * gen p i)) =
          finSum (fun j : Fin k =>
            -(c' j * ((gen (skipFin p j) i0 / gen p i0) * gen p i))) := by
        calc -(finSum (fun j : Fin k =>
                (c' j * (gen (skipFin p j) i0 / gen p i0)) * gen p i))
            = (-1 : Q) * finSum (fun j : Fin k =>
                (c' j * (gen (skipFin p j) i0 / gen p i0)) * gen p i) := by
                rw [Rat.neg_mul, Rat.one_mul]
          _ = finSum (fun j : Fin k =>
                (-1 : Q) * ((c' j * (gen (skipFin p j) i0 / gen p i0)) * gen p i)) :=
                (finSum_mul_left _ _).symm
          _ = finSum (fun j : Fin k =>
                -(c' j * ((gen (skipFin p j) i0 / gen p i0) * gen p i))) := by
                apply finSum_congr
                intro j
                rw [Rat.neg_mul, Rat.one_mul, Rat.mul_assoc]
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, hNeg, ← finSum_add]
      congr 1
      apply finSum_congr
      intro j
      rw [Rat.add_comm, q_mul_sub, ← Rat.sub_eq_add_neg]
    rw [hSubSum, ← hvi, Rat.add_comm, Rat.sub_add_cancel]

/-- Constructive Gaussian-elimination decision procedure for `inSpan gen v` over `Q^d`
(zero `Classical.choice`). -/
def decideInSpan {d : Nat} : {k : Nat} → (gen : Fin k → Vec d) → (v : Vec d) →
    Decidable (inSpan gen v)
  | 0, gen, v =>
    if hv : v = zeroVec d then
      isTrue (Exists.intro (fun i : Fin 0 => nomatch i) (by rw [hv]; rfl))
    else
      isFalse (by
        rintro ⟨coeff, hEq⟩
        exact hv hEq)
  | k + 1, gen, v =>
    let p0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
    match findFin (fun i : Fin d => gen p0 i ≠ 0) (fun _ => inferInstance) with
    | PSum.inl ⟨i0, hp0⟩ =>
      let gen' : Fin k → Vec d := fun j i =>
        gen (skipFin p0 j) i - (gen (skipFin p0 j) i0 / gen p0 i0) * gen p0 i
      let v' : Vec d := fun i => v i - (v i0 / gen p0 i0) * gen p0 i
      match decideInSpan gen' v' with
      | isTrue hIn => isTrue ((inSpan_pivot_elim_iff gen p0 i0 hp0 v).mpr hIn)
      | isFalse hOut => isFalse (fun h => hOut ((inSpan_pivot_elim_iff gen p0 i0 hp0 v).mp h))
    | PSum.inr hAllZero =>
      let rest : Fin k → Vec d := fun j => gen (skipFin p0 j)
      have hZeroIff : inSpan gen v ↔ inSpan rest v := by
        constructor
        · rintro ⟨c, rfl⟩
          refine ⟨fun j => c (skipFin p0 j), ?_⟩
          funext i
          dsimp only [linComb, rest]
          rw [finSum_split_at p0]
          have hg0 : gen p0 i = 0 := Decidable.of_not_not (hAllZero i)
          rw [hg0, Rat.mul_zero, q_zero_add]
        · rintro ⟨c', rfl⟩
          let cFull : Fin (k + 1) → Q := fun q =>
            if hq : q.val = 0 then 0 else c' ⟨q.val - 1, by omega⟩
          refine ⟨cFull, ?_⟩
          funext i
          dsimp only [linComb, rest]
          rw [finSum_split_at p0]
          have hc0 : cFull p0 = 0 := by simp [cFull, p0]
          rw [hc0, Rat.zero_mul, q_zero_add]
          apply finSum_congr
          intro j
          have hSkip : cFull (skipFin p0 j) = c' j := by
            unfold skipFin cFull
            simp [p0]
          rw [hSkip]
      match decideInSpan rest v with
      | isTrue hIn => isTrue (hZeroIff.mpr hIn)
      | isFalse hOut => isFalse (fun h => hOut (hZeroIff.mp h))

instance instDecidableInSpan {d k : Nat} (gen : Fin k → Vec d) (v : Vec d) :
    Decidable (inSpan gen v) :=
  decideInSpan gen v

/-- Exact dimension (`0` or `1`) of the preimage `(coordIncl d s)⁻¹(span_Q(gen)) ≤ Q^1`. -/
def preimageDim {d k : Nat} (gen : Fin k → Vec d) (s : Fin (d - 1)) : Nat :=
  if inSpan gen (basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩) then 1 else 0

/-- Justification of `preimageDim`: `coordIncl d s c ∈ span(gen)` holds for all `c : Q` when
`e_s ∈ span(gen)` (`preimageDim = 1`), and holds only at `c = 0` when `e_s ∉ span(gen)`
(`preimageDim = 0`). -/
theorem coordIncl_preimage_dichotomy {d k : Nat} (gen : Fin k → Vec d) (s : Fin (d - 1)) :
    (inSpan gen (basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩) →
      preimageDim gen s = 1 ∧ ∀ c : Q, inSpan gen (coordIncl d s c)) ∧
    (¬ inSpan gen (basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩) →
      preimageDim gen s = 0 ∧ ∀ c : Q, inSpan gen (coordIncl d s c) → c = 0) := by
  constructor
  · intro hIn
    refine ⟨by unfold preimageDim; simp [hIn], ?_⟩
    intro c
    rcases hIn with ⟨coeff, hEq⟩
    refine ⟨fun j => c * coeff j, ?_⟩
    funext i
    unfold coordIncl scaleVec linComb
    rw [hEq]
    dsimp only [linComb]
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j
    rw [Rat.mul_assoc]
  · intro hNotIn
    refine ⟨by unfold preimageDim; simp [hNotIn], ?_⟩
    intro c hcIn
    by_cases hc0 : c = 0
    · exact hc0
    · exfalso
      apply hNotIn
      rcases hcIn with ⟨coeff, hEq⟩
      refine ⟨fun j => c⁻¹ * coeff j, ?_⟩
      funext i
      have hi := congrFun hEq i
      unfold coordIncl scaleVec linComb at hi
      dsimp only [linComb]
      have hMulInv :
          c⁻¹ * (c * basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩ i) =
            basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩ i := by
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hc0, Rat.one_mul]
      rw [← hMulInv, hi, ← finSum_mul_left]
      apply finSum_congr
      intro j
      rw [Rat.mul_assoc]

/-- Constructive Steinitz / rational-pivot rank lower bound over `Q`: if the first `m`
standard basis vectors of `Q^d` (`m ≤ d`) lie in `span_Q(gen)` for `gen : Fin k → Vec d`,
then `m ≤ k`. -/
theorem basis_inSpan_le_num_generators {d m : Nat} (hm : m ≤ d) :
    ∀ {k : Nat} (gen : Fin k → Vec d),
      (∀ s : Fin m, inSpan gen (basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt hm⟩)) →
      m ≤ k := by
  induction m with
  | zero =>
    intro k _ _
    exact Nat.zero_le k
  | succ m' ih =>
    intro k gen hAll
    let iLast : Fin d := ⟨m', Nat.lt_of_succ_le hm⟩
    have hLastIn : inSpan gen (basisVec d iLast) := hAll ⟨m', Nat.lt_succ_self m'⟩
    -- At least one generator has a nonzero entry at `iLast`
    have hColWitness : PSum {p : Fin k // gen p iLast ≠ 0} False := by
      match findFin (fun p : Fin k => gen p iLast ≠ 0) (fun _ => inferInstance) with
      | PSum.inl w => exact PSum.inl w
      | PSum.inr hZeroCols =>
        exfalso
        rcases hLastIn with ⟨cLast, hEqLast⟩
        have hVal := congrFun hEqLast iLast
        have hOne : basisVec d iLast iLast = 1 := by simp [basisVec]
        have hZeroSum : linComb cLast gen iLast = 0 := by
          unfold linComb
          apply finSum_eq_zero
          intro j
          have hj0 : gen j iLast = 0 := Decidable.of_not_not (hZeroCols j)
          rw [hj0, Rat.mul_zero]
        rw [hOne, hZeroSum] at hVal
        exact (by decide : (1 : Q) ≠ 0) hVal
    match k, gen, hAll, hLastIn, hColWitness with
    | 0, _, _, _, PSum.inl ⟨p, _⟩ => exact nomatch p
    | _, _, _, _, PSum.inr hFalse => exact False.elim hFalse
    | k' + 1, gen, hAll, _, PSum.inl ⟨p, hp⟩ =>
      let gen' : Fin k' → Vec d := fun j i =>
        gen (skipFin p j) i - (gen (skipFin p j) iLast / gen p iLast) * gen p i
      have hm' : m' ≤ d := Nat.le_of_succ_le hm
      have hPrevIn : ∀ s : Fin m',
          inSpan gen' (basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt hm'⟩) := by
        intro s
        let is : Fin d := ⟨s.val, Nat.lt_of_lt_of_le s.isLt hm'⟩
        have hsIn : inSpan gen (basisVec d is) :=
          hAll ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
        have hEquiv := (inSpan_pivot_elim_iff gen p iLast hp (basisVec d is)).mp hsIn
        have hisZero : basisVec d is iLast = 0 := by
          unfold basisVec
          have hNe : iLast ≠ is := by
            intro he
            have hv : m' = s.val := congrArg Fin.val he
            omega
          simp [hNe]
        have hv'Eq : (fun i => basisVec d is i - (basisVec d is iLast / gen p iLast) * gen p i) =
            basisVec d is := by
          funext i
          rw [hisZero, Rat.div_def, Rat.zero_mul, Rat.zero_mul,
            Rat.sub_eq_add_neg, Rat.neg_zero, q_add_zero]
        rwa [hv'Eq] at hEquiv
      have hLe : m' ≤ k' := ih hm' gen' hPrevIn
      omega

theorem hyperplane_basis_rank_lower_bound {d k : Nat} (gen : Fin k → Vec d)
    (hAll : ∀ s : Fin (d - 1),
      inSpan gen (basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩)) :
    d - 1 ≤ k :=
  basis_inSpan_le_num_generators (Nat.sub_le d 1) gen hAll

/-- Route 1B Obstruction 1 (`IsSpread` Hyperplane Countermodel):
For every `d ≥ 2` and `η : Q` with `1 / (2 * d) ≤ η`:
1. Every linear subspace `span_Q(gen)` (`k ≤ d` generators) admits `s : Fin (d - 1)` satisfying
   the exact `OneDeterminant.IsSpread` bound `(preimageDim gen s : Q) ≤ ((1 + k / d) / 2 + η) * 1`.
2. Every linear combination of `hyperplaneGen d` (`coordIncl d s 1`, `0 ≤ s < d - 1`) satisfies
   `v_{d-1} = 0`.
3. The final basis vector `e_{d-1}` lies outside `span_Q(hyperplaneGen d)`, whose exact dimension
   is `d - 1 < d` (never reaching full rank `n = d`). -/
theorem isSpread_hyperplane_countermodel
    (d : Nat) (hd : 2 ≤ d) (η : Q) (hη : (1 : Q) / (2 * (d : Q)) ≤ η) :
    (∀ (k : Nat), k ≤ d → ∀ (gen : Fin k → Vec d),
      ∃ s : Fin (d - 1),
        (preimageDim gen s : Q) ≤ ((1 + (k : Q) / (d : Q)) / 2 + η) * 1) ∧
    (∀ coeff : Fin (d - 1) → Q,
      linComb coeff (hyperplaneGen d)
        ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hd) (by decide)⟩ = 0) ∧
    (¬ inSpan (hyperplaneGen d)
      (basisVec d ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hd) (by decide)⟩)) ∧
    (d - 1 < d ∧
      ∀ (k : Nat) (gen : Fin k → Vec d),
        (∀ s : Fin (d - 1), inSpan gen (hyperplaneGen d s)) → d - 1 ≤ k) := by
  have hdPos : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) hd
  have hdQPos : (0 : Q) < (d : Q) := Rat.natCast_pos.mpr hdPos
  have h2dQPos : (0 : Q) < 2 * (d : Q) := Rat.mul_pos (by decide : (0 : Q) < 2) hdQPos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk gen
    have _hk_le : (k : Q) ≤ (d : Q) := Rat.natCast_le_natCast.mpr hk
    match findFin
        (fun s : Fin (d - 1) =>
          ¬ inSpan gen (basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩))
        (fun _ => inferInstance) with
    | PSum.inl ⟨s, hNotIn⟩ =>
      refine ⟨s, ?_⟩
      have hp0 : preimageDim gen s = 0 := (coordIncl_preimage_dichotomy gen s).2 hNotIn |>.1
      rw [hp0, Rat.mul_one]
      have hTerm1 : 0 ≤ (1 + (k : Q) / (d : Q)) / 2 :=
        q_div_nonneg (Rat.add_nonneg (by decide : (0 : Q) ≤ 1)
          (q_div_nonneg Rat.natCast_nonneg hdQPos)) (by decide : (0 : Q) < 2)
      have hEta0 : 0 ≤ η :=
        Rat.le_trans (q_div_nonneg (by decide : (0 : Q) ≤ 1) h2dQPos) hη
      exact Rat.add_nonneg hTerm1 hEta0
    | PSum.inr hAllNotNot =>
      have hAllIn : ∀ s : Fin (d - 1),
          inSpan gen (basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩) :=
        fun s => Decidable.of_not_not (hAllNotNot s)
      have hRank : d - 1 ≤ k := hyperplane_basis_rank_lower_bound gen hAllIn
      let s0 : Fin (d - 1) := ⟨0, by omega⟩
      refine ⟨s0, ?_⟩
      have hp1 : preimageDim gen s0 = 1 :=
        (coordIncl_preimage_dichotomy gen s0).1 (hAllIn s0) |>.1
      rw [hp1, Rat.mul_one]
      -- From `d - 1 ≤ k`, deduce `(d - 1 : Q) ≤ k`, so `1 - 1 / d ≤ k / d`
      have hdSubEq : ((d - 1 : Nat) : Q) = (d : Q) - 1 := by
        have hdEq : (d - 1) + 1 = d := by omega
        have hCast : (((d - 1) + 1 : Nat) : Q) = (d : Q) := congrArg Nat.cast hdEq
        rw [Rat.natCast_add, Rat.natCast_ofNat] at hCast
        calc ((d - 1 : Nat) : Q) = (((d - 1 : Nat) : Q) + 1) - 1 := Rat.add_sub_cancel.symm
          _ = (d : Q) - 1 := by rw [hCast]
      have hSubLeK : (d : Q) - 1 ≤ (k : Q) := by
        rw [← hdSubEq]
        exact Rat.natCast_le_natCast.mpr hRank
      have hDivK : ((d : Q) - 1) / (d : Q) ≤ (k : Q) / (d : Q) :=
        q_div_le_div_right hSubLeK hdQPos
      have hSplitDiv : ((d : Q) - 1) / (d : Q) = 1 - (1 : Q) / (d : Q) := by
        rw [Rat.div_def, q_sub_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hdQPos), ← Rat.div_def]
      rw [hSplitDiv] at hDivK
      have hNumLe : 2 - (1 : Q) / (d : Q) ≤ 1 + (k : Q) / (d : Q) := by
        have hm := (Rat.add_le_add_left (c := 1)).mpr hDivK
        have hTwo : (1 : Q) + (1 - (1 : Q) / (d : Q)) = 2 - (1 : Q) / (d : Q) := by
          rw [Rat.sub_eq_add_neg, ← Rat.add_assoc]
          have h11 : (1 : Q) + 1 = 2 := by with_unfolding_all decide
          rw [h11, ← Rat.sub_eq_add_neg]
        rwa [hTwo] at hm
      have hHalf : (2 - (1 : Q) / (d : Q)) / 2 ≤ (1 + (k : Q) / (d : Q)) / 2 :=
        q_div_le_div_right hNumLe (by decide : (0 : Q) < 2)
      have hHalfEq : (2 - (1 : Q) / (d : Q)) / 2 = 1 - (1 : Q) / (2 * (d : Q)) := by
        rw [Rat.div_def, q_sub_mul]
        have hTwoInv : (2 : Q) * (2 : Q)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
        have hDen : ((1 : Q) / (d : Q)) * (2 : Q)⁻¹ = (1 : Q) / (2 * (d : Q)) := by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
            Rat.inv_mul_rev, Rat.mul_comm (d : Q)⁻¹ (2 : Q)⁻¹]
        rw [hTwoInv, hDen]
      rw [hHalfEq] at hHalf
      have hSum := q_add_le_add hHalf hη
      have hOne : (1 - (1 : Q) / (2 * (d : Q))) + (1 : Q) / (2 * (d : Q)) = 1 :=
        Rat.sub_add_cancel
      rwa [hOne] at hSum
  · intro coeff
    unfold linComb
    apply finSum_eq_zero
    intro s
    unfold hyperplaneGen coordIncl scaleVec basisVec
    have hNe : (⟨d - 1, Nat.sub_lt hdPos (by decide)⟩ : Fin d) ≠
        ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩ := by
      intro he
      have hv : d - 1 = s.val := congrArg Fin.val he
      have hsLt := s.isLt
      omega
    simp [hNe]
  · intro hIn
    rcases hIn with ⟨coeff, hEq⟩
    let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hdPos (by decide)⟩
    have hVal := congrFun hEq lastIdx
    have hOne : basisVec d lastIdx lastIdx = 1 := by simp [basisVec]
    have hZero : linComb coeff (hyperplaneGen d) lastIdx = 0 := by
      unfold linComb
      apply finSum_eq_zero
      intro s
      unfold hyperplaneGen coordIncl scaleVec basisVec
      have hNe : lastIdx ≠ ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩ := by
        intro he
        have hv : d - 1 = s.val := congrArg Fin.val he
        have hsLt := s.isLt
        omega
      simp [hNe]
    rw [hOne, hZero] at hVal
    exact (by decide : (1 : Q) ≠ 0) hVal
  · refine ⟨Nat.sub_lt hdPos (by decide), ?_⟩
    intro k gen hSpanHyp
    apply hyperplane_basis_rank_lower_bound gen
    intro s
    have hEqBasis : hyperplaneGen d s =
        basisVec d ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.sub_le d 1)⟩ := by
      funext i
      unfold hyperplaneGen coordIncl scaleVec
      rw [Rat.one_mul]
    exact hEqBasis ▸ hSpanHyp s

/-- Route 1B Obstruction 2 (`IndexLe` Column-Translate Budget Overflow):
When `1 ≤ d - n ≤ numTranslates`, `(c * d) / bSq ≤ d - n`, and `bSq * (logB ^ 2) < c * colDim`
(`0 < d, bSq, budget, c`), the column-translate index bound `((numTranslates * colDim) / d) * budget`
strictly exceeds the `(logB ^ 2) * budget` target of `star_inequality`. -/
theorem full_rank_translate_index_blowup
    (d n bSq budget c numTranslates colDim logB : Q)
    (hd : 0 < d)
    (hbSq : 0 < bSq)
    (hBudget : 0 < budget)
    (hc : 0 < c)
    (hMissingPos : 1 ≤ d - n)
    (hTrans : d - n ≤ numTranslates)
    (hGap : (c * d) / bSq ≤ d - n)
    (hColDom : bSq * (logB ^ 2) < c * colDim) :
    (logB ^ 2) * budget < ((numTranslates * colDim) / d) * budget := by
  have _hTransPos : 0 < numTranslates :=
    q_lt_of_lt_of_le (by decide : (0 : Q) < 1) (Rat.le_trans hMissingPos hTrans)
  have hLhs0 : 0 ≤ bSq * (logB ^ 2) :=
    Rat.mul_nonneg (Rat.le_of_lt hbSq) (q_sq_nonneg logB)
  have hcColPos : 0 < c * colDim := q_lt_of_le_of_lt hLhs0 hColDom
  have hColPos : 0 < colDim := (Rat.mul_pos_iff_of_pos_left hc).mp hcColPos
  have hDivLe : (c * d) / bSq ≤ numTranslates := Rat.le_trans hGap hTrans
  have hcdLe : c * d ≤ numTranslates * bSq := (q_div_le_iff hbSq).mp hDivLe
  have hMulCol : (c * d) * colDim ≤ (numTranslates * bSq) * colDim :=
    Rat.mul_le_mul_of_nonneg_right hcdLe (Rat.le_of_lt hColPos)
  have hStrict1 : d * (bSq * (logB ^ 2)) < d * (c * colDim) :=
    Rat.mul_lt_mul_of_pos_left hColDom hd
  have hRearrMid : d * (c * colDim) = (c * d) * colDim := by
    rw [← Rat.mul_assoc, Rat.mul_comm d c]
  have hStrict2 : d * (bSq * (logB ^ 2)) < (numTranslates * bSq) * colDim :=
    q_lt_of_lt_of_le (hRearrMid ▸ hStrict1) hMulCol
  have hLhsRearr : d * (bSq * (logB ^ 2)) = bSq * (d * (logB ^ 2)) := by
    rw [← Rat.mul_assoc, Rat.mul_comm d bSq, Rat.mul_assoc]
  have hRhsRearr : (numTranslates * bSq) * colDim = bSq * (numTranslates * colDim) := by
    rw [Rat.mul_comm numTranslates bSq, Rat.mul_assoc]
  rw [hLhsRearr, hRhsRearr] at hStrict2
  have hdLogLt : d * (logB ^ 2) < numTranslates * colDim :=
    Rat.lt_of_mul_lt_mul_left hStrict2 (Rat.le_of_lt hbSq)
  have hLogLtDiv : logB ^ 2 < (numTranslates * colDim) / d :=
    (Rat.lt_div_iff' hd).mpr hdLogLt
  exact Rat.mul_lt_mul_of_pos_right hLogLtDiv hBudget

#print axioms exampleAdmissibleEndgameData_primeSum_thick_pos
#print axioms primeSum_term_eq_zero_of_gt
#print axioms primeSum_eq_zero_of_not_thick
#print axioms harmonicSum_four
#print axioms dyadic_harmonic_le
#print axioms harmonicSum_le_of_le_pow2
#print axioms scale_domination_polylog_dyadic
#print axioms scale_domination_polylog
#print axioms primeSum_le_nominalWeight_mul_logB
#print axioms jetSize_sub_primeSum_margin
#print axioms dirCost_nonneg
#print axioms mainHeight_nonneg
#print axioms star_inequality_without_crude
#print axioms AdmissibleEndgameData.star_inequality_of_data
#print axioms coordIncl_preimage_dichotomy
#print axioms basis_inSpan_le_num_generators
#print axioms hyperplane_basis_rank_lower_bound
#print axioms isSpread_hyperplane_countermodel
#print axioms full_rank_translate_index_blowup

end GRH.SeesawEndgame
