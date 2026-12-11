/-!
# CampaignB — augmented constant vs quotient observability (abstract, over ℚ)

AuthorityEffect: None. Init-only Lean 4 (checked under 4.35.0; 4.33.0 fence).

What is proved here, exactly:
* Scaling equivalence: for abstract nonnegative `Φ` (quotient distance) and
  `num` (augmented report size `‖dω‖+‖ℓω‖`), existence of `h > 0` with
  `h * Φ x ≤ num x` for all `x` is equivalent to existence of a finite `K`
  with `Φ x ≤ K * num x` for all `x`. No norm axioms beyond nonnegativity
  are needed for this equivalence; triangle/homogeneity/definiteness are
  what make `Φ` a quotient norm and `num` a seminorm in applications, and
  are *hypotheses of the application*, not proved here.
* A bound implies the kernel condition (`num x = 0 → Φ x = 0`).
* `‖dω‖ + ‖ℓω‖ = 0 ↔ ‖dω‖ = 0 ∧ ‖ℓω‖ = 0` given nonnegativity.
* A lift estimate `Φ ≤ r‖dω‖ + s‖ℓω‖` gives `K = max r s`.
* Counterexample family `Φ(x,y)=|x|+|y|`, `numₙ(x,y)=|x|/n+|y|`:
  kernel condition and a bound with `K = n` hold for every `n ≥ 1`, but no
  uniform `h > 0` works for all `n`. Algebraic injectivity per member does
  not give uniform visibility.
* A single invisible class (`Φ x > 0`, report `= 0`) kills every `h > 0`
  (the `H^k ≠ 0`, no-`ℓ` obstruction).

What is NOT proved here (conditional / supplied in REPORT_B.md):
finite-dimensional compactness giving a bound from the kernel condition for
a single complex; that any concrete `Φ` is a quotient norm; any expansion
statement for a geometric family.
-/


namespace CampaignB

variable {α : Type}

theorem rat_eq_num_div_den (h : Rat) : h = (h.num : Rat) / (h.den : Rat) := by
  cases h with
  | mk' num den den_nz reduced =>
    simp only [Rat.mk_eq_divInt, Rat.divInt_eq_div, Rat.intCast_natCast]

/-- Archimedean step, proved from `h = num/den`, `num ≥ 1`. -/
theorem exists_nat_gt_inv {h : Rat} (hh : 0 < h) :
    ∃ n : Nat, 1 ≤ n ∧ h⁻¹ < (n : Rat) := by
  refine ⟨h.den + 1, by omega, ?_⟩
  have hnum : 0 < h.num := by
    have h1 : 0 ≤ h.num := Rat.num_nonneg.mpr (by grind)
    have h2 : h.num ≠ 0 := by
      intro hc; rw [Rat.num_eq_zero] at hc; grind
    omega
  have hd : (0 : Rat) < h.den := Rat.natCast_pos.mpr (Rat.den_pos h)
  have hnumR : (1 : Rat) ≤ h.num := by
    have h3 : ((1 : Int) : Rat) ≤ (h.num : Rat) :=
      Rat.intCast_le_intCast.mpr hnum
    grind
  have hid : h * (h.den : Rat) = h.num := by
    have hd' : (h.den : Rat) ≠ 0 := by grind
    have e := congrArg (· * (h.den : Rat)) (rat_eq_num_div_den h)
    rw [Rat.div_mul_cancel hd'] at e
    exact e
  have hmul : (1 : Rat) < h * ((h.den + 1 : Nat) : Rat) := by
    have e1 : ((h.den + 1 : Nat) : Rat) = (h.den : Rat) + 1 := by
      rw [Rat.natCast_add]; grind
    rw [e1]
    have e2 : h * ((h.den : Rat) + 1) = h * (h.den : Rat) + h := by grind
    rw [e2, hid]; grind
  have hinv : (0 : Rat) < h⁻¹ := Rat.inv_pos.mpr hh
  have hlt := Rat.mul_lt_mul_of_pos_left hmul hinv
  have hh' : h ≠ 0 := by grind
  have e3 : h⁻¹ * (h * ((h.den + 1 : Nat) : Rat)) = ((h.den + 1 : Nat) : Rat) := by
    have e4 : h⁻¹ * (h * ((h.den + 1 : Nat) : Rat))
        = (h⁻¹ * h) * ((h.den + 1 : Nat) : Rat) := by grind
    rw [e4, Rat.inv_mul_cancel h hh']; grind
  rw [e3] at hlt
  grind

/-- Scaling equivalence: positive augmented constant iff finite
quotient-observability constant. -/
theorem pos_h_iff_finite_K (Φ num : α → Rat)
    (hΦ : ∀ x, 0 ≤ Φ x) (hnum : ∀ x, 0 ≤ num x) :
    (∃ h, 0 < h ∧ ∀ x, h * Φ x ≤ num x) ↔ ∃ K, ∀ x, Φ x ≤ K * num x := by
  constructor
  · rintro ⟨h, hh, hle⟩
    refine ⟨h⁻¹, fun x => ?_⟩
    have hinv : 0 ≤ h⁻¹ := by have := Rat.inv_pos.mpr hh; grind
    have h1 := Rat.mul_le_mul_of_nonneg_left (hle x) hinv
    have hh' : h ≠ 0 := by grind
    have e : h⁻¹ * (h * Φ x) = Φ x := by
      have e4 : h⁻¹ * (h * Φ x) = (h⁻¹ * h) * Φ x := by grind
      rw [e4, Rat.inv_mul_cancel h hh']; grind
    rw [e] at h1; exact h1
  · rintro ⟨K, hK⟩
    by_cases hKpos : 0 < K
    · refine ⟨K⁻¹, Rat.inv_pos.mpr hKpos, fun x => ?_⟩
      have hinv : 0 ≤ K⁻¹ := by have := Rat.inv_pos.mpr hKpos; grind
      have h1 := Rat.mul_le_mul_of_nonneg_left (hK x) hinv
      have hK' : K ≠ 0 := by grind
      have e : K⁻¹ * (K * num x) = num x := by
        have e4 : K⁻¹ * (K * num x) = (K⁻¹ * K) * num x := by grind
        rw [e4, Rat.inv_mul_cancel K hK']; grind
      rw [e] at h1; exact h1
    · refine ⟨1, by grind, fun x => ?_⟩
      have hKle : K ≤ 0 := by grind
      have h1 : K * num x ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_right hKle (hnum x); grind
      have h2 : Φ x ≤ 0 := by have := hK x; grind
      have h3 : Φ x = 0 := by have := hΦ x; grind
      rw [h3]; have := hnum x; grind

/-- A finite observability bound implies the kernel condition. -/
theorem bound_implies_kernel (Φ num : α → Rat) (hΦ : ∀ x, 0 ≤ Φ x)
    {K : Rat} (hK : ∀ x, Φ x ≤ K * num x) {x : α} (hx : num x = 0) :
    Φ x = 0 := by
  have h1 := hK x; rw [hx] at h1
  have h2 := hΦ x; grind

/-- The augmented report vanishes iff both parts vanish. -/
theorem aug_eq_zero_iff {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor <;> intro h <;> grind

/-- Lift estimate with constants `r, s` gives `K = max r s`. -/
theorem lift_bound (Φ d l : α → Rat) (hd : ∀ x, 0 ≤ d x) (hl : ∀ x, 0 ≤ l x)
    {r s : Rat} (h : ∀ x, Φ x ≤ r * d x + s * l x) :
    ∀ x, Φ x ≤ max r s * (d x + l x) := by
  intro x
  have hr : r ≤ max r s := by grind
  have hs : s ≤ max r s := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hr (hd x)
  have h2 := Rat.mul_le_mul_of_nonneg_right hs (hl x)
  have h3 := h x
  have e : max r s * (d x + l x) = max r s * d x + max r s * l x := by grind
  rw [e]; grind

/-- One invisible class kills every positive constant (no-`ℓ`, `H^k ≠ 0`). -/
theorem invisible_kills_h (Φ num : α → Rat) {x : α}
    (hpos : 0 < Φ x) (hzero : num x = 0) :
    ¬ ∃ h, 0 < h ∧ ∀ y, h * Φ y ≤ num y := by
  rintro ⟨h, hh, hle⟩
  have h1 := hle x; rw [hzero] at h1
  have h2 : 0 < h * Φ x := Rat.mul_pos hh hpos
  grind

/-! ## Counterexample family: kernel + bound per `n`, no uniform `h` -/

def Φblock (p : Rat × Rat) : Rat := p.1.abs + p.2.abs

def numBlock (n : Nat) (p : Rat × Rat) : Rat := p.1.abs / (n : Rat) + p.2.abs

theorem Φblock_nonneg (p : Rat × Rat) : 0 ≤ Φblock p := by
  have h1 : 0 ≤ p.1.abs := Rat.abs_nonneg
  have h2 : 0 ≤ p.2.abs := Rat.abs_nonneg
  unfold Φblock; grind

theorem numBlock_nonneg {n : Nat} (hn : 1 ≤ n) (p : Rat × Rat) :
    0 ≤ numBlock n p := by
  have hn' : (0 : Rat) < n := Rat.natCast_pos.mpr (by omega)
  have h1 : 0 ≤ p.1.abs := Rat.abs_nonneg
  have h2 : 0 ≤ p.2.abs := Rat.abs_nonneg
  have hinv : 0 ≤ (n : Rat)⁻¹ := by have := Rat.inv_pos.mpr hn'; grind
  have h3 := Rat.mul_le_mul_of_nonneg_left h1 hinv
  unfold numBlock; grind

/-- Kernel condition holds for every `n ≥ 1`. -/
theorem numBlock_kernel {n : Nat} (hn : 1 ≤ n) {p : Rat × Rat}
    (h : numBlock n p = 0) : Φblock p = 0 := by
  have hn' : (0 : Rat) < n := Rat.natCast_pos.mpr (by omega)
  have hnn := numBlock_nonneg hn p
  have h1 : 0 ≤ p.1.abs := Rat.abs_nonneg
  have h2 : 0 ≤ p.2.abs := Rat.abs_nonneg
  have hinv : 0 ≤ (n : Rat)⁻¹ := by have := Rat.inv_pos.mpr hn'; grind
  have h3 := Rat.mul_le_mul_of_nonneg_left h1 hinv
  unfold numBlock at h
  have hparts : p.1.abs / (n : Rat) = 0 ∧ p.2.abs = 0 := by grind
  have hx : p.1.abs = 0 := by
    have hn'' : (n : Rat) ≠ 0 := by grind
    have e := congrArg (· * (n : Rat)) hparts.1
    rw [Rat.div_mul_cancel hn''] at e
    grind
  unfold Φblock; grind

/-- A bound holds for every `n ≥ 1`, with `K = n`. -/
theorem numBlock_bound {n : Nat} (hn : 1 ≤ n) (p : Rat × Rat) :
    Φblock p ≤ (n : Rat) * numBlock n p := by
  have hn' : (0 : Rat) < n := Rat.natCast_pos.mpr (by omega)
  have hn1 : (1 : Rat) ≤ n := by
    have h3 : ((1 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn
    grind
  have h2 : 0 ≤ p.2.abs := Rat.abs_nonneg
  have hle : p.2.abs ≤ (n : Rat) * p.2.abs := by
    have := Rat.mul_le_mul_of_nonneg_right hn1 h2; grind
  have hn'' : (n : Rat) ≠ 0 := by grind
  have e : (n : Rat) * numBlock n p = p.1.abs + (n : Rat) * p.2.abs := by
    unfold numBlock
    have e1 : (n : Rat) * (p.1.abs / (n : Rat) + p.2.abs)
        = (n : Rat) * (p.1.abs / (n : Rat)) + (n : Rat) * p.2.abs := by grind
    rw [e1]
    have e2 : (n : Rat) * (p.1.abs / (n : Rat)) = p.1.abs := by
      have e3 : (n : Rat) * (p.1.abs / (n : Rat))
          = p.1.abs / (n : Rat) * (n : Rat) := by grind
      rw [e3, Rat.div_mul_cancel hn'']
    rw [e2]
  rw [e]; unfold Φblock; grind

/-- No uniform `h > 0` across the family, although every member satisfies
the kernel condition and a finite bound. Uniformity is the content. -/
theorem no_uniform_h :
    ¬ ∃ h, 0 < h ∧ ∀ n : Nat, 1 ≤ n → ∀ p : Rat × Rat,
      h * Φblock p ≤ numBlock n p := by
  rintro ⟨h, hh, hle⟩
  obtain ⟨n, hn1, hn⟩ := exists_nat_gt_inv hh
  have hw := hle n hn1 (1, 0)
  have hn' : (0 : Rat) < n := Rat.natCast_pos.mpr (by omega)
  have hΦw : Φblock (1, 0) = 1 := by
    unfold Φblock
    have e1 : (1 : Rat).abs = 1 := by decide
    have e2 : (0 : Rat).abs = 0 := by decide
    simp only [e1, e2]; grind
  have hnumw : numBlock n (1, 0) = 1 / (n : Rat) := by
    unfold numBlock
    have e1 : (1 : Rat).abs = 1 := by decide
    have e2 : (0 : Rat).abs = 0 := by decide
    simp only [e1, e2]; grind
  rw [hΦw, hnumw] at hw
  -- hw : h * 1 ≤ 1 / n and hn : h⁻¹ < n, so 1 = h * h⁻¹ < h * n ≤ 1.
  have hmul : h * (n : Rat) ≤ 1 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hw (by grind : (0:Rat) ≤ n)
    have hn'' : (n : Rat) ≠ 0 := by grind
    have e : (1 / (n : Rat)) * (n : Rat) = 1 := Rat.div_mul_cancel hn''
    rw [e] at h1
    have e2 : h * 1 * (n : Rat) = h * (n : Rat) := by grind
    rw [e2] at h1; exact h1
  have hlt : (1 : Rat) < h * (n : Rat) := by
    have h1 := Rat.mul_lt_mul_of_pos_left hn hh
    have hh' : h ≠ 0 := by grind
    rw [Rat.mul_inv_cancel h hh'] at h1
    exact h1
  grind

/-- Direct-sum block with unscaled channels: `Φ = num`, so `K = 1`, `h = 1`
(per-block content of PO §7.7's `K = 1`, `dim H¹ = N` example; the
dimension count is verified in Python, not here). -/
theorem block_K_one (p : Rat × Rat) :
    Φblock p ≤ 1 * (p.1.abs + p.2.abs) := by unfold Φblock; grind

end CampaignB

#print axioms CampaignB.exists_nat_gt_inv
#print axioms CampaignB.pos_h_iff_finite_K
#print axioms CampaignB.bound_implies_kernel
#print axioms CampaignB.aug_eq_zero_iff
#print axioms CampaignB.lift_bound
#print axioms CampaignB.invisible_kills_h
#print axioms CampaignB.numBlock_kernel
#print axioms CampaignB.numBlock_bound
#print axioms CampaignB.no_uniform_h
#print axioms CampaignB.block_K_one
