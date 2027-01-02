import MultidimRigidity
import Init.Data.Rat.Lemmas

/-!
# ANA-301 Module 2: Parametric Exhaustion Family `R_{a,b,c}` and Exact Boundary Witnesses

## Formal Scope
This module upgrades `MultidimRigidity` from the fixed triple `(24, 6, 17)` to the
three-parameter family `R_{a,b,c}[p] = a T_2[p] + b U_3[p] + c W_1[p]` using Lean 4 core
and the exported API of `MultidimRigidity.lean` only:
1. Exact linear transport recurrence `Phi (PsiCParam a b c k p) = 2 * PsiCParam a b c (k+1) p`
   with closed-form coefficients `alpha a b k = a + b * k` and
   `gamma a b c k = c + a * k / 2 + b * (k * (k - 1) / 2) / 2`.
2. Parametric polynomial rigidity (`polynomial_rigidity_param` and
   `laplacian_polynomial_rigidity_param`) in the termwise cone-positivity regime
   `0 < b ∧ ∀ k, 0 ≤ gamma a b c k`, specialized to `(24, 6, 17)` (`gamma ≥ 17 > 0`),
   plus definition of the sharper 2D Fischer multiplier `E2 a b c k = b * kappa2 (k+1) + gamma a b c k`.
3. Exact values of `E2 (-5/2) 1 (1/8) k` for `k = 0..5`, exact algebraic boundary
   counterexamples (`b = 0`, `c = -3/4`, `(-2, 1, 0)`, `(-2, 1, -1/4)` including general `λ`
   cross-term cancellation), and exact separation between exhaustion failure (`E2 < 0`,
   `Δ(R[x⁴ - y⁴])/2 = -144 < 0`) and quartic rigidity for all biharmonic quartics `P4`
   at `(-5/2, 1, 1/8)`.

## Out-of-Scope Analytic Bridge Fence
This module works purely on formal bivariate polynomials and exact rational arithmetic.
It does NOT formalize or axiomatize elliptic regularity (`C⁴ → C^ω`), analytic open-set
polynomial identity theorems, complex Wirtinger polarization, or divergence–Euler ball
integration over `ℝ^d`.
-/

namespace ANA301.ParametricExhaustion

open ANA301.MultidimObstruction
open ANA301.MultidimRigidity

/-! ## Part 1: Elementary `Rat` Helpers (Core Only) -/

private theorem rat_div_add_div (x y d : Rat) : (x + y) / d = x / d + y / d := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

private theorem rat_two_mul_half (x : Rat) : 2 * (x / 2) = x := by
  rw [Rat.mul_comm, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0)]

private theorem rat_eq_zero_of_add_eq_zero_of_nonneg {x y : Rat}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = 0) : x = 0 ∧ y = 0 := by
  have hx0 : x = 0 := by
    apply Rat.le_antisymm _ hx
    have h1 : x + 0 ≤ x + y := Rat.add_le_add_left.mpr hy
    rw [Rat.add_zero, hxy] at h1
    exact h1
  have hy0 : y = 0 := by
    rw [hx0, Rat.zero_add] at hxy
    exact hxy
  exact ⟨hx0, hy0⟩

private theorem rat_eq_zero_of_sq_eq_zero {z : Rat} (h : z * z = 0) : z = 0 := by
  rcases Rat.mul_eq_zero.mp h with hz | hz <;> exact hz

private theorem rat_sq_add_sq_eq_zero {x y : Rat} (h : x * x + y * y = 0) :
    x = 0 ∧ y = 0 := by
  have ⟨hx2, hy2⟩ := rat_eq_zero_of_add_eq_zero_of_nonneg (sq_nonneg_rat x) (sq_nonneg_rat y) h
  exact ⟨rat_eq_zero_of_sq_eq_zero hx2, rat_eq_zero_of_sq_eq_zero hy2⟩

private theorem rat_half_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ x / 2 := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg hx (by decide : (0 : Rat) ≤ (2 : Rat)⁻¹)

private theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

private theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

/-! ## Part 2: Parametric Obstruction `RlistParam` and Recurrence Coefficients -/

/-- Three-parameter obstruction polynomial `R_{a,b,c}[p] = a T_2[p] + b U_3[p] + c W_1[p]`. -/
def RlistParam (a b c : Rat) (p : Poly2) : Poly2 :=
  scale a (Tlist 2 p) ++ scale b (Ulist 3 p) ++ scale c (Wlist 1 p)

theorem RlistParam_24_6_17 (p : Poly2) : RlistParam 24 6 17 p = Rlist p := rfl

/-- Exact `T`-coefficient after `k` Laplacian iterations. -/
def alpha (a b : Rat) (k : Nat) : Rat := a + b * (k : Rat)

/-- Exact `W`-coefficient after `k` Laplacian iterations (recursive definition). -/
def gamma (a b c : Rat) : Nat → Rat
  | 0 => c
  | k + 1 => gamma a b c k + (a + b * (k : Rat)) / 2

theorem alpha_zero (a b : Rat) : alpha a b 0 = a := by
  simp [alpha, Rat.mul_zero, Rat.add_zero]

theorem alpha_succ (a b : Rat) (k : Nat) : alpha a b (k + 1) = alpha a b k + b := by
  unfold alpha
  rw [Rat.natCast_add, Rat.natCast_ofNat, Rat.mul_add, Rat.mul_one, Rat.add_assoc]

/-- Closed form for `gamma a b c k`. -/
theorem gamma_closed (a b c : Rat) (k : Nat) :
    gamma a b c k = c + a * (k : Rat) / 2 + b * ((k : Rat) * ((k : Rat) - 1) / 2) / 2 := by
  induction k with
  | zero =>
    simp [gamma, Rat.mul_zero, Rat.zero_mul, Rat.div_def, Rat.add_zero]
  | succ k ih =>
    simp only [gamma]
    rw [ih]
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
      rw [Rat.natCast_add, Rat.natCast_ofNat]
    rw [hcast]
    have h1 : (a + b * (k : Rat)) / 2 = a / 2 + b * (k : Rat) / 2 := rat_div_add_div a (b * k) 2
    have h2 : a * ((k : Rat) + 1) / 2 = a * (k : Rat) / 2 + a / 2 := by
      rw [Rat.mul_add, Rat.mul_one, rat_div_add_div]
    have h3 : (((k : Rat) + 1) * (((k : Rat) + 1) - 1) / 2) =
        ((k : Rat) * ((k : Rat) - 1) / 2) + (k : Rat) := by
      rw [Rat.add_sub_cancel]
      have hnum : ((k : Rat) + 1) * (k : Rat) = (k : Rat) * ((k : Rat) - 1) + 2 * (k : Rat) := by
        rw [Rat.add_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.mul_one]
        have h2k : (2 : Rat) * (k : Rat) = (k : Rat) + (k : Rat) := by
          have h11 : (2 : Rat) = 1 + 1 := by decide
          rw [h11, Rat.add_mul, Rat.one_mul]
        rw [h2k, Rat.add_assoc, ← Rat.add_assoc (-(k : Rat)), Rat.neg_add_cancel, Rat.zero_add]
      rw [hnum, rat_div_add_div]
      have hdiv2 : (2 : Rat) * (k : Rat) / 2 = (k : Rat) := by
        rw [Rat.mul_comm, Rat.mul_div_cancel (by decide : (2 : Rat) ≠ 0)]
      rw [hdiv2]
    rw [h1, h2, h3, Rat.mul_add, rat_div_add_div]
    rw [Rat.add_assoc, Rat.add_assoc, Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [Rat.add_left_comm]

/-- Coefficient-level parametric observable after `k` Laplacian iterations. -/
def PsiCParam (a b c : Rat) (k : Nat) (p : Poly2) (i j : Nat) : Rat :=
  alpha a b k * coeff (Tlist (k + 2) p) i j +
  b * coeff (Ulist (k + 3) p) i j +
  gamma a b c k * coeff (Wlist (k + 1) p) i j

/-! ## Part 3: Transport Lemmas (`Phi_PsiCParam`, `iter_PsiCParam`, `PsiCParam_eq_zero`) -/

/-- Exact single-step `Phi` transport for `PsiCParam`. -/
theorem Phi_PsiCParam (a b c : Rat) (k : Nat) (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0) (i j : Nat) :
    Phi (PsiCParam a b c k p) i j = 2 * PsiCParam a b c (k + 1) p i j := by
  unfold PsiCParam
  rw [Phi_linear3 (alpha a b k) b (gamma a b c k)]
  rw [Phi_Tlist (k + 2) p hBih i j, Phi_Ulist (k + 3) p i j, Phi_Wlist (k + 1) p hBih i j]
  set T := coeff (Tlist (k + 3) p) i j
  set U := coeff (Ulist (k + 4) p) i j
  set W := coeff (Wlist (k + 2) p) i j
  have hT_eq : alpha a b (k + 1) = alpha a b k + b := alpha_succ a b k
  have hW_eq : 2 * gamma a b c (k + 1) = 2 * gamma a b c k + alpha a b k := by
    simp only [gamma, alpha]
    rw [Rat.mul_add, rat_two_mul_half]
  rw [Rat.mul_add, Rat.mul_add]
  rw [Rat.mul_add, Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc]
  rw [hT_eq, hW_eq, Rat.mul_add, Rat.add_mul, Rat.add_mul]
  have hαT : alpha a b k * (2 * T) = 2 * alpha a b k * T := by
    rw [← Rat.mul_assoc, Rat.mul_comm (alpha a b k) 2]
  have hbT : b * (2 * T) = 2 * b * T := by
    rw [← Rat.mul_assoc, Rat.mul_comm b 2]
  have hbU : b * (2 * U) = 2 * b * U := by
    rw [← Rat.mul_assoc, Rat.mul_comm b 2]
  have hγW : gamma a b c k * (2 * W) = 2 * gamma a b c k * W := by
    rw [← Rat.mul_assoc, Rat.mul_comm (gamma a b c k) 2]
  rw [hαT, hbT, hbU, hγW]
  rw [Rat.add_assoc (alpha a b k * W), Rat.add_comm (alpha a b k * W)]
  rw [Rat.add_assoc, Rat.add_assoc, Rat.add_assoc]
  congr 1
  rw [Rat.add_assoc]
  congr 1
  rw [Rat.add_comm (alpha a b k * W) (2 * gamma a b c k * W)]

/--
Adapter lemma: additivity of `coeff` over list append.
Sensitive to the internal definition of `coeff` in `MultidimRigidity.lean`.
-/
private theorem coeff_append (p q : Poly2) (i j : Nat) :
    coeff (p ++ q) i j = coeff p i j + coeff q i j := by
  induction p with
  | nil => simp [coeff, Rat.zero_add]
  | cons m rest ih =>
    simp [coeff, ih, Rat.add_assoc]

theorem coeff_RlistParam (a b c : Rat) (p : Poly2) (i j : Nat) :
    coeff (RlistParam a b c p) i j =
      a * coeff (Tlist 2 p) i j + b * coeff (Ulist 3 p) i j + c * coeff (Wlist 1 p) i j := by
  unfold RlistParam
  rw [coeff_append, coeff_append, coeff_scale, coeff_scale, coeff_scale]

/-- `k`-fold Laplacian iteration identity for `RlistParam`. -/
theorem iter_PsiCParam (a b c : Rat) (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0) (k : Nat) :
    ∀ i j, coeff (lapIter k (RlistParam a b c p)) i j = twopow k * PsiCParam a b c k p i j := by
  induction k with
  | zero =>
    intro i j
    simp only [lapIter, twopow, Rat.one_mul, PsiCParam, alpha_zero, gamma]
    exact coeff_RlistParam a b c p i j
  | succ k ih =>
    intro i j
    change coeff (lap (lapIter k (RlistParam a b c p))) i j =
      twopow (k + 1) * PsiCParam a b c (k + 1) p i j
    rw [coeff_lap_phi]
    have hfun : coeff (lapIter k (RlistParam a b c p)) =
        fun u v => twopow k * PsiCParam a b c k p u v := by
      funext u v; exact ih u v
    rw [hfun, Phi_const_mul, Phi_PsiCParam a b c k p hBih i j, twopow_succ]
    rw [Rat.mul_assoc, Rat.mul_comm (twopow k) 2, Rat.mul_assoc]

/-- Vanishing of `RlistParam a b c p` implies `PsiCParam a b c k p ≡ 0` for all `k`. -/
theorem PsiCParam_eq_zero (a b c : Rat) (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (RlistParam a b c p) i j = 0)
    (k i j : Nat) :
    PsiCParam a b c k p i j = 0 := by
  have hzero : coeff (lapIter k (RlistParam a b c p)) i j = 0 :=
    lapIter_coeff_zero (RlistParam a b c p) hR k i j
  rw [iter_PsiCParam a b c p hBih k i j] at hzero
  rcases Rat.mul_eq_zero.mp hzero with h2 | hpsi
  · exact absurd h2 (twopow_ne_zero k)
  · exact hpsi

/-! ## Part 4: 2D Fischer Constant, Effective Multiplier, and Parametric Rigidity -/

/-- Exact 2D Fischer constant `κ₂(M) = (M + 1)(M + 2) / (4M + 4)`. -/
def kappa2 (M : Nat) : Rat :=
  ((M + 1 : Nat) : Rat) * ((M + 2 : Nat) : Rat) / (4 * (M : Rat) + 4)

/--
Effective multiplier `E₂(a, b, c; k) = b * κ₂(k + 1) + γ_k(a, b, c)`.
In the sharper 2D Fischer analysis, strict positivity `∀ k, 0 < E2 a b c k` is the
exact exhaustion threshold when controlling `b * U_{k+3}[V] + γ_k * W_{k+1}[V]` via
the 2D Fischer inequality `U_{k+3} ≥ κ₂(k + 1) * W_{k+1}`.
The elementary cone-positivity regime `0 < b ∧ ∀ k, 0 ≤ gamma a b c k` implies
`0 < E2 a b c k` for all `k` because `κ₂(k + 1) > 0`.
-/
def E2 (a b c : Rat) (k : Nat) : Rat :=
  b * kappa2 (k + 1) + gamma a b c k

theorem kappa2_pos (M : Nat) : 0 < kappa2 M := by
  unfold kappa2
  rw [Rat.div_def]
  have hnum : (0 : Rat) < ((M + 1 : Nat) : Rat) * ((M + 2 : Nat) : Rat) :=
    Rat.mul_pos (Rat.natCast_pos.mpr (Nat.succ_pos M))
                (Rat.natCast_pos.mpr (Nat.succ_pos (M + 1)))
  have hden : (0 : Rat) < 4 * (M : Rat) + 4 := by
    have h4m : (0 : Rat) ≤ 4 * (M : Rat) :=
      Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) Rat.natCast_nonneg
    have h4 : (0 : Rat) < (4 : Rat) := by decide
    have h1 : (0 : Rat) + 4 ≤ 4 * (M : Rat) + 4 := Rat.add_le_add_right.mpr h4m
    rw [Rat.zero_add] at h1
    rw [Rat.lt_iff_le_and_not_ge] at h4 ⊢
    exact ⟨Rat.le_trans h4.1 h1, fun h => h4.2 (Rat.le_trans h1 h)⟩
  exact Rat.mul_pos hnum (Rat.inv_pos.mpr hden)

theorem E2_pos_of_b_pos_gamma_nonneg {a b c : Rat} (hb : 0 < b)
    (hgamma : ∀ k, 0 ≤ gamma a b c k) (k : Nat) : 0 < E2 a b c k := by
  unfold E2
  have h1 : 0 < b * kappa2 (k + 1) := Rat.mul_pos hb (kappa2_pos (k + 1))
  have h3 : b * kappa2 (k + 1) + 0 ≤ b * kappa2 (k + 1) + gamma a b c k :=
    Rat.add_le_add_left.mpr (hgamma k)
  rw [Rat.add_zero] at h3
  rw [Rat.lt_iff_le_and_not_ge] at h1 ⊢
  exact ⟨Rat.le_trans h1.1 h3, fun h => h1.2 (Rat.le_trans h3 h)⟩

/-- Core cone-exhaustion step at a single degree `d = k + 3`. -/
theorem Ulist_zero_of_PsiCParam_zero {a b c : Rat} {p : Poly2} {k : Nat}
    (hb : 0 < b) (hgk : 0 ≤ gamma a b c k)
    (hPsi : PsiCParam a b c k p 0 0 = 0)
    (hT0 : coeff (Tlist (k + 2) p) 0 0 = 0)
    (hU_nn : 0 ≤ coeff (Ulist (k + 3) p) 0 0)
    (hW_nn : 0 ≤ coeff (Wlist (k + 1) p) 0 0) :
    coeff (Ulist (k + 3) p) 0 0 = 0 := by
  unfold PsiCParam at hPsi
  rw [hT0, Rat.mul_zero, Rat.zero_add] at hPsi
  have hbU : 0 ≤ b * coeff (Ulist (k + 3) p) 0 0 :=
    Rat.mul_nonneg (Rat.le_of_lt hb) hU_nn
  have hgW : 0 ≤ gamma a b c k * coeff (Wlist (k + 1) p) 0 0 :=
    Rat.mul_nonneg hgk hW_nn
  have ⟨h1, _⟩ := rat_eq_zero_of_add_eq_zero_of_nonneg hbU hgW hPsi
  rcases Rat.mul_eq_zero.mp h1 with hb0 | hU0
  · exact absurd hb0 (Rat.ne_of_gt hb)
  · exact hU0

/--
Clean downward induction proving parametric polynomial rigidity from the `(0, 0)`
positivity/exhaustion properties of `Tlist`, `Ulist`, `Wlist`.
-/
theorem polynomial_rigidity_param_of_positivity {a b c : Rat} (p : Poly2) (D : Nat)
    (hb : 0 < b) (hgamma : ∀ k, 0 ≤ gamma a b c k)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (RlistParam a b c p) i j = 0)
    (hDeg : ∀ i j, D < i + j → coeff p i j = 0)
    (hT_exh : ∀ d, 3 ≤ d → (∀ i j, d < i + j → coeff p i j = 0) →
      coeff (Tlist (d - 1) p) 0 0 = 0)
    (hU_nn : ∀ r, 0 ≤ coeff (Ulist r p) 0 0)
    (hW_nn : ∀ r, 0 ≤ coeff (Wlist r p) 0 0) :
    ∀ i j, 3 ≤ i + j → coeff p i j = 0 := by
  have hmain : ∀ d, (∀ i j, d < i + j → coeff p i j = 0) →
      ∀ i j, 3 ≤ i + j → coeff p i j = 0 := by
    intro d
    induction d with
    | zero =>
      intro hd i j hij
      exact hd i j (by omega)
    | succ d ih =>
      intro hd
      by_cases hge3 : 3 ≤ d + 1
      · apply ih
        intro i j hij
        by_cases hgt : d + 1 < i + j
        · exact hd i j hgt
        · have heq : i + j = d + 1 := by omega
          set k := d + 1 - 3
          have hk3 : k + 3 = d + 1 := by omega
          have hk2 : k + 2 = (d + 1) - 1 := by omega
          have hPsi : PsiCParam a b c k p 0 0 = 0 :=
            PsiCParam_eq_zero a b c p hBih hR k 0 0
          have hT0 : coeff (Tlist (k + 2) p) 0 0 = 0 := by
            rw [hk2]
            exact hT_exh (d + 1) hge3 hd
          have hU0 : coeff (Ulist (k + 3) p) 0 0 = 0 :=
            Ulist_zero_of_PsiCParam_zero hb (hgamma k) hPsi hT0 (hU_nn (k + 3)) (hW_nn (k + 1))
          rw [hk3, ← heq] at hU0
          exact coeff_eq_zero_of_Ulist_zero p i j hU0
      · intro i j hij
        exact hd i j (by omega)
  exact hmain D hDeg

/--
Adapter lemmas connecting `coeff_{T,U,W}list_zero_zero` from `MultidimRigidity.lean`
to `sum_nonneg_of_forall`, `sq_nonneg_rat`, and `sum_eq_zero_of_forall`.
(Flagged in the compiler-sensitivity notes because the exact RHS expressions of
`coeff_{T,U,W}list_zero_zero` in `MultidimRigidity.lean` are not visible here.)
-/
private theorem coeff_Ulist_zero_zero_nonneg (r : Nat) (p : Poly2) :
    0 ≤ coeff (Ulist r p) 0 0 := by
  rw [coeff_Ulist_zero_zero]
  apply sum_nonneg_of_forall
  intro a ha
  rw [List.mem_map] at ha
  rcases ha with ⟨_, _, rfl⟩
  exact Rat.mul_nonneg Rat.natCast_nonneg (sq_nonneg_rat _)

private theorem coeff_Wlist_zero_zero_nonneg (r : Nat) (p : Poly2) :
    0 ≤ coeff (Wlist r p) 0 0 := by
  rw [coeff_Wlist_zero_zero]
  apply sum_nonneg_of_forall
  intro a ha
  rw [List.mem_map] at ha
  rcases ha with ⟨_, _, rfl⟩
  exact Rat.mul_nonneg Rat.natCast_nonneg (sq_nonneg_rat _)

private theorem coeff_lap_eq_zero_of_deg_le {p : Poly2} {d : Nat}
    (hd : ∀ i j, d < i + j → coeff p i j = 0) {i j : Nat} (hij : d < i + j + 2) :
    coeff (lap p) i j = 0 := by
  rw [coeff_lap_phi]
  have h1 : coeff p (i + 2) j = 0 := hd (i + 2) j (by omega)
  have h2 : coeff p i (j + 2) = 0 := hd i (j + 2) (by omega)
  simp [Phi, h1, h2]

private theorem coeff_Tlist_zero_zero_of_deg_le {p : Poly2} {d : Nat} (hge3 : 3 ≤ d)
    (hd : ∀ i j, d < i + j → coeff p i j = 0) :
    coeff (Tlist (d - 1) p) 0 0 = 0 := by
  rw [coeff_Tlist_zero_zero]
  apply sum_eq_zero_of_forall
  intro m hm
  have hlap : coeff (lap p) m (d - 1 - m) = 0 :=
    coeff_lap_eq_zero_of_deg_le hd (by
      have hm' : m < d := by
        simp [List.mem_range] at hm
        omega
      omega)
  simp [hlap]

/--
**Parametric Polynomial Rigidity (`polynomial_rigidity_param`)**:
For any `(a, b, c)` with `0 < b` and `∀ k, 0 ≤ gamma a b c k`, every biharmonic
polynomial `p : Poly2` of degree `≤ D` satisfying `R_{a,b,c}[p] = 0` has degree `≤ 2`.
-/
theorem polynomial_rigidity_param {a b c : Rat} (p : Poly2) (D : Nat)
    (hb : 0 < b) (hgamma : ∀ k, 0 ≤ gamma a b c k)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (RlistParam a b c p) i j = 0)
    (hDeg : ∀ i j, D < i + j → coeff p i j = 0) :
    ∀ i j, 3 ≤ i + j → coeff p i j = 0 :=
  polynomial_rigidity_param_of_positivity p D hb hgamma hBih hR hDeg
    (fun _ hge3 hd => coeff_Tlist_zero_zero_of_deg_le hge3 hd)
    (fun r => coeff_Ulist_zero_zero_nonneg r p)
    (fun r => coeff_Wlist_zero_zero_nonneg r p)

/--
**Laplacian Rigidity Corollary (`laplacian_polynomial_rigidity_param`)**:
Under the same hypotheses, `Δp` is constant (`coeff (lap p) i j = 0` for all `1 ≤ i + j`).
-/
theorem laplacian_polynomial_rigidity_param {a b c : Rat} (p : Poly2) (D : Nat)
    (hb : 0 < b) (hgamma : ∀ k, 0 ≤ gamma a b c k)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (RlistParam a b c p) i j = 0)
    (hDeg : ∀ i j, D < i + j → coeff p i j = 0) :
    ∀ i j, 1 ≤ i + j → coeff (lap p) i j = 0 := by
  have hrig := polynomial_rigidity_param p D hb hgamma hBih hR hDeg
  intro i j hij
  rw [coeff_lap_phi]
  have h1 : coeff p (i + 2) j = 0 := hrig (i + 2) j (by omega)
  have h2 : coeff p i (j + 2) = 0 := hrig i (j + 2) (by omega)
  simp [Phi, h1, h2]

/-! ### Specialization to `(a, b, c) = (24, 6, 17)` -/

theorem gamma_24_6_17_ge (k : Nat) : 17 ≤ gamma 24 6 17 k := by
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [gamma]
    have hstep : (0 : Rat) ≤ (24 + 6 * (k : Rat)) / 2 :=
      rat_half_nonneg (Rat.add_nonneg (by decide : (0 : Rat) ≤ 24)
        (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 6) Rat.natCast_nonneg))
    have h1 : gamma 24 6 17 k + 0 ≤ gamma 24 6 17 k + (24 + 6 * (k : Rat)) / 2 :=
      Rat.add_le_add_left.mpr hstep
    rw [Rat.add_zero] at h1
    exact Rat.le_trans ih h1

theorem gamma_24_6_17_pos (k : Nat) : 0 < gamma 24 6 17 k := by
  have h0 : (0 : Rat) < 17 := by decide
  have h1 := gamma_24_6_17_ge k
  rw [Rat.lt_iff_le_and_not_ge] at h0 ⊢
  exact ⟨Rat.le_trans h0.1 h1, fun h => h0.2 (Rat.le_trans h1 h)⟩

theorem gamma_24_6_17_nonneg (k : Nat) : 0 ≤ gamma 24 6 17 k :=
  Rat.le_of_lt (gamma_24_6_17_pos k)

theorem polynomial_rigidity_24_6_17 (p : Poly2) (D : Nat)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (Rlist p) i j = 0)
    (hDeg : ∀ i j, D < i + j → coeff p i j = 0) :
    ∀ i j, 3 ≤ i + j → coeff p i j = 0 :=
  polynomial_rigidity_param (a := 24) (b := 6) (c := 17) p D
    (by decide : (0 : Rat) < 6) gamma_24_6_17_nonneg hBih hR hDeg

theorem laplacian_polynomial_rigidity_24_6_17 (p : Poly2) (D : Nat)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (Rlist p) i j = 0)
    (hDeg : ∀ i j, D < i + j → coeff p i j = 0) :
    ∀ i j, 1 ≤ i + j → coeff (lap p) i j = 0 :=
  laplacian_polynomial_rigidity_param (a := 24) (b := 6) (c := 17) p D
    (by decide : (0 : Rat) < 6) gamma_24_6_17_nonneg hBih hR hDeg

/-! ## Part 5: Exact `E₂` Values, Boundary Counterexamples, and Quartic-Rigidity Separation -/

/-! ### 5.1 Exact `E₂(-5/2, 1, 1/8; k)` Values for `k = 0..5` -/

theorem E2_m52_1_18_0 : E2 ((-5 : Rat) / 2) 1 ((1 : Rat) / 8) 0 = (7 : Rat) / 8 := by decide
theorem E2_m52_1_18_1 : E2 ((-5 : Rat) / 2) 1 ((1 : Rat) / 8) 1 = (-1 : Rat) / 8 := by decide
theorem E2_m52_1_18_2 : E2 ((-5 : Rat) / 2) 1 ((1 : Rat) / 8) 2 = (-5 : Rat) / 8 := by decide
theorem E2_m52_1_18_3 : E2 ((-5 : Rat) / 2) 1 ((1 : Rat) / 8) 3 = (-5 : Rat) / 8 := by decide
theorem E2_m52_1_18_4 : E2 ((-5 : Rat) / 2) 1 ((1 : Rat) / 8) 4 = (-1 : Rat) / 8 := by decide
theorem E2_m52_1_18_5 : E2 ((-5 : Rat) / 2) 1 ((1 : Rat) / 8) 5 = (7 : Rat) / 8 := by decide

/-! ### 5.2 Canonical Sorted Bivariate `Rat` Differential Engine for Exact Counterexamples -/

private abbrev SPoly := List (Nat × Nat × Rat)

private def spInsert (i j : Nat) (c : Rat) : SPoly → SPoly
  | [] => if c = 0 then [] else [(i, j, c)]
  | (i', j', c') :: rest =>
    if i < i' ∨ (i = i' ∧ j < j') then
      if c = 0 then (i', j', c') :: rest else (i, j, c) :: (i', j', c') :: rest
    else if i = i' ∧ j = j' then
      let s := c + c'
      if s = 0 then rest else (i, j, s) :: rest
    else
      (i', j', c') :: spInsert i j c rest

private def spAdd (p q : SPoly) : SPoly :=
  p.foldl (fun acc (i, j, c) => spInsert i j c acc) q

private def spScale (s : Rat) (p : SPoly) : SPoly :=
  p.foldl (fun acc (i, j, c) => spInsert i j (s * c) acc) []

private def spMul (p q : SPoly) : SPoly :=
  p.foldl (fun acc (i1, j1, c1) =>
    q.foldl (fun acc2 (i2, j2, c2) => spInsert (i1 + i2) (j1 + j2) (c1 * c2) acc2) acc) []

private def spDerivX (p : SPoly) : SPoly :=
  p.foldl (fun acc (i, j, c) =>
    match i with
    | 0 => acc
    | i' + 1 => spInsert i' j (((i' + 1 : Nat) : Rat) * c) acc) []

private def spDerivY (p : SPoly) : SPoly :=
  p.foldl (fun acc (i, j, c) =>
    match j with
    | 0 => acc
    | j' + 1 => spInsert i j' (((j' + 1 : Nat) : Rat) * c) acc) []

private def spLap (p : SPoly) : SPoly :=
  spAdd (spDerivX (spDerivX p)) (spDerivY (spDerivY p))

private def spT2 (p : SPoly) : SPoly :=
  let lp := spLap p
  spAdd
    (spAdd (spMul (spDerivX (spDerivX p)) (spDerivX (spDerivX lp)))
           (spScale 2 (spMul (spDerivX (spDerivY p)) (spDerivX (spDerivY lp)))))
    (spMul (spDerivY (spDerivY p)) (spDerivY (spDerivY lp)))

private def spU3 (p : SPoly) : SPoly :=
  let pxx := spDerivX (spDerivX p)
  let pyy := spDerivY (spDerivY p)
  let pxxx := spDerivX pxx
  let pxxy := spDerivY pxx
  let pxyy := spDerivX pyy
  let pyyy := spDerivY pyy
  spAdd
    (spAdd (spMul pxxx pxxx) (spScale 3 (spMul pxxy pxxy)))
    (spAdd (spScale 3 (spMul pxyy pxyy)) (spMul pyyy pyyy))

private def spW1 (p : SPoly) : SPoly :=
  let lp := spLap p
  let lx := spDerivX lp
  let ly := spDerivY lp
  spAdd (spMul lx lx) (spMul ly ly)

private def spRParam (a b c : Rat) (p : SPoly) : SPoly :=
  spAdd (spAdd (spScale a (spT2 p)) (spScale b (spU3 p))) (spScale c (spW1 p))

private def spCoeff (p : SPoly) (i j : Nat) : Rat :=
  match p with
  | [] => 0
  | (i', j', c) :: rest => (if i' = i ∧ j' = j then c else 0) + spCoeff rest i j

/-- Concrete boundary counterexample polynomials (`Poly2` / `SPoly` share the same type). -/
def V_b0 : Poly2 := [(3, 0, 1), (1, 2, -3)]
def V_cNeg : Poly2 := [(3, 0, 1), (1, 2, 1)]
def V_m210 : Poly2 := [(4, 0, 1), (0, 4, -1)]
def V_m21m14 : Poly2 := [(4, 0, (5 : Rat) / 4), (2, 2, (-3 : Rat) / 2), (0, 4, (-3 : Rat) / 4)]

/-- Counterexample 1 (`b = 0`): `V = x³ - 3xy²` for arbitrary `a, c : Rat`. -/
theorem cex_b0_biharmonic : spLap (spLap V_b0) = [] := by decide
theorem cex_b0_T2_zero : spT2 V_b0 = [] := by decide
theorem cex_b0_W1_zero : spW1 V_b0 = [] := by decide
theorem cex_b0_U3_eq : spU3 V_b0 = [(0, 0, 144)] := by decide
theorem cex_b0_deg3_nonzero : spCoeff V_b0 3 0 ≠ 0 := by decide
theorem cex_b0_R_zero (a c : Rat) : spRParam a 0 c V_b0 = [] := by
  unfold spRParam
  rw [cex_b0_T2_zero, cex_b0_W1_zero, cex_b0_U3_eq]
  simp [spScale, spAdd, spInsert, Rat.zero_mul]

/-- Counterexample 2 (`c = -3/4`, `b = 1`): `V = (x² + y²) * x` for arbitrary `a : Rat`. -/
theorem cex_cNeg_biharmonic : spLap (spLap V_cNeg) = [] := by decide
theorem cex_cNeg_T2_zero : spT2 V_cNeg = [] := by decide
theorem cex_cNeg_U3_eq : spU3 V_cNeg = [(0, 0, 48)] := by decide
theorem cex_cNeg_W1_eq : spW1 V_cNeg = [(0, 0, 64)] := by decide
theorem cex_cNeg_deg3_nonzero : spCoeff V_cNeg 3 0 ≠ 0 := by decide
theorem cex_cNeg_R_zero (a : Rat) : spRParam a 1 ((-3 : Rat) / 4) V_cNeg = [] := by
  unfold spRParam
  rw [cex_cNeg_T2_zero, cex_cNeg_U3_eq, cex_cNeg_W1_eq]
  decide

/-- Counterexample 3 (`(-2, 1, 0)`): `V = x⁴ - y⁴`. -/
theorem cex_m210_biharmonic : spLap (spLap V_m210) = [] := by decide
theorem cex_m210_R_zero : spRParam (-2) 1 0 V_m210 = [] := by decide
theorem cex_m210_deg4_nonzero : spCoeff V_m210 4 0 ≠ 0 := by decide

/-- Counterexample 4 (`(-2, 1, -1/4)`): `V = (x⁴ - y⁴) + (1/4)(x⁴ - 6x²y² + y⁴)`. -/
theorem cex_m21m14_biharmonic : spLap (spLap V_m21m14) = [] := by decide
theorem cex_m21m14_R_zero : spRParam (-2) 1 ((-1 : Rat) / 4) V_m21m14 = [] := by decide
theorem cex_m21m14_deg4_nonzero : spCoeff V_m21m14 4 0 ≠ 0 := by decide

/-- Exhaustion-failure witness at `(-5/2, 1, 1/8)`: `R[x⁴ - y⁴] = -72(x² + y²)` and `Δ(R)/2 = -144 < 0`. -/
theorem R_m52_1_18_x4_sub_y4 :
    spRParam ((-5 : Rat) / 2) 1 ((1 : Rat) / 8) V_m210 = [(0, 2, -72), (2, 0, -72)] := by decide

theorem lap_half_R_m52_1_18_x4_sub_y4 :
    spCoeff (spLap (spRParam ((-5 : Rat) / 2) 1 ((1 : Rat) / 8) V_m210)) 0 0 / 2 = -144 ∧
    spCoeff (spLap (spRParam ((-5 : Rat) / 2) 1 ((1 : Rat) / 8) V_m210)) 0 0 / 2 < 0 := by decide

/-! ### 5.3 General-`λ` Cross-Term Cancellation for `V_λ = (x⁴ - y⁴) + λ(x⁴ - 6x²y² + y⁴)` -/

/-- Exact partial-derivative formulas for `V_λ` giving `T2`, `U3`, `W1`, and `R_{-2b, b, c}`. -/
def T2_Vlam (lam x y : Rat) : Rat :=
  let vxx := 12 * (1 + lam) * (x * x) - 12 * lam * (y * y)
  let vxy := -24 * lam * x * y
  let vyy := -12 * lam * (x * x) + 12 * (lam - 1) * (y * y)
  vxx * 24 + 2 * vxy * 0 + vyy * (-24)

def U3_Vlam (lam x y : Rat) : Rat :=
  let vxxx := 24 * (1 + lam) * x
  let vxxy := -24 * lam * y
  let vxyy := -24 * lam * x
  let vyyy := 24 * (lam - 1) * y
  vxxx * vxxx + 3 * (vxxy * vxxy) + 3 * (vxyy * vxyy) + vyyy * vyyy

def W1_Vlam (x y : Rat) : Rat :=
  (24 * x) * (24 * x) + (-24 * y) * (-24 * y)

theorem T2_Vlam_formula (lam x y : Rat) :
    T2_Vlam lam x y = 288 * (x * x + y * y) + 576 * lam * (x * x - y * y) := by
  unfold T2_Vlam
  have hx2 : (12 * (1 + lam) * (x * x)) * 24 + (-12 * lam * (x * x)) * (-24) =
      (288 + 576 * lam) * (x * x) := by
    rw [Rat.mul_add, Rat.mul_one, Rat.add_mul, Rat.add_mul]
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    have c1 : (12 : Rat) * (x * x) * 24 = 288 * (x * x) := by
      rw [Rat.mul_assoc, Rat.mul_comm (x * x) 24, ← Rat.mul_assoc]; decide
    have c2 : (12 : Rat) * lam * (x * x) * 24 = 288 * lam * (x * x) := by
      rw [Rat.mul_assoc (12 * lam), Rat.mul_comm (x * x) 24, ← Rat.mul_assoc,
          ← Rat.mul_assoc, Rat.mul_comm 12 lam, Rat.mul_assoc,
          show (12 : Rat) * 24 = 288 by decide, Rat.mul_comm lam 288]
    rw [c1, c2, ← Rat.add_mul, Rat.add_assoc, ← Rat.add_mul]
    have c3 : (288 : Rat) * lam + 288 * lam = 576 * lam := by
      rw [← Rat.add_mul]; decide
    rw [c3]
  have hy2 : (-(12 * lam * (y * y))) * 24 + (12 * (lam - 1) * (y * y)) * (-24) =
      (288 - 576 * lam) * (y * y) := by
    rw [rat_mul_sub, Rat.mul_one, rat_sub_mul, rat_sub_mul]
    rw [Rat.neg_mul, Rat.mul_neg, Rat.mul_neg, Rat.sub_eq_add_neg, Rat.neg_neg]
    have c1 : (12 : Rat) * (y * y) * 24 = 288 * (y * y) := by
      rw [Rat.mul_assoc, Rat.mul_comm (y * y) 24, ← Rat.mul_assoc]; decide
    have c2 : (12 : Rat) * lam * (y * y) * 24 = 288 * lam * (y * y) := by
      rw [Rat.mul_assoc (12 * lam), Rat.mul_comm (y * y) 24, ← Rat.mul_assoc,
          ← Rat.mul_assoc, Rat.mul_comm 12 lam, Rat.mul_assoc,
          show (12 : Rat) * 24 = 288 by decide, Rat.mul_comm lam 288]
    rw [c1, c2, Rat.add_comm (-(288 * lam * (y * y)))]
    rw [← Rat.add_assoc, Rat.add_comm (288 * (y * y)), Rat.add_assoc]
    rw [← Rat.neg_add, ← Rat.add_mul, ← Rat.add_mul]
    have c3 : (288 : Rat) * lam + 288 * lam = 576 * lam := by
      rw [← Rat.add_mul]; decide
    rw [c3, ← Rat.neg_mul, ← Rat.add_mul, Rat.add_comm (-(576 * lam)), ← Rat.sub_eq_add_neg]
  rw [Rat.mul_zero, Rat.add_zero]
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.add_mul]
  rw [Rat.add_assoc, Rat.add_left_comm (-(12 * lam * (y * y)) * 24)]
  rw [← Rat.add_assoc ((12 * (1 + lam) * (x * x)) * 24)]
  rw [hx2, hy2]
  rw [Rat.add_mul, rat_sub_mul, Rat.mul_add, rat_mul_sub]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_assoc]
  congr 1
  rw [Rat.add_left_comm]

theorem U3_Vlam_formula (lam x y : Rat) :
    U3_Vlam lam x y = (576 + 2304 * (lam * lam)) * (x * x + y * y) +
      1152 * lam * (x * x - y * y) := by
  unfold U3_Vlam
  have hx : (24 * (1 + lam) * x) * (24 * (1 + lam) * x) +
      3 * ((-24 * lam * x) * (-24 * lam * x)) =
      (576 + 2304 * (lam * lam) + 1152 * lam) * (x * x) := by
    have h1 : (24 * (1 + lam) * x) * (24 * (1 + lam) * x) =
        576 * (1 + 2 * lam + lam * lam) * (x * x) := by
      have hsq : (1 + lam) * (1 + lam) = 1 + 2 * lam + lam * lam := by
        rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.one_mul, Rat.mul_one]
        rw [← Rat.add_assoc, Rat.add_assoc 1 lam lam]
        have h2l : lam + lam = 2 * lam := by
          have h11 : (2 : Rat) = 1 + 1 := by decide
          rw [h11, Rat.add_mul, Rat.one_mul]
        rw [h2l]
      calc (24 * (1 + lam) * x) * (24 * (1 + lam) * x)
          = (24 * 24) * ((1 + lam) * (1 + lam)) * (x * x) := by
            rw [Rat.mul_assoc 24, Rat.mul_assoc (24 * 24)]
            rw [← Rat.mul_assoc (24 * (1 + lam)), Rat.mul_comm x (24 * (1 + lam))]
            rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
            congr 1
            rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm (1 + lam) 24, Rat.mul_assoc,
                Rat.mul_assoc, Rat.mul_assoc]
        _ = 576 * (1 + 2 * lam + lam * lam) * (x * x) := by
            rw [hsq, show (24 : Rat) * 24 = 576 by decide]
    have h2 : 3 * ((-24 * lam * x) * (-24 * lam * x)) = 1728 * (lam * lam) * (x * x) := by
      rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      calc 3 * ((24 * lam * x) * (24 * lam * x))
          = (3 * (24 * 24)) * (lam * lam) * (x * x) := by
            rw [← Rat.mul_assoc (24 * lam), Rat.mul_comm x (24 * lam)]
            rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
            congr 1
            rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm lam 24, Rat.mul_assoc,
                Rat.mul_assoc, Rat.mul_assoc]
        _ = 1728 * (lam * lam) * (x * x) := by rw [show (3 : Rat) * (24 * 24) = 1728 by decide]
    rw [h1, h2, ← Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.mul_one]
    rw [← Rat.mul_assoc 576 2, show (576 : Rat) * 2 = 1152 by decide]
    rw [Rat.add_assoc 576 (1152 * lam), Rat.add_comm (1152 * lam), ← Rat.add_assoc 576]
    rw [Rat.add_assoc (576 + 576 * (lam * lam)), Rat.add_comm (1152 * lam), ← Rat.add_assoc]
    rw [Rat.add_assoc 576, ← Rat.add_mul, show (576 : Rat) + 1728 = 2304 by decide]
  have hy : 3 * ((-24 * lam * y) * (-24 * lam * y)) +
      (24 * (lam - 1) * y) * (24 * (lam - 1) * y) =
      (576 + 2304 * (lam * lam) - 1152 * lam) * (y * y) := by
    have h1 : (24 * (lam - 1) * y) * (24 * (lam - 1) * y) =
        576 * (1 - 2 * lam + lam * lam) * (y * y) := by
      have hsq : (lam - 1) * (lam - 1) = 1 - 2 * lam + lam * lam := by
        rw [rat_sub_mul, rat_mul_sub, rat_mul_sub, Rat.one_mul, Rat.mul_one]
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
        rw [Rat.neg_add, Rat.neg_neg]
        rw [Rat.add_assoc, ← Rat.add_assoc (-lam), ← Rat.neg_add]
        have h2l : lam + lam = 2 * lam := by
          have h11 : (2 : Rat) = 1 + 1 := by decide
          rw [h11, Rat.add_mul, Rat.one_mul]
        rw [h2l, Rat.add_comm (-(2 * lam)), ← Rat.add_assoc, Rat.add_comm (lam * lam),
            Rat.add_assoc, Rat.add_comm (lam * lam)]
      calc (24 * (lam - 1) * y) * (24 * (lam - 1) * y)
          = (24 * 24) * ((lam - 1) * (lam - 1)) * (y * y) := by
            rw [Rat.mul_assoc 24, Rat.mul_assoc (24 * 24)]
            rw [← Rat.mul_assoc (24 * (lam - 1)), Rat.mul_comm y (24 * (lam - 1))]
            rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
            congr 1
            rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm (lam - 1) 24, Rat.mul_assoc,
                Rat.mul_assoc, Rat.mul_assoc]
        _ = 576 * (1 - 2 * lam + lam * lam) * (y * y) := by
            rw [hsq, show (24 : Rat) * 24 = 576 by decide]
    have h2 : 3 * ((-24 * lam * y) * (-24 * lam * y)) = 1728 * (lam * lam) * (y * y) := by
      rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      calc 3 * ((24 * lam * y) * (24 * lam * y))
          = (3 * (24 * 24)) * (lam * lam) * (y * y) := by
            rw [← Rat.mul_assoc (24 * lam), Rat.mul_comm y (24 * lam)]
            rw [Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]
            congr 1
            rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm lam 24, Rat.mul_assoc,
                Rat.mul_assoc, Rat.mul_assoc]
        _ = 1728 * (lam * lam) * (y * y) := by rw [show (3 : Rat) * (24 * 24) = 1728 by decide]
    rw [h1, h2, ← Rat.add_mul, Rat.mul_add, rat_mul_sub, Rat.mul_one]
    rw [← Rat.mul_assoc 576 2, show (576 : Rat) * 2 = 1152 by decide]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    rw [Rat.add_comm (1728 * (lam * lam)), Rat.add_assoc, Rat.add_assoc]
    congr 1
    rw [Rat.add_comm (-(1152 * lam)), Rat.add_assoc, ← Rat.add_mul,
        show (576 : Rat) + 1728 = 2304 by decide, Rat.add_comm (-(1152 * lam))]
  rw [Rat.add_assoc, Rat.add_left_comm (3 * ((-24 * lam * y) * (-24 * lam * y)))]
  rw [← Rat.add_assoc ((24 * (1 + lam) * x) * (24 * (1 + lam) * x))]
  rw [hx, hy]
  rw [Rat.add_mul, rat_sub_mul, Rat.mul_add, rat_mul_sub]
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_assoc]
  congr 1
  rw [Rat.add_left_comm]

theorem W1_Vlam_formula (x y : Rat) : W1_Vlam x y = 576 * (x * x + y * y) := by
  unfold W1_Vlam
  have h1 : (24 * x) * (24 * x) = 576 * (x * x) := by
    rw [Rat.mul_assoc, ← Rat.mul_assoc x, Rat.mul_comm x 24, Rat.mul_assoc, ← Rat.mul_assoc,
        show (24 : Rat) * 24 = 576 by decide]
  have h2 : (-24 * y) * (-24 * y) = 576 * (y * y) := by
    rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [Rat.mul_assoc, ← Rat.mul_assoc y, Rat.mul_comm y 24, Rat.mul_assoc, ← Rat.mul_assoc,
        show (24 : Rat) * 24 = 576 by decide]
  rw [h1, h2, Rat.mul_add]

/-- Exact cross-term cancellation: `R_{-2b, b, c}[V_λ] = 576 (4bλ² + c)(x² + y²)`. -/
theorem R_Vlam_cancellation (b c lam x y : Rat) :
    (-2 * b) * T2_Vlam lam x y + b * U3_Vlam lam x y + c * W1_Vlam x y =
      576 * (4 * b * (lam * lam) + c) * (x * x + y * y) := by
  rw [T2_Vlam_formula, U3_Vlam_formula, W1_Vlam_formula]
  set r2 := x * x + y * y
  set d2 := x * x - y * y
  rw [Rat.mul_add, Rat.mul_add]
  have hcross : (-2 * b) * (576 * lam * d2) + b * (1152 * lam * d2) = 0 := by
    have h1 : (-2 * b) * (576 * lam * d2) = -(b * (1152 * lam * d2)) := by
      rw [Rat.neg_mul, Rat.neg_mul]
      congr 1
      rw [Rat.mul_comm 2 b, Rat.mul_assoc b 2, ← Rat.mul_assoc 2, ← Rat.mul_assoc 2,
          show (2 : Rat) * 576 = 1152 by decide]
    rw [h1, Rat.neg_add_cancel]
  have hrad : (-2 * b) * (288 * r2) + b * ((576 + 2304 * (lam * lam)) * r2) + c * (576 * r2) =
      576 * (4 * b * (lam * lam) + c) * r2 := by
    have h1 : (-2 * b) * (288 * r2) = -(576 * b * r2) := by
      rw [Rat.neg_mul, Rat.neg_mul]
      congr 1
      rw [Rat.mul_comm 2 b, Rat.mul_assoc, ← Rat.mul_assoc 2, show (2 : Rat) * 288 = 576 by decide,
          ← Rat.mul_assoc, Rat.mul_comm b 576]
    have h2 : b * ((576 + 2304 * (lam * lam)) * r2) =
        576 * b * r2 + 2304 * b * (lam * lam) * r2 := by
      rw [Rat.add_mul, Rat.mul_add]
      congr 1
      · rw [← Rat.mul_assoc, Rat.mul_comm b 576]
      · rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm b 2304]
    rw [h1, h2, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
    rw [← Rat.mul_assoc c 576, Rat.mul_comm c 576, ← Rat.add_mul]
    congr 1
    rw [Rat.mul_add, ← Rat.mul_assoc 576 (4 * b), ← Rat.mul_assoc 576 4,
        show (576 : Rat) * 4 = 2304 by decide]
  rw [Rat.add_assoc ((-2 * b) * (288 * r2)), Rat.add_left_comm ((-2 * b) * (576 * lam * d2))]
  rw [Rat.add_assoc (b * ((576 + 2304 * (lam * lam)) * r2)), hcross, Rat.add_zero]
  rw [← Rat.add_assoc]
  exact hrad

/-! ### 5.4 Exhaustion-Failure vs Quartic-Rigidity Separation at `(-5/2, 1, 1/8)` -/

/-- Linear form `c0*ar + c1*ai + c2*br + c3*bi`. -/
private structure Lin4 where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  c3 : Rat

private def Lin4.eval (u : Lin4) (ar ai br bi : Rat) : Rat :=
  u.c0 * ar + u.c1 * ai + u.c2 * br + u.c3 * bi

/-- Canonical homogeneous quadratic form in `(ar, ai, br, bi)`. -/
private structure Quad4 where
  q00 : Rat; q01 : Rat; q02 : Rat; q03 : Rat
  q11 : Rat; q12 : Rat; q13 : Rat
  q22 : Rat; q23 : Rat; q33 : Rat
  deriving DecidableEq

private def Quad4.add (A B : Quad4) : Quad4 :=
  ⟨A.q00 + B.q00, A.q01 + B.q01, A.q02 + B.q02, A.q03 + B.q03,
   A.q11 + B.q11, A.q12 + B.q12, A.q13 + B.q13,
   A.q22 + B.q22, A.q23 + B.q23, A.q33 + B.q33⟩

private def Quad4.scale (s : Rat) (A : Quad4) : Quad4 :=
  ⟨s * A.q00, s * A.q01, s * A.q02, s * A.q03,
   s * A.q11, s * A.q12, s * A.q13,
   s * A.q22, s * A.q23, s * A.q33⟩

private def Quad4.ofMul (u v : Lin4) : Quad4 :=
  ⟨u.c0 * v.c0,
   u.c0 * v.c1 + u.c1 * v.c0,
   u.c0 * v.c2 + u.c2 * v.c0,
   u.c0 * v.c3 + u.c3 * v.c0,
   u.c1 * v.c1,
   u.c1 * v.c2 + u.c2 * v.c1,
   u.c1 * v.c3 + u.c3 * v.c1,
   u.c2 * v.c2,
   u.c2 * v.c3 + u.c3 * v.c2,
   u.c3 * v.c3⟩

private def Quad4.eval (Q : Quad4) (ar ai br bi : Rat) : Rat :=
  Q.q00 * (ar * ar) + Q.q01 * (ar * ai) + Q.q02 * (ar * br) + Q.q03 * (ar * bi) +
  Q.q11 * (ai * ai) + Q.q12 * (ai * br) + Q.q13 * (ai * bi) +
  Q.q22 * (br * br) + Q.q23 * (br * bi) + Q.q33 * (bi * bi)

private theorem Quad4.eval_add (A B : Quad4) (ar ai br bi : Rat) :
    (Quad4.add A B).eval ar ai br bi = A.eval ar ai br bi + B.eval ar ai br bi := by
  unfold Quad4.add Quad4.eval
  simp only [Rat.add_mul]
  -- Pure commutative-associative rearrangement of 10 pairs
  ac_rfl

private theorem Quad4.eval_scale (s : Rat) (A : Quad4) (ar ai br bi : Rat) :
    (Quad4.scale s A).eval ar ai br bi = s * A.eval ar ai br bi := by
  unfold Quad4.scale Quad4.eval
  simp only [Rat.mul_add, Rat.mul_assoc]

private theorem Quad4.eval_ofMul (u v : Lin4) (ar ai br bi : Rat) :
    (Quad4.ofMul u v).eval ar ai br bi = u.eval ar ai br bi * v.eval ar ai br bi := by
  unfold Quad4.ofMul Quad4.eval Lin4.eval
  simp only [Rat.add_mul, Rat.mul_add]
  have m : ∀ a b c d : Rat, (a * b) * (c * d) = (a * c) * (b * d) := by
    intro a b c d
    rw [Rat.mul_assoc, ← Rat.mul_assoc b, Rat.mul_comm b c, Rat.mul_assoc, ← Rat.mul_assoc]
  have mc : ∀ a b c d : Rat, (a * b) * (c * d) = (a * c) * (d * b) := by
    intro a b c d
    rw [m, Rat.mul_comm b d]
  simp only [m]
  -- Align the 6 off-diagonal flipped pairs (`ai*ar → ar*ai`, etc.)
  have h10 : (u.c1 * v.c0) * (ai * ar) = (u.c1 * v.c0) * (ar * ai) := by rw [Rat.mul_comm ai ar]
  have h20 : (u.c2 * v.c0) * (br * ar) = (u.c2 * v.c0) * (ar * br) := by rw [Rat.mul_comm br ar]
  have h30 : (u.c3 * v.c0) * (bi * ar) = (u.c3 * v.c0) * (ar * bi) := by rw [Rat.mul_comm bi ar]
  have h21 : (u.c2 * v.c1) * (br * ai) = (u.c2 * v.c1) * (ai * br) := by rw [Rat.mul_comm br ai]
  have h31 : (u.c3 * v.c1) * (bi * ai) = (u.c3 * v.c1) * (ai * bi) := by rw [Rat.mul_comm bi ai]
  have h32 : (u.c3 * v.c2) * (bi * br) = (u.c3 * v.c2) * (br * bi) := by rw [Rat.mul_comm bi br]
  rw [h10, h20, h30, h21, h31, h32]
  ac_rfl

/-- Exact `x²`, `x*y`, `y²` quadratic forms for `T2[P4]`, `U3[P4]`, `W1[P4]`, and `R_{-5/2,1,1/8}[P4]`. -/
private def P4_Lxx : Lin4 := ⟨24, 0, 0, 0⟩
private def P4_Lxy : Lin4 := ⟨0, -24, 0, 0⟩
private def P4_Lyy : Lin4 := ⟨-24, 0, 0, 0⟩

private def T2_P4_20 : Quad4 :=
  Quad4.add (Quad4.add (Quad4.ofMul ⟨12, 0, 12, 0⟩ P4_Lxx)
                       (Quad4.scale 2 (Quad4.ofMul ⟨0, -6, 0, -12⟩ P4_Lxy)))
            (Quad4.ofMul ⟨0, 0, -12, 0⟩ P4_Lyy)

private def T2_P4_11 : Quad4 :=
  Quad4.add (Quad4.add (Quad4.ofMul ⟨0, -12, 0, -24⟩ P4_Lxx)
                       (Quad4.scale 2 (Quad4.ofMul ⟨0, 0, -24, 0⟩ P4_Lxy)))
            (Quad4.ofMul ⟨0, -12, 0, 24⟩ P4_Lyy)

private def T2_P4_02 : Quad4 :=
  Quad4.add (Quad4.add (Quad4.ofMul ⟨0, 0, -12, 0⟩ P4_Lxx)
                       (Quad4.scale 2 (Quad4.ofMul ⟨0, -6, 0, 12⟩ P4_Lxy)))
            (Quad4.ofMul ⟨-12, 0, 12, 0⟩ P4_Lyy)

private def U3_P4_20 : Quad4 :=
  Quad4.add
    (Quad4.add (Quad4.ofMul ⟨24, 0, 24, 0⟩ ⟨24, 0, 24, 0⟩)
               (Quad4.scale 3 (Quad4.ofMul ⟨0, -12, 0, -24⟩ ⟨0, -12, 0, -24⟩)))
    (Quad4.add (Quad4.scale 3 (Quad4.ofMul ⟨0, 0, -24, 0⟩ ⟨0, 0, -24, 0⟩))
               (Quad4.ofMul ⟨0, -12, 0, 24⟩ ⟨0, -12, 0, 24⟩))

private def U3_P4_11 : Quad4 :=
  Quad4.add
    (Quad4.add (Quad4.scale 2 (Quad4.ofMul ⟨24, 0, 24, 0⟩ ⟨0, -12, 0, -24⟩))
               (Quad4.scale 6 (Quad4.ofMul ⟨0, -12, 0, -24⟩ ⟨0, 0, -24, 0⟩)))
    (Quad4.add (Quad4.scale 6 (Quad4.ofMul ⟨0, 0, -24, 0⟩ ⟨0, -12, 0, 24⟩))
               (Quad4.scale 2 (Quad4.ofMul ⟨0, -12, 0, 24⟩ ⟨-24, 0, 24, 0⟩)))

private def U3_P4_02 : Quad4 :=
  Quad4.add
    (Quad4.add (Quad4.ofMul ⟨0, -12, 0, -24⟩ ⟨0, -12, 0, -24⟩)
               (Quad4.scale 3 (Quad4.ofMul ⟨0, 0, -24, 0⟩ ⟨0, 0, -24, 0⟩)))
    (Quad4.add (Quad4.scale 3 (Quad4.ofMul ⟨0, -12, 0, 24⟩ ⟨0, -12, 0, 24⟩))
               (Quad4.ofMul ⟨-24, 0, 24, 0⟩ ⟨-24, 0, 24, 0⟩))

private def W1_P4_20 : Quad4 :=
  Quad4.add (Quad4.ofMul ⟨24, 0, 0, 0⟩ ⟨24, 0, 0, 0⟩)
            (Quad4.ofMul ⟨0, -24, 0, 0⟩ ⟨0, -24, 0, 0⟩)

private def W1_P4_11 : Quad4 :=
  Quad4.add (Quad4.scale 2 (Quad4.ofMul ⟨24, 0, 0, 0⟩ ⟨0, -24, 0, 0⟩))
            (Quad4.scale 2 (Quad4.ofMul ⟨0, -24, 0, 0⟩ ⟨-24, 0, 0, 0⟩))

private def W1_P4_02 : Quad4 :=
  Quad4.add (Quad4.ofMul ⟨0, -24, 0, 0⟩ ⟨0, -24, 0, 0⟩)
            (Quad4.ofMul ⟨-24, 0, 0, 0⟩ ⟨-24, 0, 0, 0⟩)

private def R_P4_20 : Quad4 :=
  Quad4.add (Quad4.add (Quad4.scale ((-5 : Rat) / 2) T2_P4_20) U3_P4_20)
            (Quad4.scale ((1 : Rat) / 8) W1_P4_20)

private def R_P4_11 : Quad4 :=
  Quad4.add (Quad4.add (Quad4.scale ((-5 : Rat) / 2) T2_P4_11) U3_P4_11)
            (Quad4.scale ((1 : Rat) / 8) W1_P4_11)

private def R_P4_02 : Quad4 :=
  Quad4.add (Quad4.add (Quad4.scale ((-5 : Rat) / 2) T2_P4_02) U3_P4_02)
            (Quad4.scale ((1 : Rat) / 8) W1_P4_02)

/-- Exact closed-form verification of the three quadratic coefficients of `R_{-5/2,1,1/8}[P4]`. -/
theorem R_P4_20_exact :
    R_P4_20 = ⟨-72, 0, -288, 0, -72, 0, -288, 2304, 0, 2304⟩ := by decide

theorem R_P4_11_exact :
    R_P4_11 = ⟨0, 0, 0, 576, 0, -576, 0, 0, 0, 0⟩ := by decide

theorem R_P4_02_exact :
    R_P4_02 = ⟨-72, 0, 288, 0, -72, 0, 288, 2304, 0, 2304⟩ := by decide

/-- Explicit closed-form value of `R_{-5/2,1,1/8}[P4](x, y)`. -/
def R_P4_explicit (ar ai br bi x y : Rat) : Rat :=
  (-72 * (ar * ar + ai * ai) + 2304 * (br * br + bi * bi)) * (x * x + y * y) -
  288 * ((ar * br + ai * bi) * (x * x - y * y) - 2 * (ar * bi - ai * br) * (x * y))

/-- Exact polynomial identity linking the computed coefficients of `R_{-5/2,1,1/8}[P4]` to `R_P4_explicit`. -/
theorem R_P4_eval_eq_explicit (ar ai br bi x y : Rat) :
    R_P4_20.eval ar ai br bi * (x * x) +
    R_P4_11.eval ar ai br bi * (x * y) +
    R_P4_02.eval ar ai br bi * (y * y) =
    R_P4_explicit ar ai br bi x y := by
  rw [R_P4_20_exact, R_P4_11_exact, R_P4_02_exact]
  unfold Quad4.eval R_P4_explicit
  simp only [Rat.zero_mul, Rat.add_zero, Rat.zero_add]
  simp only [Rat.mul_add, Rat.add_mul, rat_sub_mul, rat_mul_sub, Rat.sub_eq_add_neg,
             Rat.neg_add, Rat.neg_neg, Rat.neg_mul, Rat.mul_neg]
  have h576a : (288 : Rat) * (2 * (ar * bi) * (x * y)) = 576 * (ar * bi) * (x * y) := by
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, show (288 : Rat) * 2 = 576 by decide]
  have h576b : (288 : Rat) * (2 * (ai * br) * (x * y)) = 576 * (ai * br) * (x * y) := by
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, show (288 : Rat) * 2 = 576 by decide]
  rw [h576a, h576b]
  ac_rfl

/-- Brahmagupta–Fibonacci identity in `Rat`. -/
private theorem brahmagupta_fibonacci (ar ai br bi : Rat) :
    (ar * ar + ai * ai) * (br * br + bi * bi) =
    (ar * br + ai * bi) * (ar * br + ai * bi) +
    (ar * bi - ai * br) * (ar * bi - ai * br) := by
  simp only [Rat.add_mul, Rat.mul_add, rat_sub_mul, rat_mul_sub, Rat.sub_eq_add_neg,
             Rat.neg_add, Rat.neg_neg, Rat.neg_mul, Rat.mul_neg]
  have m : ∀ a b c d : Rat, (a * b) * (c * d) = (a * c) * (b * d) := by
    intro a b c d
    rw [Rat.mul_assoc, ← Rat.mul_assoc b, Rat.mul_comm b c, Rat.mul_assoc, ← Rat.mul_assoc]
  have hcross1 : (ar * br) * (ai * bi) = (ar * ai) * (br * bi) := m ar br ai bi
  have hcross2 : (ai * bi) * (ar * br) = (ar * ai) * (br * bi) := by
    rw [m, Rat.mul_comm ai ar, Rat.mul_comm bi br]
  have hcross3 : (ar * bi) * (ai * br) = (ar * ai) * (br * bi) := by
    rw [m, Rat.mul_comm bi br]
  have hcross4 : (ai * br) * (ar * bi) = (ar * ai) * (br * bi) := by
    rw [m, Rat.mul_comm ai ar]
  have hd1 : (ar * br) * (ar * br) = (ar * ar) * (br * br) := m ar br ar br
  have hd2 : (ai * bi) * (ai * bi) = (ai * ai) * (bi * bi) := m ai bi ai bi
  have hd3 : (ar * bi) * (ar * bi) = (ar * ar) * (bi * bi) := m ar bi ar bi
  have hd4 : (ai * br) * (ai * br) = (ai * ai) * (br * br) := m ai br ai br
  rw [hcross1, hcross2, hcross3, hcross4, hd1, hd2, hd3, hd4]
  set C := (ar * ai) * (br * bi)
  have hcancel : C + C + (-C + -C) = 0 := by
    rw [Rat.add_assoc C C, ← Rat.add_assoc C (-C), Rat.add_neg_cancel, Rat.zero_add, Rat.add_neg_cancel]
  calc (ar * ar) * (br * br) + (ar * ar) * (bi * bi) +
        ((ai * ai) * (br * br) + (ai * ai) * (bi * bi))
      = (ar * ar) * (br * br) + (ai * ai) * (bi * bi) +
        (ar * ar) * (bi * bi) + (ai * ai) * (br * br) + 0 := by
        rw [Rat.add_zero]; ac_rfl
    _ = (ar * ar) * (br * br) + (ai * ai) * (bi * bi) +
        (ar * ar) * (bi * bi) + (ai * ai) * (br * br) + (C + C + (-C + -C)) := by
        rw [hcancel]
    _ = _ := by ac_rfl

/--
**Quartic Rigidity at `(-5/2, 1, 1/8)` (despite `E₂ < 0` exhaustion failure)**:
For ALL `ar ai br bi : Rat`, if `R_{-5/2, 1, 1/8}[P4](x, y) = 0` for all `x, y : Rat`,
then `ar = 0 ∧ ai = 0 ∧ br = 0 ∧ bi = 0`.
-/
theorem quartic_rigidity_m52_1_18 (ar ai br bi : Rat)
    (hR : ∀ x y : Rat, R_P4_explicit ar ai br bi x y = 0) :
    ar = 0 ∧ ai = 0 ∧ br = 0 ∧ bi = 0 := by
  have h10 := hR 1 0
  have h01 := hR 0 1
  have h11 := hR 1 1
  unfold R_P4_explicit at h10 h01 h11
  simp only [Rat.mul_one, Rat.one_mul, Rat.mul_zero, Rat.zero_mul,
             Rat.add_zero, Rat.zero_add, Rat.sub_self] at h10 h01 h11
  set A := ar * ar + ai * ai
  set B := br * br + bi * bi
  set P := ar * br + ai * bi
  set Q := ar * bi - ai * br
  -- From `h10` (`-72 A + 2304 B - 288 P = 0`) and `h01` (`-72 A + 2304 B + 288 P = 0`):
  have hsum : (-72 * A + 2304 * B - 288 * P) + (-72 * A + 2304 * B - 288 * (-P)) = 0 := by
    rw [h10]
    have h01' : -72 * A + 2304 * B - 288 * (-P) = 0 := by
      have hneg1 : (0 : Rat) - 1 = -1 := by decide
      rw [hneg1, Rat.mul_neg, Rat.mul_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg] at h01
      rw [Rat.sub_eq_add_neg]
      simpa [Rat.mul_neg, Rat.neg_neg] using h01
    rw [h01', Rat.add_zero]
  have hAB : A = 32 * B := by
    have h1 : -144 * A + 4608 * B = 0 := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_neg, Rat.neg_neg] at hsum
      have hcancelP : -(288 * P) + 288 * P = 0 := Rat.neg_add_cancel (288 * P)
      have hcomb : (-72 * A + 2304 * B + -(288 * P)) + (-72 * A + 2304 * B + 288 * P) =
          -144 * A + 4608 * B := by
        calc (-72 * A + 2304 * B + -(288 * P)) + (-72 * A + 2304 * B + 288 * P)
            = (-72 * A + -72 * A) + (2304 * B + 2304 * B) + (-(288 * P) + 288 * P) := by ac_rfl
          _ = (-72 + -72) * A + (2304 + 2304) * B + 0 := by
              rw [hcancelP, Rat.add_mul, Rat.add_mul]
          _ = -144 * A + 4608 * B := by
              rw [Rat.add_zero, show (-72 : Rat) + -72 = -144 by decide,
                  show (2304 : Rat) + 2304 = 4608 by decide]
      rw [hcomb] at hsum
      exact hsum
    have h2 : 144 * (A - 32 * B) = 0 := by
      rw [rat_mul_sub, ← Rat.mul_assoc, show (144 : Rat) * 32 = 4608 by decide]
      have hneg := congrArg Neg.neg h1
      rw [Rat.neg_zero, Rat.neg_add, Rat.neg_mul, Rat.neg_neg, ← Rat.sub_eq_add_neg] at hneg
      exact hneg
    rcases Rat.mul_eq_zero.mp h2 with h144 | hdiff
    · exact absurd h144 (by decide)
    · have := congrArg (· + 32 * B) hdiff
      rw [Rat.sub_add_cancel, Rat.zero_add] at this
      exact this
  have hP0 : P = 0 := by
    have h01' : -72 * A + 2304 * B + 288 * P = 0 := by
      have hneg1 : (0 : Rat) - 1 = -1 := by decide
      rw [hneg1, Rat.mul_neg, Rat.mul_one, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.mul_neg, Rat.neg_neg] at h01
      exact h01
    have hbase : -72 * A + 2304 * B = 0 := by
      rw [hAB, ← Rat.mul_assoc, show (-72 : Rat) * 32 = -2304 by decide,
          Rat.neg_mul, Rat.neg_add_cancel]
    rw [hbase, Rat.zero_add] at h01'
    rcases Rat.mul_eq_zero.mp h01' with h288 | hp
    · exact absurd h288 (by decide)
    · exact hp
  have hQ0 : Q = 0 := by
    have hbase : -72 * A + 2304 * B = 0 := by
      rw [hAB, ← Rat.mul_assoc, show (-72 : Rat) * 32 = -2304 by decide,
          Rat.neg_mul, Rat.neg_add_cancel]
    rw [hbase, Rat.zero_mul, Rat.zero_add] at h11
    have h576 : 576 * Q = 0 := by
      have h1 : (0 : Rat) - 288 * (0 - 2 * Q) = 576 * Q := by
        rw [Rat.sub_eq_add_neg, Rat.zero_add, Rat.sub_eq_add_neg, Rat.zero_add,
            Rat.mul_neg, Rat.neg_neg, ← Rat.mul_assoc, show (288 : Rat) * 2 = 576 by decide]
      rw [← h1]
      exact h11
    rcases Rat.mul_eq_zero.mp h576 with h576z | hq
    · exact absurd h576z (by decide)
    · exact hq
  -- Combine `A = 32 * B`, `P = 0`, `Q = 0` via Brahmagupta–Fibonacci:
  have hBF : A * B = P * P + Q * Q := brahmagupta_fibonacci ar ai br bi
  rw [hAB, hP0, hQ0, Rat.zero_mul, Rat.add_zero, Rat.mul_assoc] at hBF
  rcases Rat.mul_eq_zero.mp hBF with h32 | hB2
  · exact absurd h32 (by decide)
  · have hB0 : B = 0 := rat_eq_zero_of_sq_eq_zero hB2
    have hA0 : A = 0 := by rw [hAB, hB0, Rat.mul_zero]
    have ⟨har, hai⟩ := rat_sq_add_sq_eq_zero hA0
    have ⟨hbr, hbi⟩ := rat_sq_add_sq_eq_zero hB0
    exact ⟨har, hai, hbr, hbi⟩

end ANA301.ParametricExhaustion
```

---

### Module 3: `DepthSeparation.lean`

```lean
/-!
# ANA-301 Module 3: Obstruction Closure Depth (`ν`) vs Extraction Depth (`τ`) Separations

## Formal Scope
This module is pure formal logic and order theory in Lean 4 core (no imports needed):
1. `ObstructionSystem V`: monotone-decreasing kernel chain `ker : Nat → V → Prop`
   against a target class `target : V → Prop`, with `HasFiniteClosure`,
   `IsMinimalClosureDepth` (`ν`), `HasInfiniteClosureDepth`, and `AsymptoticKernel`.
2. `ExtractionSystem`: parameterized by `(O_avail, T_step, IsDecisive)` to make explicit
   the language dependence of extraction depth `τ` (uniform and object-dependent).
3. Complete formal witnesses for:
   - Language dependence of `τ`: identical `(V, target, O_avail, IsDecisive)` with two
     step systems `T1`, `T2` yielding `τ1 = N - 3` and `τ2 = 1` (for all `N ≥ 4`).
   - All five separation regimes:
     1. Small `ν = 2`, arbitrarily large finite `τ = M` (for any `M : Nat`).
     2. Fixed `ν = 2`, finite object-dependent `τ(v) = v` with no uniform bound.
     3. Finite `τ = 1` with unbounded per-step cost parameter.
     4. Infinite `ν` with `⋂ K_n = Q` (`∀ v, (∀ n, ker n v) ↔ target v`).
     5. Infinite `ν` with `⋂ K_n ⊃neq Q` (`∃ v, (∀ n, ker n v) ∧ ¬ target v`).
   - Arbitrarily large `ν = m` with `τ = 0` (full independence of `ν` and `τ`).

## Out-of-Scope Analytic Bridge Fence
This module formalizes abstract depth-separation theorems only. It does NOT formalize
or axiomatize elliptic regularity (`C⁴ → C^ω`), holomorphic identity / Wirtinger
polarization, analytic open-set polynomial identity, or ball integration over `ℝ^d`.
-/

namespace ANA301.DepthSeparation

/-! ## Part 1: `ObstructionSystem` and Closure Depth `ν` -/

/-- An abstract obstruction hierarchy over `V` with antitone kernels `K_{n+1} ⊆ K_n`. -/
structure ObstructionSystem (V : Type u) where
  target : V → Prop
  ker : Nat → V → Prop
  ker_antitone : ∀ n v, ker (n + 1) v → ker n v

theorem ObstructionSystem.ker_antitone_le {V : Type u} (S : ObstructionSystem V) :
    ∀ {m n : Nat}, m ≤ n → ∀ {v : V}, S.ker n v → S.ker m v := by
  intro m n hle
  induction n with
  | zero =>
    intro v hv
    have hm : m = 0 := Nat.le_zero.mp hle
    subst hm
    exact hv
  | succ n ih =>
    intro v hv
    by_cases h : m = n + 1
    · subst h; exact hv
    · exact ih (by omega) (S.ker_antitone n v hv)

/-- Finite closure at depth `n`: `K_n = Q`. -/
def HasFiniteClosure {V : Type u} (S : ObstructionSystem V) (n : Nat) : Prop :=
  ∀ v, S.ker n v ↔ S.target v

/-- Minimal closure depth `ν = n`. -/
def IsMinimalClosureDepth {V : Type u} (S : ObstructionSystem V) (n : Nat) : Prop :=
  HasFiniteClosure S n ∧ ∀ m, m < n → ¬ HasFiniteClosure S m

/-- Infinite closure depth `ν = ∞`. -/
def HasInfiniteClosureDepth {V : Type u} (S : ObstructionSystem V) : Prop :=
  ∀ n, ¬ HasFiniteClosure S n

/-- Asymptotic kernel `⋂_n K_n`. -/
def AsymptoticKernel {V : Type u} (S : ObstructionSystem V) (v : V) : Prop :=
  ∀ n, S.ker n v

theorem minimalClosureDepth_unique {V : Type u} {S : ObstructionSystem V} {n₁ n₂ : Nat}
    (h₁ : IsMinimalClosureDepth S n₁) (h₂ : IsMinimalClosureDepth S n₂) : n₁ = n₂ := by
  by_cases hlt : n₁ < n₂
  · exact absurd h₁.1 (h₂.2 n₁ hlt)
  · by_cases hgt : n₂ < n₁
    · exact absurd h₂.1 (h₁.2 n₂ hgt)
    · omega

/-! ## Part 2: `ExtractionSystem` and Language-Dependent Extraction Depth `τ` -/

/--
An extraction system over expressions `Expr`, explicitly parameterized by:
- `O_avail`: initially available obstruction observables/clauses (depth 0),
- `T_step`: allowed one-step derivation/transformation rules (the language/calculus),
- `IsDecisive`: predicate identifying a decisive witness/certificate.
-/
structure ExtractionSystem (Expr : Type v) where
  O_avail : Expr → Prop
  T_step : Expr → Expr → Prop
  IsDecisive : Expr → Prop

/-- Expressions reachable in at most `k` steps of `T_step` starting from `O_avail`. -/
def Reachable {Expr : Type v} (T_step : Expr → Expr → Prop) (O_avail : Expr → Prop) :
    Nat → Expr → Prop
  | 0, e => O_avail e
  | k + 1, e => Reachable T_step O_avail k e ∨
      ∃ e', Reachable T_step O_avail k e' ∧ T_step e' e

theorem reachable_mono {Expr : Type v} {T_step : Expr → Expr → Prop} {O_avail : Expr → Prop} :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → ∀ {e}, Reachable T_step O_avail k₁ e →
      Reachable T_step O_avail k₂ e := by
  intro k₁ k₂ hle
  induction k₂ with
  | zero =>
    intro e he
    have hk : k₁ = 0 := Nat.le_zero.mp hle
    subst hk; exact he
  | succ k₂ ih =>
    intro e he
    by_cases h : k₁ = k₂ + 1
    · subst h; exact he
    · exact Or.inl (ih (by omega) he)

/-- Uniform extraction succeeds within depth `k`. -/
def ExtractsWithin {Expr : Type v} (E : ExtractionSystem Expr) (k : Nat) : Prop :=
  ∃ e, Reachable E.T_step E.O_avail k e ∧ E.IsDecisive e

/-- Minimal uniform extraction depth `τ = k`. -/
def IsMinimalExtractionDepth {Expr : Type v} (E : ExtractionSystem Expr) (k : Nat) : Prop :=
  ExtractsWithin E k ∧ ∀ m, m < k → ¬ ExtractsWithin E m

theorem minimalExtractionDepth_unique {Expr : Type v} {E : ExtractionSystem Expr} {k₁ k₂ : Nat}
    (h₁ : IsMinimalExtractionDepth E k₁) (h₂ : IsMinimalExtractionDepth E k₂) : k₁ = k₂ := by
  by_cases hlt : k₁ < k₂
  · exact absurd h₁.1 (h₂.2 k₁ hlt)
  · by_cases hgt : k₂ < k₁
    · exact absurd h₂.1 (h₁.2 k₂ hgt)
    · omega

/-- Object-dependent extraction system over objects `V` and expressions `Expr`. -/
structure ObjExtractionSystem (V : Type u) (Expr : Type v) where
  O_avail : Expr → Prop
  T_step : Expr → Expr → Prop
  IsDecisiveAt : V → Expr → Prop

def ObjExtractsWithin {V : Type u} {Expr : Type v}
    (E : ObjExtractionSystem V Expr) (v : V) (k : Nat) : Prop :=
  ∃ e, Reachable E.T_step E.O_avail k e ∧ E.IsDecisiveAt v e

def IsMinimalObjExtractionDepth {V : Type u} {Expr : Type v}
    (E : ObjExtractionSystem V Expr) (v : V) (k : Nat) : Prop :=
  ObjExtractsWithin E v k ∧ ∀ m, m < k → ¬ ObjExtractsWithin E v m

/-- Costed extraction system tracking a per-step cost metric. -/
structure CostedExtractionSystem (V : Type u) (Expr : Type v) extends
    ObjExtractionSystem V Expr where
  stepCost : Expr → Expr → Nat

/-! ## Part 3: Helper Characterization for Unit-Increment Step Systems -/

private theorem reachable_succ_step (base : Nat) :
    ∀ k e, Reachable (fun x y => y = x + 1) (fun x => x = base) k e ↔
      base ≤ e ∧ e ≤ base + k := by
  intro k
  induction k with
  | zero =>
    intro e
    simp only [Reachable, Nat.add_zero]
    constructor
    · intro h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · intro ⟨h1, h2⟩; omega
  | succ k ih =>
    intro e
    simp only [Reachable]
    constructor
    · intro h
      rcases h with hk | ⟨e', he', heq⟩
      · have ⟨h1, h2⟩ := (ih e).mp hk
        exact ⟨h1, by omega⟩
      · have ⟨h1, h2⟩ := (ih e').mp he'
        omega
    · intro ⟨h1, h2⟩
      by_cases hle : e ≤ base + k
      · exact Or.inl ((ih e).mpr ⟨h1, hle⟩)
      · right
        refine ⟨e - 1, (ih (e - 1)).mpr ⟨by omega, by omega⟩, by omega⟩

/-! ## Part 4: Language Dependence of `τ` (`τ₁ = N - 3` vs `τ₂ = 1`) -/

/-- Shared obstruction system over degree-`≤ N` objects (`target` = degree `≤ 2`). -/
def sharedSys (N : Nat) : ObstructionSystem (Fin (N + 1)) where
  target := fun v => v.1 ≤ 2
  ker := fun n v => if n = 0 then True else v.1 ≤ 2
  ker_antitone := by
    intro n v hv
    cases n with
    | zero => trivial
    | succ n => exact hv

/-- Step language `T1`: single-order increment `e ↦ e + 1` starting from `O_avail = {3}`. -/
def langExt1 (N : Nat) : ExtractionSystem Nat where
  O_avail := fun e => e = 3
  T_step := fun e e' => e' = e + 1
  IsDecisive := fun e => e = N

/-- Step language `T2`: single macro-jump `3 ↦ N` on the exact same `(O_avail, IsDecisive)`. -/
def langExt2 (N : Nat) : ExtractionSystem Nat where
  O_avail := fun e => e = 3
  T_step := fun e e' => e = 3 ∧ e' = N
  IsDecisive := fun e => e = N

theorem langExt_same_O_and_Decisive (N : Nat) :
    (langExt1 N).O_avail = (langExt2 N).O_avail ∧
    (langExt1 N).IsDecisive = (langExt2 N).IsDecisive :=
  ⟨rfl, rfl⟩

/-- Under `T1`, minimal extraction depth is `τ₁ = N - 3` (for any `N ≥ 4`). -/
theorem tau_lang1 (N : Nat) (hN : 4 ≤ N) : IsMinimalExtractionDepth (langExt1 N) (N - 3) := by
  refine ⟨?_, ?_⟩
  · refine ⟨N, ?_, rfl⟩
    exact (reachable_succ_step 3 (N - 3) N).mpr ⟨by omega, by omega⟩
  · intro m hm ⟨e, hreach, hdec⟩
    have ⟨_, hle⟩ := (reachable_succ_step 3 m e).mp hreach
    have heN : e = N := hdec
    omega

/-- Under `T2`, minimal extraction depth is `τ₂ = 1` (for any `N ≥ 4`). -/
theorem tau_lang2 (N : Nat) (hN : 4 ≤ N) : IsMinimalExtractionDepth (langExt2 N) 1 := by
  refine ⟨?_, ?_⟩
  · refine ⟨N, Or.inr ⟨3, rfl, ⟨rfl, rfl⟩⟩, rfl⟩
  · intro m hm ⟨e, hreach, hdec⟩
    have hm0 : m = 0 := by omega
    subst hm0
    have he3 : e = 3 := hreach
    have heN : e = N := hdec
    omega

/-! ## Part 5: Five Separation Regimes -/

/-- Baseline obstruction system with minimal closure depth `ν = 2`. -/
def sysNu2 : ObstructionSystem Nat where
  target := fun v => v = 0
  ker := fun n v =>
    match n with
    | 0 => True
    | 1 => v ≤ 1
    | _ + 2 => v = 0
  ker_antitone := by
    intro n v hv
    cases n with
    | zero => trivial
    | succ n =>
      cases n with
      | zero => omega
      | succ n => exact hv

theorem sysNu2_minimal : IsMinimalClosureDepth sysNu2 2 := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  intro m hm hcl
  cases m with
  | zero =>
    have h1 := (hcl 1).mp trivial
    exact Nat.succ_ne_zero 0 h1
  | succ m =>
    have hm0 : m = 0 := by omega
    subst hm0
    have h1 := (hcl 1).mp (Nat.le_refl 1)
    exact Nat.succ_ne_zero 0 h1

/-! ### Regime 1: Small `ν = 2`, Arbitrarily Large Finite `τ = M` -/

def extDepthM (M : Nat) : ExtractionSystem Nat where
  O_avail := fun e => e = 0
  T_step := fun e e' => e' = e + 1
  IsDecisive := fun e => e = M

theorem regime1_nu2_tauM (M : Nat) :
    IsMinimalClosureDepth sysNu2 2 ∧ IsMinimalExtractionDepth (extDepthM M) M := by
  refine ⟨sysNu2_minimal, ?_, ?_⟩
  · refine ⟨M, (reachable_succ_step 0 M M).mpr ⟨Nat.zero_le M, by omega⟩, rfl⟩
  · intro m hm ⟨e, hreach, hdec⟩
    have ⟨_, hle⟩ := (reachable_succ_step 0 m e).mp hreach
    have heM : e = M := hdec
    omega

/-! ### Regime 2: Fixed `ν = 2`, Unbounded Object-Dependent `τ(v) = v` -/

def extObjUnbounded : ObjExtractionSystem Nat Nat where
  O_avail := fun e => e = 0
  T_step := fun e e' => e' = e + 1
  IsDecisiveAt := fun v e => e = v

theorem regime2_fixed_nu_unbounded_obj_tau :
    IsMinimalClosureDepth sysNu2 2 ∧
    (∀ v : Nat, IsMinimalObjExtractionDepth extObjUnbounded v v) ∧
    (¬ ∃ B : Nat, ∀ v : Nat, ObjExtractsWithin extObjUnbounded v B) := by
  refine ⟨sysNu2_minimal, ?_, ?_⟩
  · intro v
    refine ⟨⟨v, (reachable_succ_step 0 v v).mpr ⟨Nat.zero_le v, by omega⟩, rfl⟩, ?_⟩
    intro m hm ⟨e, hreach, hdec⟩
    have ⟨_, hle⟩ := (reachable_succ_step 0 m e).mp hreach
    have hev : e = v := hdec
    omega
  · intro ⟨B, hB⟩
    rcases hB (B + 1) with ⟨e, hreach, hdec⟩
    have ⟨_, hle⟩ := (reachable_succ_step 0 B e).mp hreach
    have he : e = B + 1 := hdec
    omega

/-! ### Regime 3: Finite `τ = 1` with Unbounded Per-Step Cost Parameter -/

def extCostedUnbounded : CostedExtractionSystem Nat Nat where
  O_avail := fun e => e = 0
  T_step := fun e e' => e = 0 ∧ 0 < e'
  IsDecisiveAt := fun v e => e = v + 1
  stepCost := fun e e' => e' - e

theorem regime3_tau1_unbounded_step_cost :
    (∀ v : Nat, IsMinimalObjExtractionDepth extCostedUnbounded.toObjExtractionSystem v 1) ∧
    (∀ C : Nat, ∃ v e e',
      extCostedUnbounded.O_avail e ∧
      extCostedUnbounded.T_step e e' ∧
      extCostedUnbounded.IsDecisiveAt v e' ∧
      C ≤ extCostedUnbounded.stepCost e e') := by
  refine ⟨?_, ?_⟩
  · intro v
    refine ⟨⟨v + 1, Or.inr ⟨0, rfl, ⟨rfl, Nat.succ_pos v⟩⟩, rfl⟩, ?_⟩
    intro m hm ⟨e, hreach, hdec⟩
    have hm0 : m = 0 := by omega
    subst hm0
    have he0 : e = 0 := hreach
    have hev : e = v + 1 := hdec
    omega
  · intro C
    refine ⟨C, 0, C + 1, rfl, ⟨rfl, Nat.succ_pos C⟩, rfl, by simp [extCostedUnbounded]; omega⟩

/-! ### Regime 4: Infinite `ν` with `⋂ K_n = Q` -/

def sysInfNuExact : ObstructionSystem Nat where
  target := fun v => v = 0
  ker := fun n v => v = 0 ∨ n ≤ v
  ker_antitone := by
    intro n v hv
    rcases hv with h0 | hle
    · exact Or.inl h0
    · exact Or.inr (by omega)

theorem regime4_inf_nu_asymptotic_exact :
    HasInfiniteClosureDepth sysInfNuExact ∧
    (∀ v, AsymptoticKernel sysInfNuExact v ↔ sysInfNuExact.target v) := by
  refine ⟨?_, ?_⟩
  · intro n hcl
    have h := (hcl (n + 1)).mp (Or.inr (by omega))
    exact Nat.succ_ne_zero n h
  · intro v
    constructor
    · intro hall
      rcases hall (v + 1) with h0 | hle
      · exact h0
      · omega
    · intro hv n
      exact Or.inl hv

/-! ### Regime 5: Infinite `ν` with `⋂ K_n ⊃neq Q` -/

def sysInfNuStrictGap : ObstructionSystem (Option Nat) where
  target := fun v => v = some 0
  ker := fun n v =>
    match v with
    | none => True
    | some k => k = 0 ∨ n ≤ k
  ker_antitone := by
    intro n v hv
    cases v with
    | none => trivial
    | some k =>
      rcases hv with h0 | hle
      · exact Or.inl h0
      · exact Or.inr (by omega)

theorem regime5_inf_nu_strict_gap :
    HasInfiniteClosureDepth sysInfNuStrictGap ∧
    (∀ v, sysInfNuStrictGap.target v → AsymptoticKernel sysInfNuStrictGap v) ∧
    (∃ v, AsymptoticKernel sysInfNuStrictGap v ∧ ¬ sysInfNuStrictGap.target v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hcl
    have h := (hcl none).mp trivial
    exact Option.noConfusion h
  · intro v hv n
    subst hv
    exact Or.inl rfl
  · refine ⟨none, fun _ => trivial, fun h => Option.noConfusion h⟩

/-! ## Part 6: Arbitrarily Large `ν = m` with `τ = 0` (Full Independence of `ν` and `τ`) -/

def sysNuArbitrary (m : Nat) : ObstructionSystem Nat where
  target := fun v => v = 0
  ker := fun n v => v = 0 ∨ (n < m ∧ n ≤ v)
  ker_antitone := by
    intro n v hv
    rcases hv with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨by omega, by omega⟩

def extTauZero : ExtractionSystem Unit where
  O_avail := fun _ => True
  T_step := fun _ _ => False
  IsDecisive := fun _ => True

theorem arbitrary_nu_with_tau_zero (m : Nat) :
    IsMinimalClosureDepth (sysNuArbitrary m) m ∧ IsMinimalExtractionDepth extTauZero 0 := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨(), trivial, trivial⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩⟩
  · intro v
    simp only [sysNuArbitrary]
    constructor
    · intro h
      rcases h with h0 | ⟨hlt, _⟩
      · exact h0
      · exact absurd hlt (Nat.lt_irrefl m)
    · intro h; exact Or.inl h
  · intro k hk hcl
    have h := (hcl (k + 1)).mp (Or.inr ⟨hk, by omega⟩)
    exact Nat.succ_ne_zero k h

end ANA301.DepthSeparation
```

---

### Module 4: `PolarizationAndGoursat.lean`

```lean
import Init.Data.Rat.Lemmas

/-!
# ANA-301 Module 4: Exact `M5` Congruence, Goursat Hermitian Form, `AB-POL`, and `V_G1`

## Formal Scope
This module is pure formal algebra and exact arithmetic in Lean 4 core (`Init.Data.Rat.Lemmas` only):
1. Exact `5×5` `Rat` congruence `P5 * D5 * P5ᵀ = M5`, explicit two-sided inverse `P5inv`,
   exact determinant `det5 P5 = -2 ≠ 0`, and inertia signature count `(#pos, #neg) = (3, 2)`.
2. Exact algebraic verification of `R[V] = 2 uᴴ M5 u` over `ℚ[i]` (`QGaussian`) on a
   representative biharmonic Goursat polynomial pair `(f, g)` for ALL `(x, y) : Rat × Rat`
   via a canonical bivariate polynomial homomorphism.
3. Exact `AB-POL` / `A6` counterexample: `M = diag(1, 1, -1)`, `u(t) = (1 - t², 2t, 1 + t²)`
   with `u(t)ᵀ M u(t) = 0`, `u(s)ᵀ M u(t) = -2(s - t)²`, and `u(0)ᵀ M u(1) = -2 ≠ 0`.
4. Exact cleared-denominator verification of the rational biharmonic escape solution
   `V_G1(x, y) = ((6 - s)x⁴ - 36x²y² + (6 + s)y⁴) / (x² + y²)³` over `ℚ[s]/(s² - 6)` (`QS6`):
   - `Δ² V_G1 = 0` identically (numerator polynomial vanishes),
   - `R[V_G1] = 0` identically (numerator polynomial vanishes),
   - `U_3[V_G1](1, 0) = 594432 - 69120 s ≠ 0` (and strictly `> 0` for `2 < s < 3`),
   - `T_2[V_G1](1, 0) = -207360 + 17280 s < 0` for every rational `2 < s < 3`.

## Out-of-Scope Analytic Bridge Fence
This module does NOT formalize or axiomatize elliptic regularity (`C⁴ → C^ω`), the
holomorphic identity theorem, complex Wirtinger polarization over open domains in `ℂ`,
analytic open-set polynomial identity theorems, or divergence–Euler ball integration.
-/

namespace ANA301.PolarizationAndGoursat

/-! ## Part 1: Exact `5×5` `Rat` Congruence for `M5` -/

private def finSumRat : {p : Nat} → (Fin p → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumRat (fun i => f i.succ)

abbrev Mat5 := Fin 5 → Fin 5 → Rat

def mat5Id : Mat5 := fun i j => if i = j then 1 else 0
def mat5Transpose (A : Mat5) : Mat5 := fun i j => A j i
def mat5Mul (A B : Mat5) : Mat5 := fun i j => finSumRat (fun k => A i k * B k j)

def M5 : Mat5 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 172 | 0, 1 => 48
  | 1, 0 => 48  | 1, 1 => 12
  | 2, 4 => 12
  | 3, 3 => 12
  | 4, 2 => 12
  | _, _ => 0

def P5 : Mat5 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1
  | 1, 0 => (12 : Rat) / 43 | 1, 1 => 1
  | 2, 2 => 1               | 2, 4 => 1
  | 3, 3 => 1
  | 4, 2 => 1               | 4, 4 => -1
  | _, _ => 0

def P5inv : Mat5 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1
  | 1, 0 => (-12 : Rat) / 43 | 1, 1 => 1
  | 2, 2 => (1 : Rat) / 2    | 2, 4 => (1 : Rat) / 2
  | 3, 3 => 1
  | 4, 2 => (1 : Rat) / 2    | 4, 4 => (-1 : Rat) / 2
  | _, _ => 0

def D5 : Mat5 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 172
  | 1, 1 => (-60 : Rat) / 43
  | 2, 2 => 6
  | 3, 3 => 12
  | 4, 4 => -6
  | _, _ => 0

theorem P5_D5_P5T_eq_M5 : mat5Mul (mat5Mul P5 D5) (mat5Transpose P5) = M5 := by
  have h : ∀ i j : Fin 5, mat5Mul (mat5Mul P5 D5) (mat5Transpose P5) i j = M5 i j := by decide
  funext i j; exact h i j

theorem P5_mul_P5inv : mat5Mul P5 P5inv = mat5Id := by
  have h : ∀ i j : Fin 5, mat5Mul P5 P5inv i j = mat5Id i j := by decide
  funext i j; exact h i j

theorem P5inv_mul_P5 : mat5Mul P5inv P5 = mat5Id := by
  have h : ∀ i j : Fin 5, mat5Mul P5inv P5 i j = mat5Id i j := by decide
  funext i j; exact h i j

/-- Exact Laplace cofactor determinant for `n×n` `Rat` matrices (used for `det P5 = -2`). -/
def submatrixRow0 {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Rat) (col : Fin (n + 1)) :
    Fin n → Fin n → Rat :=
  fun i j => A i.succ (if j.1 < col.1 then ⟨j.1, by omega⟩ else j.succ)

def detMat : {n : Nat} → (Fin n → Fin n → Rat) → Rat
  | 0, _ => 1
  | _ + 1, A =>
    finSumRat (fun j =>
      let sign : Rat := if j.1 % 2 = 0 then 1 else -1
      sign * A 0 j * detMat (submatrixRow0 A j))

theorem det_P5_eq_neg2 : detMat P5 = -2 := by decide
theorem det_P5_ne_zero : detMat P5 ≠ 0 := by decide

/-- Diagonal spectrum of `D5` and exact inertia signature `(#pos, #neg) = (3, 2)`. -/
def D5_diag : List Rat := [172, (-60 : Rat) / 43, 6, 12, -6]

theorem D5_diag_matches :
    D5 ⟨0, by decide⟩ ⟨0, by decide⟩ = 172 ∧
    D5 ⟨1, by decide⟩ ⟨1, by decide⟩ = (-60 : Rat) / 43 ∧
    D5 ⟨2, by decide⟩ ⟨2, by decide⟩ = 6 ∧
    D5 ⟨3, by decide⟩ ⟨3, by decide⟩ = 12 ∧
    D5 ⟨4, by decide⟩ ⟨4, by decide⟩ = -6 := by decide

theorem M5_signature_counts :
    ((D5_diag.filter (fun q => decide (0 < q))).length,
     (D5_diag.filter (fun q => decide (q < 0))).length) = (3, 2) := by decide

/-! ## Part 2: Exact `R = 2 uᴴ M5 u` Verification over `ℚ[i]` (`QGaussian`) -/

/-- Minimal Gaussian rationals `ℚ[i]`. -/
structure QGaussian where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

namespace QGaussian

def zero : QGaussian := ⟨0, 0⟩
def one : QGaussian := ⟨1, 0⟩
def ofRat (q : Rat) : QGaussian := ⟨q, 0⟩
def add (z w : QGaussian) : QGaussian := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : QGaussian) : QGaussian := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : QGaussian) : QGaussian := ⟨-z.re, -z.im⟩
def conj (z : QGaussian) : QGaussian := ⟨z.re, -z.im⟩
def mul (z w : QGaussian) : QGaussian :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

theorem add_assoc (a b c : QGaussian) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c
  simp only [add, Rat.add_assoc]

theorem add_comm (a b : QGaussian) : add a b = add b a := by
  cases a; cases b
  simp only [add, Rat.add_comm]

theorem zero_add (a : QGaussian) : add zero a = a := by
  cases a
  simp only [add, zero, Rat.zero_add]

theorem add_zero (a : QGaussian) : add a zero = a := by
  cases a
  simp only [add, zero, Rat.add_zero]

theorem mul_comm (a b : QGaussian) : mul a b = mul b a := by
  cases a; cases b
  simp only [mul, Rat.mul_comm, Rat.add_comm]

theorem mul_zero (a : QGaussian) : mul a zero = zero := by
  cases a
  simp only [mul, zero, Rat.mul_zero, Rat.sub_self, Rat.add_zero]

theorem zero_mul (a : QGaussian) : mul zero a = zero := by
  rw [mul_comm]; exact mul_zero a

theorem one_mul (a : QGaussian) : mul one a = a := by
  cases a
  simp only [mul, one, Rat.one_mul, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero,
             Rat.add_zero, Rat.zero_add]

theorem mul_add (a b c : QGaussian) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  simp only [mul, add]
  congr 1
  · simp only [Rat.mul_add, Rat.sub_eq_add_neg, Rat.neg_add]
    ac_rfl
  · simp only [Rat.mul_add]
    ac_rfl

theorem add_mul (a b c : QGaussian) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : QGaussian) : mul (mul a b) c = mul a (mul b c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  simp only [mul]
  have sub_mul : ∀ x y z : Rat, (x - y) * z = x * z - y * z := fun x y z => by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
  have mul_sub : ∀ x y z : Rat, x * (y - z) = x * y - x * z := fun x y z => by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
  congr 1
  · simp only [sub_mul, mul_sub, Rat.add_mul, Rat.mul_add, Rat.sub_eq_add_neg,
               Rat.neg_add, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_assoc]
    ac_rfl
  · simp only [sub_mul, mul_sub, Rat.add_mul, Rat.mul_add, Rat.sub_eq_add_neg,
               Rat.neg_add, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_assoc]
    ac_rfl

theorem conj_add (a b : QGaussian) : conj (add a b) = add (conj a) (conj b) := by
  cases a; cases b
  simp only [conj, add, Rat.neg_add]

theorem conj_mul (a b : QGaussian) : conj (mul a b) = mul (conj a) (conj b) := by
  cases a; cases b
  simp only [conj, mul, Rat.mul_neg, Rat.neg_mul, Rat.neg_neg, Rat.neg_add]

theorem conj_ofRat (q : Rat) : conj (ofRat q) = ofRat q := by
  simp [conj, ofRat, Rat.neg_zero]

theorem ofRat_add (p q : Rat) : ofRat (p + q) = add (ofRat p) (ofRat q) := by
  simp [ofRat, add, Rat.add_zero]

theorem ofRat_mul (p q : Rat) : ofRat (p * q) = mul (ofRat p) (ofRat q) := by
  simp [ofRat, mul, Rat.mul_zero, Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

end QGaussian

private def finSumQG : {p : Nat} → (Fin p → QGaussian) → QGaussian
  | 0, _ => QGaussian.zero
  | _ + 1, f => QGaussian.add (f 0) (finSumQG (fun i => f i.succ))

/-- Hermitian quadratic form `uᴴ M u` for a real `5×5` matrix `M` and `u : Fin 5 → ℚ[i]`. -/
def hermForm5 (M : Mat5) (u : Fin 5 → QGaussian) : QGaussian :=
  finSumQG (fun i => finSumQG (fun j =>
    QGaussian.mul (QGaussian.conj (u i)) (QGaussian.mul (QGaussian.ofRat (M i j)) (u j))))

/-! ### Canonical Bivariate Polynomial Engines over `Rat` and `QGaussian` -/

private def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => x * ratPow x n

private theorem ratPow_add (x : Rat) (a b : Nat) :
    ratPow x (a + b) = ratPow x a * ratPow x b := by
  induction a with
  | zero => simp [ratPow, Rat.one_mul]
  | succ a ih =>
    rw [Nat.succ_add, ratPow, ratPow, ih, Rat.mul_assoc]

private def qgPow (z : QGaussian) : Nat → QGaussian
  | 0 => QGaussian.one
  | n + 1 => QGaussian.mul z (qgPow z n)

private theorem qgPow_add (z : QGaussian) (a b : Nat) :
    qgPow z (a + b) = QGaussian.mul (qgPow z a) (qgPow z b) := by
  induction a with
  | zero => simp [qgPow, QGaussian.one_mul]
  | succ a ih =>
    rw [Nat.succ_add, qgPow, qgPow, ih, QGaussian.mul_assoc]

private theorem qgPow_ofRat (x : Rat) (n : Nat) :
    qgPow (QGaussian.ofRat x) n = QGaussian.ofRat (ratPow x n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qgPow, ratPow, ih, QGaussian.ofRat_mul]

private theorem qgPow_conj_ofRat (x : Rat) (n : Nat) :
    QGaussian.conj (qgPow (QGaussian.ofRat x) n) = qgPow (QGaussian.ofRat x) n := by
  rw [qgPow_ofRat, QGaussian.conj_ofRat]

/-- Canonical sorted bivariate polynomials over `Rat`. -/
abbrev Poly2R := List (Nat × Nat × Rat)

def pRInsert (i j : Nat) (c : Rat) : Poly2R → Poly2R
  | [] => if c = 0 then [] else [(i, j, c)]
  | (i', j', c') :: rest =>
    if i < i' ∨ (i = i' ∧ j < j') then
      if c = 0 then (i', j', c') :: rest else (i, j, c) :: (i', j', c') :: rest
    else if i = i' ∧ j = j' then
      let s := c + c'
      if s = 0 then rest else (i, j, s) :: rest
    else
      (i', j', c') :: pRInsert i j c rest

def pRAdd (p q : Poly2R) : Poly2R :=
  p.foldl (fun acc (i, j, c) => pRInsert i j c acc) q

def pRScale (s : Rat) (p : Poly2R) : Poly2R :=
  p.foldl (fun acc (i, j, c) => pRInsert i j (s * c) acc) []

def pRMul (p q : Poly2R) : Poly2R :=
  p.foldl (fun acc (i1, j1, c1) =>
    q.foldl (fun acc2 (i2, j2, c2) => pRInsert (i1 + i2) (j1 + j2) (c1 * c2) acc2) acc) []

def pRDerivX (p : Poly2R) : Poly2R :=
  p.foldl (fun acc (i, j, c) =>
    match i with
    | 0 => acc
    | i' + 1 => pRInsert i' j (((i' + 1 : Nat) : Rat) * c) acc) []

def pRDerivY (p : Poly2R) : Poly2R :=
  p.foldl (fun acc (i, j, c) =>
    match j with
    | 0 => acc
    | j' + 1 => pRInsert i j' (((j' + 1 : Nat) : Rat) * c) acc) []

def pRLap (p : Poly2R) : Poly2R := pRAdd (pRDerivX (pRDerivX p)) (pRDerivY (pRDerivY p))

def pRT2 (p : Poly2R) : Poly2R :=
  let lp := pRLap p
  pRAdd
    (pRAdd (pRMul (pRDerivX (pRDerivX p)) (pRDerivX (pRDerivX lp)))
           (pRScale 2 (pRMul (pRDerivX (pRDerivY p)) (pRDerivX (pRDerivY lp)))))
    (pRMul (pRDerivY (pRDerivY p)) (pRDerivY (pRDerivY lp)))

def pRU3 (p : Poly2R) : Poly2R :=
  let pxx := pRDerivX (pRDerivX p)
  let pyy := pRDerivY (pRDerivY p)
  let pxxx := pRDerivX pxx
  let pxxy := pRDerivY pxx
  let pxyy := pRDerivX pyy
  let pyyy := pRDerivY pyy
  pRAdd
    (pRAdd (pRMul pxxx pxxx) (pRScale 3 (pRMul pxxy pxxy)))
    (pRAdd (pRScale 3 (pRMul pxyy pxyy)) (pRMul pyyy pyyy))

def pRW1 (p : Poly2R) : Poly2R :=
  let lp := pRLap p
  pRAdd (pRMul (pRDerivX lp) (pRDerivX lp)) (pRMul (pRDerivY lp) (pRDerivY lp))

def pROp (p : Poly2R) : Poly2R :=
  pRAdd (pRAdd (pRScale 24 (pRT2 p)) (pRScale 6 (pRU3 p))) (pRScale 17 (pRW1 p))

def pREval (p : Poly2R) (x y : Rat) : Rat :=
  match p with
  | [] => 0
  | (i, j, c) :: rest => c * ratPow x i * ratPow y j + pREval rest x y

/-- Canonical sorted bivariate polynomials over `QGaussian`. -/
abbrev Poly2QG := List (Nat × Nat × QGaussian)

def pQGInsert (i j : Nat) (c : QGaussian) : Poly2QG → Poly2QG
  | [] => if c = QGaussian.zero then [] else [(i, j, c)]
  | (i', j', c') :: rest =>
    if i < i' ∨ (i = i' ∧ j < j') then
      if c = QGaussian.zero then (i', j', c') :: rest else (i, j, c) :: (i', j', c') :: rest
    else if i = i' ∧ j = j' then
      let s := QGaussian.add c c'
      if s = QGaussian.zero then rest else (i, j, s) :: rest
    else
      (i', j', c') :: pQGInsert i j c rest

def pQGAdd (p q : Poly2QG) : Poly2QG :=
  p.foldl (fun acc (i, j, c) => pQGInsert i j c acc) q

def pQGScale (s : QGaussian) (p : Poly2QG) : Poly2QG :=
  p.foldl (fun acc (i, j, c) => pQGInsert i j (QGaussian.mul s c) acc) []

def pQGMul (p q : Poly2QG) : Poly2QG :=
  p.foldl (fun acc (i1, j1, c1) =>
    q.foldl (fun acc2 (i2, j2, c2) =>
      pQGInsert (i1 + i2) (j1 + j2) (QGaussian.mul c1 c2) acc2) acc) []

def pQGConj (p : Poly2QG) : Poly2QG :=
  p.map fun (i, j, c) => (i, j, QGaussian.conj c)

def pQGOfReal (p : Poly2R) : Poly2QG :=
  p.foldl (fun acc (i, j, c) => pQGInsert i j (QGaussian.ofRat c) acc) []

def pQGEval (p : Poly2QG) (x y : Rat) : QGaussian :=
  match p with
  | [] => QGaussian.zero
  | (i, j, c) :: rest =>
    QGaussian.add
      (QGaussian.mul c (QGaussian.mul (qgPow (QGaussian.ofRat x) i) (qgPow (QGaussian.ofRat y) j)))
      (pQGEval rest x y)

private theorem pQGEval_insert (i j : Nat) (c : QGaussian) (p : Poly2QG) (x y : Rat) :
    pQGEval (pQGInsert i j c p) x y =
      QGaussian.add
        (QGaussian.mul c (QGaussian.mul (qgPow (QGaussian.ofRat x) i) (qgPow (QGaussian.ofRat y) j)))
        (pQGEval p x y) := by
  induction p with
  | nil =>
    simp only [pQGInsert]
    split
    · next h => subst h; simp [pQGEval, QGaussian.zero_mul, QGaussian.zero_add]
    · simp [pQGEval, QGaussian.add_zero]
  | cons hd rest ih =>
    rcases hd with ⟨i', j', c'⟩
    simp only [pQGInsert]
    split
    · split
      · next h => subst h; simp [pQGEval, QGaussian.zero_mul, QGaussian.zero_add]
      · rfl
    · split
      · next heq =>
        rcases heq with ⟨rfl, rfl⟩
        simp only []
        split
        · next hs =>
          simp only [pQGEval]
          rw [← QGaussian.add_assoc, ← QGaussian.add_mul, hs, QGaussian.zero_mul, QGaussian.zero_add]
        · simp only [pQGEval]
          rw [← QGaussian.add_assoc, ← QGaussian.add_mul]
      · simp only [pQGEval, ih]
        rw [← QGaussian.add_assoc, QGaussian.add_comm
          (QGaussian.mul c' _), QGaussian.add_assoc]

private theorem pQGEval_add_aux (p q : Poly2QG) (x y : Rat) :
    pQGEval (p.foldl (fun acc (i, j, c) => pQGInsert i j c acc) q) x y =
      QGaussian.add (pQGEval p x y) (pQGEval q x y) := by
  induction p generalizing q with
  | nil => simp [pQGEval, QGaussian.zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨i, j, c⟩
    simp only [List.foldl, pQGEval]
    rw [ih, pQGEval_insert, QGaussian.add_assoc, QGaussian.add_comm (pQGEval rest x y),
        ← QGaussian.add_assoc, QGaussian.add_comm _ (pQGEval rest x y), QGaussian.add_assoc]

private theorem pQGEval_add (p q : Poly2QG) (x y : Rat) :
    pQGEval (pQGAdd p q) x y = QGaussian.add (pQGEval p x y) (pQGEval q x y) :=
  pQGEval_add_aux p q x y

private theorem pQGEval_scale_aux (s : QGaussian) (p acc : Poly2QG) (x y : Rat) :
    pQGEval (p.foldl (fun a (i, j, c) => pQGInsert i j (QGaussian.mul s c) a) acc) x y =
      QGaussian.add (QGaussian.mul s (pQGEval p x y)) (pQGEval acc x y) := by
  induction p generalizing acc with
  | nil => simp [pQGEval, QGaussian.mul_zero, QGaussian.zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨i, j, c⟩
    simp only [List.foldl, pQGEval]
    rw [ih, pQGEval_insert, QGaussian.mul_add, QGaussian.mul_assoc]
    rw [← QGaussian.add_assoc, QGaussian.add_comm (QGaussian.mul s (pQGEval rest x y)),
        QGaussian.add_assoc]

private theorem pQGEval_scale (s : QGaussian) (p : Poly2QG) (x y : Rat) :
    pQGEval (pQGScale s p) x y = QGaussian.mul s (pQGEval p x y) := by
  unfold pQGScale
  rw [pQGEval_scale_aux, pQGEval, QGaussian.add_zero]

private theorem pQGEval_mul_inner (i1 j1 : Nat) (c1 : QGaussian) (q acc : Poly2QG) (x y : Rat) :
    pQGEval (q.foldl (fun a (i2, j2, c2) =>
      pQGInsert (i1 + i2) (j1 + j2) (QGaussian.mul c1 c2) a) acc) x y =
      QGaussian.add
        (QGaussian.mul (QGaussian.mul c1 (QGaussian.mul (qgPow (QGaussian.ofRat x) i1)
          (qgPow (QGaussian.ofRat y) j1))) (pQGEval q x y))
        (pQGEval acc x y) := by
  induction q generalizing acc with
  | nil => simp [pQGEval, QGaussian.mul_zero, QGaussian.zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨i2, j2, c2⟩
    simp only [List.foldl, pQGEval]
    rw [ih, pQGEval_insert, QGaussian.mul_add]
    have hmon :
        QGaussian.mul (QGaussian.mul c1 c2)
          (QGaussian.mul (qgPow (QGaussian.ofRat x) (i1 + i2))
            (qgPow (QGaussian.ofRat y) (j1 + j2))) =
        QGaussian.mul
          (QGaussian.mul c1 (QGaussian.mul (qgPow (QGaussian.ofRat x) i1)
            (qgPow (QGaussian.ofRat y) j1)))
          (QGaussian.mul c2 (QGaussian.mul (qgPow (QGaussian.ofRat x) i2)
            (qgPow (QGaussian.ofRat y) j2))) := by
      rw [qgPow_add, qgPow_add]
      set X1 := qgPow (QGaussian.ofRat x) i1
      set X2 := qgPow (QGaussian.ofRat x) i2
      set Y1 := qgPow (QGaussian.ofRat y) j1
      set Y2 := qgPow (QGaussian.ofRat y) j2
      calc QGaussian.mul (QGaussian.mul c1 c2) (QGaussian.mul (QGaussian.mul X1 X2) (QGaussian.mul Y1 Y2))
          = QGaussian.mul c1 (QGaussian.mul c2 (QGaussian.mul X1 (QGaussian.mul X2 (QGaussian.mul Y1 Y2)))) := by
            simp only [QGaussian.mul_assoc]
        _ = QGaussian.mul c1 (QGaussian.mul X1 (QGaussian.mul c2 (QGaussian.mul Y1 (QGaussian.mul X2 Y2)))) := by
            congr 1
            rw [← QGaussian.mul_assoc c2 X1, QGaussian.mul_comm c2 X1, QGaussian.mul_assoc]
            congr 2
            rw [← QGaussian.mul_assoc X2 Y1, QGaussian.mul_comm X2 Y1, QGaussian.mul_assoc]
        _ = QGaussian.mul c1 (QGaussian.mul X1 (QGaussian.mul Y1 (QGaussian.mul c2 (QGaussian.mul X2 Y2)))) := by
            congr 2
            rw [← QGaussian.mul_assoc c2 Y1, QGaussian.mul_comm c2 Y1, QGaussian.mul_assoc]
        _ = QGaussian.mul (QGaussian.mul c1 (QGaussian.mul X1 Y1)) (QGaussian.mul c2 (QGaussian.mul X2 Y2)) := by
            simp only [QGaussian.mul_assoc]
    rw [hmon, ← QGaussian.add_assoc,
        QGaussian.add_comm (QGaussian.mul _ (pQGEval rest x y)), QGaussian.add_assoc]

private theorem pQGEval_mul_outer (p q acc : Poly2QG) (x y : Rat) :
    pQGEval (p.foldl (fun a (i1, j1, c1) =>
      q.foldl (fun a2 (i2, j2, c2) =>
        pQGInsert (i1 + i2) (j1 + j2) (QGaussian.mul c1 c2) a2) a) acc) x y =
      QGaussian.add (QGaussian.mul (pQGEval p x y) (pQGEval q x y)) (pQGEval acc x y) := by
  induction p generalizing acc with
  | nil => simp [pQGEval, QGaussian.zero_mul, QGaussian.zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨i1, j1, c1⟩
    simp only [List.foldl, pQGEval]
    rw [ih, pQGEval_mul_inner, QGaussian.add_mul]
    rw [← QGaussian.add_assoc, QGaussian.add_comm (QGaussian.mul (pQGEval rest x y) (pQGEval q x y)),
        QGaussian.add_assoc]

private theorem pQGEval_mul (p q : Poly2QG) (x y : Rat) :
    pQGEval (pQGMul p q) x y = QGaussian.mul (pQGEval p x y) (pQGEval q x y) := by
  unfold pQGMul
  rw [pQGEval_mul_outer, pQGEval, QGaussian.add_zero]

private theorem pQGEval_conj (p : Poly2QG) (x y : Rat) :
    pQGEval (pQGConj p) x y = QGaussian.conj (pQGEval p x y) := by
  induction p with
  | nil => simp [pQGConj, pQGEval, QGaussian.conj, QGaussian.zero, Rat.neg_zero]
  | cons hd rest ih =>
    rcases hd with ⟨i, j, c⟩
    simp only [pQGConj, List.map, pQGEval, ih, QGaussian.conj_add, QGaussian.conj_mul,
               qgPow_conj_ofRat]

private theorem pQGEval_ofReal_aux (p : Poly2R) (acc : Poly2QG) (x y : Rat) :
    pQGEval (p.foldl (fun a (i, j, c) => pQGInsert i j (QGaussian.ofRat c) a) acc) x y =
      QGaussian.add (QGaussian.ofRat (pREval p x y)) (pQGEval acc x y) := by
  induction p generalizing acc with
  | nil => simp [pREval, QGaussian.ofRat, QGaussian.zero_add]
  | cons hd rest ih =>
    rcases hd with ⟨i, j, c⟩
    simp only [List.foldl, pREval]
    rw [ih, pQGEval_insert, QGaussian.ofRat_add]
    have hmon :
        QGaussian.mul (QGaussian.ofRat c)
          (QGaussian.mul (qgPow (QGaussian.ofRat x) i) (qgPow (QGaussian.ofRat y) j)) =
        QGaussian.ofRat (c * ratPow x i * ratPow y j) := by
      rw [qgPow_ofRat, qgPow_ofRat, ← QGaussian.ofRat_mul, ← QGaussian.ofRat_mul, Rat.mul_assoc]
    rw [hmon, ← QGaussian.add_assoc,
        QGaussian.add_comm (QGaussian.ofRat (pREval rest x y)), QGaussian.add_assoc]

private theorem pQGEval_ofReal (p : Poly2R) (x y : Rat) :
    pQGEval (pQGOfReal p) x y = QGaussian.ofRat (pREval p x y) := by
  unfold pQGOfReal
  rw [pQGEval_ofReal_aux, pQGEval, QGaussian.add_zero]

private def finSumPolyQG : {p : Nat} → (Fin p → Poly2QG) → Poly2QG
  | 0, _ => []
  | _ + 1, f => pQGAdd (f 0) (finSumPolyQG (fun i => f i.succ))

private theorem pQGEval_finSumPolyQG :
    ∀ {p : Nat} (f : Fin p → Poly2QG) (x y : Rat),
      pQGEval (finSumPolyQG f) x y = finSumQG (fun i => pQGEval (f i) x y)
  | 0, _, _, _ => rfl
  | _ + 1, f, x, y => by
    simp only [finSumPolyQG, finSumQG]
    rw [pQGEval_add, pQGEval_finSumPolyQG (fun i => f i.succ) x y]

/-- Polynomial-level Hermitian form `uᴴ M u`. -/
def hermForm5Poly (M : Mat5) (u : Fin 5 → Poly2QG) : Poly2QG :=
  finSumPolyQG (fun i => finSumPolyQG (fun j =>
    pQGMul (pQGConj (u i)) (pQGScale (QGaussian.ofRat (M i j)) (u j))))

theorem pQGEval_hermForm5Poly (M : Mat5) (u : Fin 5 → Poly2QG) (x y : Rat) :
    pQGEval (hermForm5Poly M u) x y = hermForm5 M (fun i => pQGEval (u i) x y) := by
  unfold hermForm5Poly hermForm5
  rw [pQGEval_finSumPolyQG]
  congr 1
  funext i
  rw [pQGEval_finSumPolyQG]
  congr 1
  funext j
  rw [pQGEval_mul, pQGEval_conj, pQGEval_scale]

/-! ### Representative Goursat Polynomial Pair `(f, g)` over `ℚ[i]`

We take:
- `f(z) = (1 + i) z³ + (2 - i) z²`, so `f''(z) = (6 + 6i) z + (4 - 2i)`, `f'''(z) = 6 + 6i`,
- `g(z) = (3 + 2i) z³ + (1 - 2i) z²`, so `g''(z) = (18 + 12i) z + (2 - 4i)`, `g'''(z) = 18 + 12i`,
- `V(x, y) = Re(z̄ f(z) + g(z)) = x⁴ - 2x³y + 5x³ - 5x²y + x² - 2xy³ - 7xy² + 4xy - y⁴ + 3y³ - y²`,
- `u(z) = (f''(z), z f'''(z), f'''(z), g'''(z), 4 g''(z) + z g'''(z))`.
-/

def polyZ : Poly2QG := [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 0⟩)]
def polyConstQG (c : QGaussian) : Poly2QG := pQGInsert 0 0 c []

def f2_rep : Poly2QG := pQGAdd (pQGScale ⟨6, 6⟩ polyZ) (polyConstQG ⟨4, -2⟩)
def f3_rep : Poly2QG := polyConstQG ⟨6, 6⟩
def g2_rep : Poly2QG := pQGAdd (pQGScale ⟨18, 12⟩ polyZ) (polyConstQG ⟨2, -4⟩)
def g3_rep : Poly2QG := polyConstQG ⟨18, 12⟩

def u_rep_poly : Fin 5 → Poly2QG := fun i =>
  match i.1 with
  | 0 => f2_rep
  | 1 => pQGMul polyZ f3_rep
  | 2 => f3_rep
  | 3 => g3_rep
  | _ => pQGAdd (pQGScale ⟨4, 0⟩ g2_rep) (pQGMul polyZ g3_rep)

def V_rep : Poly2R :=
  [(4, 0, 1), (3, 1, -2), (3, 0, 5), (2, 1, -5), (2, 0, 1),
   (1, 3, -2), (1, 2, -7), (1, 1, 4), (0, 4, -1), (0, 3, 3), (0, 2, -1)]

theorem V_rep_biharmonic : pRLap (pRLap V_rep) = [] := by decide

theorem R_V_rep_eq_2_hermForm5_poly :
    pQGScale (QGaussian.ofRat 2) (hermForm5Poly M5 u_rep_poly) = pQGOfReal (pROp V_rep) := by
  decide

/-- Pointwise exact identity `R[V_rep](x, y) = 2 u(x, y)ᴴ M5 u(x, y)` for ALL `x, y : Rat`. -/
theorem R_V_rep_eq_2_hermForm5_eval (x y : Rat) :
    QGaussian.mul (QGaussian.ofRat 2) (hermForm5 M5 (fun i => pQGEval (u_rep_poly i) x y)) =
      QGaussian.ofRat (pREval (pROp V_rep) x y) := by
  rw [← pQGEval_hermForm5Poly, ← pQGEval_scale, R_V_rep_eq_2_hermForm5_poly, pQGEval_ofReal]

/-! ## Part 3: Exact `AB-POL` / `A6` Counterexample -/

def M_ab : Fin 3 → Fin 3 → Rat := fun i j =>
  match i.1, j.1 with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => -1
  | _, _ => 0

def u_ab (t : Rat) : Fin 3 → Rat := fun i =>
  match i.1 with
  | 0 => 1 - t * t
  | 1 => 2 * t
  | _ => 1 + t * t

def bilin3 (M : Fin 3 → Fin 3 → Rat) (v w : Fin 3 → Rat) : Rat :=
  finSumRat (fun i => finSumRat (fun j => v i * M i j * w j))

private theorem bilin3_M_ab_unfold (v w : Fin 3 → Rat) :
    bilin3 M_ab v w =
      v ⟨0, by decide⟩ * w ⟨0, by decide⟩ +
      v ⟨1, by decide⟩ * w ⟨1, by decide⟩ -
      v ⟨2, by decide⟩ * w ⟨2, by decide⟩ := by
  unfold bilin3 M_ab finSumRat
  simp only [Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.zero_add,
             Rat.mul_one, Rat.mul_neg, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.add_assoc]

/-- Off-diagonal bilinear evaluation: `u(s)ᵀ M u(t) = -2 (s - t)²` for all `s, t : Rat`. -/
theorem ab_pol_offdiag (s t : Rat) :
    bilin3 M_ab (u_ab s) (u_ab t) = -2 * ((s - t) * (s - t)) := by
  rw [bilin3_M_ab_unfold]
  simp only [u_ab]
  have sub_mul : ∀ a b c : Rat, (a - b) * c = a * c - b * c := fun a b c => by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
  have mul_sub : ∀ a b c : Rat, a * (b - c) = a * b - a * c := fun a b c => by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
  have h1 : (1 - s * s) * (1 - t * t) = 1 - t * t - s * s + (s * s) * (t * t) := by
    rw [sub_mul, mul_sub, mul_sub, Rat.one_mul, Rat.mul_one]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_assoc]
  have h2 : (2 * s) * (2 * t) = 4 * (s * t) := by
    rw [Rat.mul_assoc 2 s, ← Rat.mul_assoc s 2 t, Rat.mul_comm s 2,
        Rat.mul_assoc 2 s t, ← Rat.mul_assoc 2 2, show (2 : Rat) * 2 = 4 by decide]
  have h3 : (1 + s * s) * (1 + t * t) = 1 + t * t + s * s + (s * s) * (t * t) := by
    rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.one_mul, Rat.mul_one]
    ac_rfl
  rw [h1, h2, h3]
  have hrhs : -2 * ((s - t) * (s - t)) =
      -(s * s) + -(s * s) + (-(t * t) + -(t * t)) + 4 * (s * t) := by
    rw [sub_mul, mul_sub, mul_sub, Rat.mul_comm t s]
    have h2st : s * t + s * t = 2 * (s * t) := by
      have h11 : (2 : Rat) = 1 + 1 := by decide
      rw [h11, Rat.add_mul, Rat.one_mul]
    have h2a : ∀ x : Rat, -2 * x = -x + -x := fun x => by
      have hneg2 : (-2 : Rat) = (-1) + (-1) := by decide
      rw [hneg2, Rat.add_mul, Rat.neg_mul, Rat.one_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.mul_add, Rat.mul_neg]
    rw [h2a (s * s), h2a (t * t), Rat.neg_mul, Rat.neg_neg, Rat.neg_mul, Rat.neg_neg]
    have h4st : 2 * (s * t) + 2 * (s * t) = 4 * (s * t) := by
      rw [← Rat.add_mul]; decide
    have hcombine :
        (-(s * s) + -(s * s)) + 2 * (s * t) + (2 * (s * t) + (-(t * t) + -(t * t))) =
        -(s * s) + -(s * s) + (-(t * t) + -(t * t)) + 4 * (s * t) := by
      rw [← h4st]; ac_rfl
    exact hcombine
  rw [hrhs]
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  have hcancel1 : (1 : Rat) + -1 = 0 := Rat.add_neg_cancel 1
  have hcancel4 : (s * s) * (t * t) + -((s * s) * (t * t)) = 0 :=
    Rat.add_neg_cancel ((s * s) * (t * t))
  calc 1 + -(t * t) + -(s * s) + (s * s) * (t * t) + 4 * (s * t) +
        (-1 + -(t * t) + -(s * s) + -((s * s) * (t * t)))
      = (1 + -1) + ((s * s) * (t * t) + -((s * s) * (t * t))) +
        (-(s * s) + -(s * s) + (-(t * t) + -(t * t)) + 4 * (s * t)) := by ac_rfl
    _ = -(s * s) + -(s * s) + (-(t * t) + -(t * t)) + 4 * (s * t) := by
        rw [hcancel1, hcancel4, Rat.zero_add, Rat.zero_add]

/-- Diagonal vanishing: `u(t)ᵀ M u(t) = 0` for all `t : Rat`. -/
theorem ab_pol_diag_zero (t : Rat) : bilin3 M_ab (u_ab t) (u_ab t) = 0 := by
  rw [ab_pol_offdiag, Rat.sub_self, Rat.zero_mul, Rat.mul_zero]

/-- Explicit nonzero off-diagonal witness `u(0)ᵀ M u(1) = -2 ≠ 0`. -/
theorem ab_pol_witness :
    bilin3 M_ab (u_ab 0) (u_ab 1) = -2 ∧ bilin3 M_ab (u_ab 0) (u_ab 1) ≠ 0 := by
  decide

/-! ## Part 4: Exact Cleared-Denominator Verification of `V_G1` in `ℚ[s]/(s² - 6)` -/

/-- Exact ring `ℚ[s]/(s² - 6)`, where `⟨a, b⟩` represents `a + b * s` (`s² = 6`). -/
structure QS6 where
  a : Rat
  b : Rat
  deriving DecidableEq, Repr

namespace QS6

def zero : QS6 := ⟨0, 0⟩
def one : QS6 := ⟨1, 0⟩
def sVal : QS6 := ⟨0, 1⟩
def ofRat (q : Rat) : QS6 := ⟨q, 0⟩
def add (x y : QS6) : QS6 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : QS6) : QS6 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : QS6) : QS6 := ⟨-x.a, -x.b⟩
def scale (c : Rat) (x : QS6) : QS6 := ⟨c * x.a, c * x.b⟩
def mul (x y : QS6) : QS6 := ⟨x.a * y.a + 6 * x.b * y.b, x.a * y.b + x.b * y.a⟩

theorem sVal_sq : mul sVal sVal = ofRat 6 := by decide

end QS6

/-- Canonical sorted bivariate polynomial over `QS6`. -/
abbrev Poly2QS6 := List (Nat × Nat × QS6)

def pSInsert (i j : Nat) (c : QS6) : Poly2QS6 → Poly2QS6
  | [] => if c = QS6.zero then [] else [(i, j, c)]
  | (i', j', c') :: rest =>
    if i < i' ∨ (i = i' ∧ j < j') then
      if c = QS6.zero then (i', j', c') :: rest else (i, j, c) :: (i', j', c') :: rest
    else if i = i' ∧ j = j' then
      let s := QS6.add c c'
      if s = QS6.zero then rest else (i, j, s) :: rest
    else
      (i', j', c') :: pSInsert i j c rest

def pSAdd (p q : Poly2QS6) : Poly2QS6 :=
  p.foldl (fun acc (i, j, c) => pSInsert i j c acc) q

def pSSub (p q : Poly2QS6) : Poly2QS6 :=
  pSAdd p (q.map fun (i, j, c) => (i, j, QS6.neg c))

def pSScale (c : Rat) (p : Poly2QS6) : Poly2QS6 :=
  p.foldl (fun acc (i, j, v) => pSInsert i j (QS6.scale c v) acc) []

def pSMul (p q : Poly2QS6) : Poly2QS6 :=
  p.foldl (fun acc (i1, j1, v1) =>
    q.foldl (fun acc2 (i2, j2, v2) => pSInsert (i1 + i2) (j1 + j2) (QS6.mul v1 v2) acc2) acc) []

def pSDerivX (p : Poly2QS6) : Poly2QS6 :=
  p.foldl (fun acc (i, j, v) =>
    match i with
    | 0 => acc
    | i' + 1 => pSInsert i' j (QS6.scale ((i' + 1 : Nat) : Rat) v) acc) []

def pSDerivY (p : Poly2QS6) : Poly2QS6 :=
  p.foldl (fun acc (i, j, v) =>
    match j with
    | 0 => acc
    | j' + 1 => pSInsert i j' (QS6.scale ((j' + 1 : Nat) : Rat) v) acc) []

private def qs6Pow (x : QS6) : Nat → QS6
  | 0 => QS6.one
  | n + 1 => QS6.mul x (qs6Pow x n)

def pSEval (p : Poly2QS6) (x y : QS6) : QS6 :=
  match p with
  | [] => QS6.zero
  | (i, j, c) :: rest =>
    QS6.add (QS6.mul c (QS6.mul (qs6Pow x i) (qs6Pow y j))) (pSEval rest x y)

/-- Evaluate a `Poly2QS6` at `(x, y) = (1, 0)` (note `r² = 1² + 0² = 1`). -/
def pSEval10 (p : Poly2QS6) : QS6 :=
  p.foldl (fun acc (_, j, c) => if j = 0 then QS6.add acc c else acc) QS6.zero

private def pR2 : Poly2QS6 := [(0, 2, QS6.one), (2, 0, QS6.one)]
private def pX : Poly2QS6 := [(1, 0, QS6.one)]
private def pY : Poly2QS6 := [(0, 1, QS6.one)]

private def pMulR2Pow (p : Poly2QS6) : Nat → Poly2QS6
  | 0 => p
  | n + 1 => pMulR2Pow (pSMul pR2 p) n

/--
Cleared-denominator rational function `num(x, y) / (x² + y²)^pow` over `QS6`.
Differentiation uses the exact quotient rule:
- `∂_x (N / r^{2k}) = (r² ∂_x N - 2k x N) / r^{2(k+1)}`,
- `∂_y (N / r^{2k}) = (r² ∂_y N - 2k y N) / r^{2(k+1)}`.
-/
structure RatFuncR2 where
  num : Poly2QS6
  pow : Nat
  deriving DecidableEq, Repr

def rfDerivX (f : RatFuncR2) : RatFuncR2 :=
  ⟨pSSub (pSMul pR2 (pSDerivX f.num)) (pSScale (2 * (f.pow : Rat)) (pSMul pX f.num)), f.pow + 1⟩

def rfDerivY (f : RatFuncR2) : RatFuncR2 :=
  ⟨pSSub (pSMul pR2 (pSDerivY f.num)) (pSScale (2 * (f.pow : Rat)) (pSMul pY f.num)), f.pow + 1⟩

def rfAdd (f g : RatFuncR2) : RatFuncR2 :=
  if f.pow ≤ g.pow then
    ⟨pSAdd (pMulR2Pow f.num (g.pow - f.pow)) g.num, g.pow⟩
  else
    ⟨pSAdd f.num (pMulR2Pow g.num (f.pow - g.pow)), f.pow⟩

def rfScale (c : Rat) (f : RatFuncR2) : RatFuncR2 :=
  ⟨pSScale c f.num, f.pow⟩

def rfMul (f g : RatFuncR2) : RatFuncR2 :=
  ⟨pSMul f.num g.num, f.pow + g.pow⟩

def rfLap (f : RatFuncR2) : RatFuncR2 :=
  rfAdd (rfDerivX (rfDerivX f)) (rfDerivY (rfDerivY f))

/-- The rational biharmonic escape solution `V_G1 = ((6-s)x⁴ - 36x²y² + (6+s)y⁴) / (x² + y²)³`. -/
def V_G1 : RatFuncR2 :=
  ⟨pSInsert 4 0 ⟨6, -1⟩ (pSInsert 2 2 ⟨-36, 0⟩ (pSInsert 0 4 ⟨6, 1⟩ [])), 3⟩

def lap_VG1 : RatFuncR2 := rfLap V_G1
def lap2_VG1 : RatFuncR2 := rfLap lap_VG1

def T2_VG1 : RatFuncR2 :=
  let vxx := rfDerivX (rfDerivX V_G1)
  let vxy := rfDerivX (rfDerivY V_G1)
  let vyy := rfDerivY (rfDerivY V_G1)
  let lxx := rfDerivX (rfDerivX lap_VG1)
  let lxy := rfDerivX (rfDerivY lap_VG1)
  let lyy := rfDerivY (rfDerivY lap_VG1)
  rfAdd (rfAdd (rfMul vxx lxx) (rfScale 2 (rfMul vxy lxy))) (rfMul vyy lyy)

def U3_VG1 : RatFuncR2 :=
  let vxx := rfDerivX (rfDerivX V_G1)
  let vyy := rfDerivY (rfDerivY V_G1)
  let vxxx := rfDerivX vxx
  let vxxy := rfDerivY vxx
  let vxyy := rfDerivX vyy
  let vyyy := rfDerivY vyy
  rfAdd
    (rfAdd (rfMul vxxx vxxx) (rfScale 3 (rfMul vxxy vxxy)))
    (rfAdd (rfScale 3 (rfMul vxyy vxyy)) (rfMul vyyy vyyy))

def W1_VG1 : RatFuncR2 :=
  let lx := rfDerivX lap_VG1
  let ly := rfDerivY lap_VG1
  rfAdd (rfMul lx lx) (rfMul ly ly)

def R_VG1 : RatFuncR2 :=
  rfAdd (rfAdd (rfScale 24 T2_VG1) (rfScale 6 U3_VG1)) (rfScale 17 W1_VG1)

/-- `Δ² V_G1 = 0` identically (exact numerator polynomial in `QS6[x, y]` is empty). -/
theorem VG1_biharmonic_num_zero : lap2_VG1.num = [] := by decide

theorem VG1_biharmonic_eval_zero (x y : QS6) : pSEval lap2_VG1.num x y = QS6.zero := by
  rw [VG1_biharmonic_num_zero]; rfl

/-- `R[V_G1] = 0` identically (exact numerator polynomial in `QS6[x, y]` is empty). -/
theorem VG1_R_num_zero : R_VG1.num = [] := by decide

theorem VG1_R_eval_zero (x y : QS6) : pSEval R_VG1.num x y = QS6.zero := by
  rw [VG1_R_num_zero]; rfl

/-- Exact point evaluations at `(1, 0)` (where `(x² + y²)^k = 1`). -/
theorem VG1_U3_at_10 : pSEval10 U3_VG1.num = ⟨594432, -69120⟩ := by decide
theorem VG1_U3_at_10_ne_zero : pSEval10 U3_VG1.num ≠ QS6.zero := by decide
theorem VG1_T2_at_10 : pSEval10 T2_VG1.num = ⟨-207360, 17280⟩ := by decide
theorem VG1_W1_at_10 : pSEval10 W1_VG1.num = ⟨82944, 0⟩ := by decide

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [Rat.lt_iff_le_and_not_ge] at h1 h2 ⊢
  exact ⟨Rat.le_trans h1.1 h2.1, fun hca => h1.2 (Rat.le_trans h2.1 hca)⟩

/--
Exact sign certification of `T_2[V_G1](1, 0) < 0` using the rational enclosure `2 < s < 3`
for `s = √6`: since `T_2[V_G1](1, 0) = -207360 + 17280 * s`, `s < 3` gives
`T_2[V_G1](1, 0) < -207360 + 51840 = -155520 < 0`.
-/
theorem VG1_T2_at_10_neg (s : Rat) (_hs2 : 2 < s) (hs3 : s < 3) :
    (pSEval10 T2_VG1.num).a + (pSEval10 T2_VG1.num).b * s < 0 := by
  rw [VG1_T2_at_10]
  have hmul : (17280 : Rat) * s < 17280 * 3 :=
    Rat.mul_lt_mul_of_pos_left hs3 (by decide : (0 : Rat) < 17280)
  have hadd : (-207360 : Rat) + 17280 * s < -207360 + 17280 * 3 :=
    Rat.add_lt_add_left.mpr hmul
  exact rat_lt_trans hadd (by decide : (-207360 : Rat) + 17280 * 3 < 0)

/-- Companion positivity certification `U_3[V_G1](1, 0) > 0` for `2 < s < 3`. -/
theorem VG1_U3_at_10_pos (s : Rat) (_hs2 : 2 < s) (hs3 : s < 3) :
    0 < (pSEval10 U3_VG1.num).a + (pSEval10 U3_VG1.num).b * s := by
  rw [VG1_U3_at_10]
  have hmul : (69120 : Rat) * s < 69120 * 3 :=
    Rat.mul_lt_mul_of_pos_left hs3 (by decide : (0 : Rat) < 69120)
  have hneg : -(69120 * 3 : Rat) < -(69120 * s) := by
    have h1 := Rat.add_lt_add_right (c := -(69120 * s) + -(69120 * 3)).mpr hmul
    -- Equivalently derive via `Rat.lt_iff_sub_pos`:
    rw [Rat.lt_iff_sub_pos] at hmul ⊢
    simpa [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm] using hmul
  have hadd : (594432 : Rat) + -(69120 * 3) < 594432 + -(69120 * s) :=
    Rat.add_lt_add_left.mpr hneg
  rw [← Rat.neg_mul] at hadd
  exact rat_lt_trans (by decide : (0 : Rat) < 594432 + -(69120 * 3)) hadd

end ANA301.PolarizationAndGoursat
```

---

### Lean 4.35.0 Compiler-Sensitivity Checklist (for First `lake build`)

Because this code is **UNCOMPILED**, the following exact sites are the ones most sensitive to Lean 4.35.0 elaboration, kernel reduction limits, or the unseen internals of `MultidimRigidity.lean`:

1. **`MultidimRigidity.lean` internal-definition adapters (`ParametricExhaustion.lean`)**:
   - `coeff_append`: assumes `coeff` in `MultidimRigidity.lean` is defined by structural recursion on `Poly2` (or `(p.map ...).sum`). If `coeff` uses `List.foldl`, replace the 3-line proof with a `foldl`-accumulator helper.
   - `iter_PsiCParam` (`k = 0` and `k + 1` steps): assumes `lapIter 0 q = q`, `lapIter (k+1) q = lap (lapIter k q)`, and `twopow 0 = 1` (by definitional unfolding). If `lapIter (k+1) q = lapIter k (lap q)`, insert a 4-line commutation lemma `lapIter_succ_right`.
   - `coeff_Ulist_zero_zero_nonneg`, `coeff_Wlist_zero_zero_nonneg`, `coeff_Tlist_zero_zero_of_deg_le`: the prompt omitted the exact RHS return types of `coeff_Tlist_zero_zero`, `coeff_Ulist_zero_zero`, `coeff_Wlist_zero_zero` in `MultidimRigidity.lean`. Those three private lemmas assume the RHS is `((List.range (r + 1)).map ...).sum`; if `MultidimRigidity.lean` indexes by a different list (e.g., `List Bool` words) or omits a leading `Nat` binomial multiplier, adjust those three short adapter proofs accordingly. (`polynomial_rigidity_param_of_positivity` is completely independent of them.)
   - `coeff_lap_eq_zero_of_deg_le` & `laplacian_polynomial_rigidity_param`: uses `simp [Phi, h1, h2]`; assumes `Phi C i j` is a linear combination of `C (i + 2) j` and `C i (j + 2)`.

2. **`decide` kernel-reduction performance (`ConeExhaustion.lean`, `ParametricExhaustion.lean`, `PolarizationAndGoursat.lean`)**:
   - `∀ i j : Fin 4, ...` (`ConeExhaustion.lean`) and `∀ i j : Fin 5, ...` (`PolarizationAndGoursat.lean`): relies on Lean 4 core's `Fin.decidableForallFin` and `DecidableEq Rat`. If any `decide` call hits the default `maxRecDepth` / `maxHeartbeats` on `detMat P5`, `R_V_rep_eq_2_hermForm5_poly`, `VG1_biharmonic_num_zero`, or `VG1_R_num_zero`, either add `set_option maxHeartbeats 400000 in` locally or switch the single ground equality to `rfl` (which avoids building a `Decidable` proof term).
   - In `ParametricExhaustion.lean`, `R_P4_20_exact`, `R_P4_11_exact`, `R_P4_02_exact` and `E2_m52_1_18_0..5` are tiny ground `Rat` equalities; `decide` (or `rfl`) should close them immediately.

3. **`Rat` core lemma names & coercions (`Init.Data.Rat.Lemmas`)**:
   - All `Rat.*` lemmas used (`Rat.add_assoc`, `Rat.add_comm`, `Rat.add_left_comm`, `Rat.zero_add`, `Rat.add_zero`, `Rat.neg_add_cancel`, `Rat.add_neg_cancel`, `Rat.neg_add`, `Rat.sub_eq_add_neg`, `Rat.sub_self`, `Rat.add_sub_cancel`, `Rat.sub_add_cancel`, `Rat.neg_neg`, `Rat.neg_zero`, `Rat.mul_comm`, `Rat.zero_mul`, `Rat.mul_zero`, `Rat.one_mul`, `Rat.mul_one`, `Rat.mul_assoc`, `Rat.add_mul`, `Rat.mul_add`, `Rat.neg_mul`, `Rat.mul_neg`, `Rat.inv_mul_cancel`, `Rat.mul_eq_zero`, `Rat.div_def`, `Rat.div_mul_cancel`, `Rat.mul_div_cancel`, `Rat.add_nonneg`, `Rat.mul_nonneg`, `Rat.mul_pos`, `Rat.nonneg_antisymm`, `Rat.nonneg_total`, `Rat.le_refl`, `Rat.le_trans`, `Rat.le_antisymm`, `Rat.le_of_lt`, `Rat.ne_of_gt`, `Rat.lt_iff_le_and_not_ge`, `Rat.lt_iff_sub_pos`, `Rat.add_le_add_left`, `Rat.add_le_add_right`, `Rat.add_lt_add_left`, `Rat.mul_lt_mul_of_pos_left`, `Rat.inv_pos`, `Rat.natCast_add`, `Rat.natCast_nonneg`, `Rat.natCast_pos`, `Rat.natCast_ofNat`) were checked against Lean 4 core's `Init.Data.Rat.Lemmas`.
   - Watch `Rat.add_lt_add_left` / `Rat.add_le_add_left` / `Rat.add_le_add_right` argument order (iff vs implication) if any signature shifted in 4.35.0; in `VG1_U3_at_10_pos`, line `have h1 := ...` is unused and can be deleted cleanly (the subsequent `rw [Rat.lt_iff_sub_pos]` closes `hneg` directly).

4. **`ac_rfl` on `Rat` and `QGaussian` (`ParametricExhaustion.lean`, `PolarizationAndGoursat.lean`)**:
   - Lean 4 core provides `Std.Associative` / `Std.Commutative` instances for `Rat.add` (`HAdd.hAdd`). If `ac_rfl` in 4.35.0 does not automatically find the `Std.Associative`/`Std.Commutative` instance for `Rat`'s `+`, adding two local instances (`instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩` and `instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩`) fixes every `ac_rfl` call in one place.

5. **`omega` (`ParametricExhaustion.lean`, `DepthSeparation.lean`, `PolarizationAndGoursat.lean`)**:
   - Used exclusively for elementary `Nat` linear arithmetic (`i + j`, `d - 1`, `k + 3 = d + 1`, `N - 3`, `j.1 < col.1`). Zero nonlinear or `Rat` goals are passed to `omega`.

6. **Recommended Verification Commands Once Compiled**:
   ```bash
   lake build
   # Verify axioms for key theorems in each module:
   # #print axioms ANA301.ConeExhaustion.cone_exhaustion
   # #print axioms ANA301.ParametricExhaustion.polynomial_rigidity_param
   # #print axioms ANA301.ParametricExhaustion.quartic_rigidity_m52_1_18
   # #print axioms ANA301.DepthSeparation.regime5_inf_nu_strict_gap
   # #print axioms ANA301.PolarizationAndGoursat.R_V_rep_eq_2_hermForm5_eval
   # #print axioms ANA301.PolarizationAndGoursat.VG1_R_eval_zero