/-
  ANA-301 Upgrade Module 2: Parametric Differential Exhaustion & Boundary Witnesses
  Toolchain: leanprover/lean4:v4.35.0 (Lean 4 core ONLY; imports `MultidimRigidity`).
-/

import MultidimRigidity

namespace ANA301.ParametricExhaustion

open ANA301.MultidimObstruction
open ANA301.MultidimRigidity

/-! ### Section 1: Bridge lemmas interfacing with `MultidimRigidity` internals -/

theorem coeff_append (p q : Poly2) (i j : Nat) :
    coeff (p ++ q) i j = coeff p i j + coeff q i j := by
  simp [coeff, List.filter_append, List.map_append, List.sum_append]

theorem Ulist_zero_zero_nonneg (r : Nat) (p : Poly2) :
    (0 : Rat) ≤ coeff (Ulist r p) 0 0 := by
  rw [coeff_Ulist_zero_zero]
  apply sum_nonneg_of_forall
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨w, _, rfl⟩
  exact sq_nonneg_rat _

theorem Wlist_zero_zero_nonneg (r : Nat) (p : Poly2) :
    (0 : Rat) ≤ coeff (Wlist r p) 0 0 := by
  rw [coeff_Wlist_zero_zero]
  apply sum_nonneg_of_forall
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨w, _, rfl⟩
  exact sq_nonneg_rat _

theorem Tlist_zero_zero_eq_zero (r : Nat) (p : Poly2)
    (hLap : ∀ a b : Nat, a + b = r → coeff (lap p) a b = 0) :
    coeff (Tlist r p) 0 0 = 0 := by
  rw [coeff_Tlist_zero_zero]
  apply sum_eq_zero_of_forall
  intro w hw
  have hlen : countT w + countF w = r := by
    rw [countT_add_countF, words_length hw]
  rw [hLap _ _ hlen]
  grind

theorem coeff_lap_eq_zero_of_deg (p : Poly2) (r : Nat)
    (hp : ∀ a b : Nat, a + b = r + 2 → coeff p a b = 0) :
    ∀ i j : Nat, i + j = r → coeff (lap p) i j = 0 := by
  intro i j hij
  rw [coeff_lap_phi]
  have h1 : coeff p (i + 2) j = 0 := hp (i + 2) j (by omega)
  have h2 : coeff p i (j + 2) = 0 := hp i (j + 2) (by omega)
  simp only [Phi, h1, h2]
  grind

/-! ### Section 2: Parametric obstruction & recurrence closed form -/

def RlistParam (a b c : Rat) (p : Poly2) : Poly2 :=
  scale a (Tlist 2 p) ++ scale b (Ulist 3 p) ++ scale c (Wlist 1 p)

def alpha (a b : Rat) (k : Nat) : Rat :=
  a + b * (k : Rat)

def gamma (a b c : Rat) : Nat → Rat
  | 0 => c
  | k + 1 => gamma a b c k + (a + b * (k : Rat)) / 2

def PsiCParam (a b c : Rat) (k : Nat) (p : Poly2) (i j : Nat) : Rat :=
  alpha a b k * coeff (Tlist (k + 2) p) i j
    + b * coeff (Ulist (k + 3) p) i j
    + gamma a b c k * coeff (Wlist (k + 1) p) i j

theorem coeff_RlistParam (a b c : Rat) (p : Poly2) (i j : Nat) :
    coeff (RlistParam a b c p) i j = PsiCParam a b c 0 p i j := by
  simp only [RlistParam, PsiCParam, alpha, gamma]
  rw [coeff_append, coeff_append, coeff_scale, coeff_scale, coeff_scale]
  grind

theorem nat_tri_succ (k : Nat) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ m =>
      have h : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by grind
      rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      simp

theorem gamma_closed_form (a b c : Rat) (k : Nat) :
    gamma a b c k = c + a * (k : Rat) / 2 + b * (((k * (k - 1) / 2 : Nat) : Rat)) / 2 := by
  induction k with
  | zero =>
      simp [gamma]
      grind
  | succ k ih =>
      simp only [gamma, ih]
      have hsub : k + 1 - 1 = k := by omega
      have htri : ((k + 1) * k / 2 : Nat) = k * (k - 1) / 2 + k := nat_tri_succ k
      have hk : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
      have ht : (((k * (k - 1) / 2 + k : Nat)) : Rat) =
          ((k * (k - 1) / 2 : Nat) : Rat) + (k : Rat) := by grind
      rw [hsub, htri, hk, ht]
      grind

theorem Phi_PsiCParam (a b c : Rat) (k : Nat) (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0) (i j : Nat) :
    Phi (PsiCParam a b c k p) i j = 2 * PsiCParam a b c (k + 1) p i j := by
  unfold PsiCParam
  rw [Phi_linear3 (alpha a b k) b (gamma a b c k)
        (coeff (Tlist (k + 2) p)) (coeff (Ulist (k + 3) p)) (coeff (Wlist (k + 1) p)) i j]
  rw [Phi_Tlist (k + 2) p hBih i j]
  rw [Phi_Ulist (k + 3) p i j]
  rw [Phi_Wlist (k + 1) p hBih i j]
  simp only [alpha, gamma]
  have hk : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
  rw [hk]
  grind

theorem iter_PsiCParam (a b c : Rat) (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0) :
    ∀ (k i j : Nat),
      coeff (lapIter k (RlistParam a b c p)) i j = twopow k * PsiCParam a b c k p i j
  | 0, i, j => by
      simp [lapIter, twopow, coeff_RlistParam]
  | k + 1, i, j => by
      simp only [lapIter]
      rw [coeff_lap_phi]
      have hfun : coeff (lapIter k (RlistParam a b c p)) =
          fun i' j' => twopow k * PsiCParam a b c k p i' j' := by
        funext i' j'
        exact iter_PsiCParam a b c p hBih k i' j'
      rw [hfun, Phi_const_mul, Phi_PsiCParam a b c k p hBih i j, twopow_succ]
      grind

theorem PsiCParam_eq_zero (a b c : Rat) (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (RlistParam a b c p) i j = 0)
    (k i j : Nat) :
    PsiCParam a b c k p i j = 0 := by
  have hIter : coeff (lapIter k (RlistParam a b c p)) i j = 0 :=
    lapIter_coeff_zero (RlistParam a b c p) hR k i j
  rw [iter_PsiCParam a b c p hBih k i j] at hIter
  have hne : twopow k ≠ 0 := twopow_ne_zero k
  have hmul : (twopow k)⁻¹ * (twopow k * PsiCParam a b c k p i j) = 0 := by
    rw [hIter, Rat.mul_zero]
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (twopow k) hne, Rat.one_mul] at hmul
  exact hmul

/-! ### Section 3: 2D Fischer constant `kappa2`, effective multiplier `E2`, and rigidity theorems -/

def kappa2 (M : Nat) : Rat :=
  ((M + 1 : Nat) : Rat) * ((M + 2 : Nat) : Rat) / (4 * (M : Rat) + 4)

def E2 (a b c : Rat) (k : Nat) : Rat :=
  b * kappa2 (k + 1) + gamma a b c k

private theorem rat_eq_zero_of_pos_mul_add_nonneg {b u g w : Rat}
    (hb : (0 : Rat) < b) (hu : (0 : Rat) ≤ u) (hg : (0 : Rat) ≤ g) (hw : (0 : Rat) ≤ w)
    (heq : b * u + g * w = 0) : u = 0 := by
  have hgw : (0 : Rat) ≤ g * w := Rat.mul_nonneg hg hw
  have hbu : b * u ≤ 0 := by grind
  have hbu_nn : (0 : Rat) ≤ b * u := Rat.mul_nonneg (by grind) hu
  have hbu_eq : b * u = 0 := Rat.le_antisymm hbu hbu_nn
  have hb_ne : b ≠ 0 := by intro h; subst h; exact absurd hb (by decide)
  have h1 : b⁻¹ * (b * u) = 0 := by rw [hbu_eq, Rat.mul_zero]
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel b hb_ne, Rat.one_mul] at h1
  exact h1

theorem laplacian_polynomial_rigidity_param (a b c : Rat) (p : Poly2)
    (hb : (0 : Rat) < b)
    (hGamma : ∀ k : Nat, (0 : Rat) ≤ gamma a b c k)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (RlistParam a b c p) i j = 0) :
    ∀ (M : Nat),
      (∀ i j : Nat, M < i + j → coeff (lap p) i j = 0) →
      ∀ i j : Nat, 3 ≤ i + j → coeff p i j = 0 := by
  intro M
  induction M with
  | zero =>
      intro hQ0 i j hij
      let k := i + j - 3
      have hk3 : k + 3 = i + j := by omega
      have hT : coeff (Tlist (k + 2) p) 0 0 = 0 :=
        Tlist_zero_zero_eq_zero (k + 2) p (fun u v huv => hQ0 u v (by omega))
      have hPsi := PsiCParam_eq_zero a b c p hBih hR k 0 0
      unfold PsiCParam at hPsi
      rw [hT, Rat.mul_zero, Rat.zero_add] at hPsi
      have hU0 : coeff (Ulist (k + 3) p) 0 0 = 0 :=
        rat_eq_zero_of_pos_mul_add_nonneg hb
          (Ulist_zero_zero_nonneg (k + 3) p) (hGamma k)
          (Wlist_zero_zero_nonneg (k + 1) p) hPsi
      rw [hk3] at hU0
      exact coeff_eq_zero_of_Ulist_zero p i j hU0
  | succ M ih =>
      intro hQM1
      have hHighP : ∀ u v : Nat, M + 3 ≤ u + v → coeff p u v = 0 := by
        intro u v huv
        let k := u + v - 3
        have hk3 : k + 3 = u + v := by omega
        have hT : coeff (Tlist (k + 2) p) 0 0 = 0 :=
          Tlist_zero_zero_eq_zero (k + 2) p (fun x' y' hxy => hQM1 x' y' (by omega))
        have hPsi := PsiCParam_eq_zero a b c p hBih hR k 0 0
        unfold PsiCParam at hPsi
        rw [hT, Rat.mul_zero, Rat.zero_add] at hPsi
        have hU0 : coeff (Ulist (k + 3) p) 0 0 = 0 :=
          rat_eq_zero_of_pos_mul_add_nonneg hb
            (Ulist_zero_zero_nonneg (k + 3) p) (hGamma k)
            (Wlist_zero_zero_nonneg (k + 1) p) hPsi
        rw [hk3] at hU0
        exact coeff_eq_zero_of_Ulist_zero p u v hU0
      have hQM : ∀ i j : Nat, M < i + j → coeff (lap p) i j = 0 := by
        intro i j hij
        exact coeff_lap_eq_zero_of_deg p (i + j)
          (fun u v huv => hHighP u v (by omega)) i j rfl
      exact ih hQM

theorem polynomial_rigidity_param (a b c : Rat) (p : Poly2) (N : Nat)
    (hb : (0 : Rat) < b)
    (hGamma : ∀ k : Nat, (0 : Rat) ≤ gamma a b c k)
    (hDeg : ∀ i j : Nat, N < i + j → coeff p i j = 0)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (RlistParam a b c p) i j = 0) :
    ∀ i j : Nat, 3 ≤ i + j → coeff p i j = 0 := by
  have hQdeg : ∀ i j : Nat, N < i + j → coeff (lap p) i j = 0 := by
    intro i j hij
    exact coeff_lap_eq_zero_of_deg p (i + j)
      (fun u v huv => hDeg u v (by omega)) i j rfl
  exact laplacian_polynomial_rigidity_param a b c p hb hGamma hBih hR N hQdeg

theorem gamma_24_6_17_ge_17 : ∀ k : Nat, (17 : Rat) ≤ gamma 24 6 17 k
  | 0 => by decide +kernel
  | k + 1 => by
      simp only [gamma]
      have ih := gamma_24_6_17_ge_17 k
      have hk_nn : (0 : Rat) ≤ (k : Rat) := by
        induction k with
        | zero => decide +kernel
        | succ m ihm =>
            have e : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
            rw [e]; grind
      grind

theorem laplacian_polynomial_rigidity_24_6_17 (p : Poly2) (M : Nat)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (RlistParam 24 6 17 p) i j = 0)
    (hQ : ∀ i j : Nat, M < i + j → coeff (lap p) i j = 0) :
    ∀ i j : Nat, 3 ≤ i + j → coeff p i j = 0 :=
  laplacian_polynomial_rigidity_param 24 6 17 p (by decide +kernel)
    (fun k => Rat.le_trans (by decide +kernel : (0 : Rat) ≤ 17) (gamma_24_6_17_ge_17 k))
    hBih hR M hQ

/-! ### Section 4: Exact `E2` evaluations and boundary counterexamples -/

theorem E2_neg5half_values :
    E2 (-5/2) 1 (1/8) 0 = 7/8 ∧
    E2 (-5/2) 1 (1/8) 1 = -1/8 ∧
    E2 (-5/2) 1 (1/8) 2 = -5/8 ∧
    E2 (-5/2) 1 (1/8) 3 = -5/8 ∧
    E2 (-5/2) 1 (1/8) 4 = -1/8 ∧
    E2 (-5/2) 1 (1/8) 5 = 7/8 := by
  decide +kernel

def monoBounded (B : Nat) (q : Poly2) : Bool :=
  q.all (fun m => decide (m.1 ≤ B ∧ m.2.1 ≤ B))

theorem coeff_eq_zero_outside_bound (B : Nat) (q : Poly2) (i j : Nat)
    (hb : monoBounded B q = true) (hout : B < i ∨ B < j) :
    coeff q i j = 0 := by
  induction q with
  | nil => simp [coeff]
  | cons m rest ih =>
      simp only [monoBounded, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
      have hne : ¬ (m.1 = i ∧ m.2.1 = j) := by omega
      have hrest : coeff rest i j = 0 := ih hb.2
      rw [coeff_cons, if_neg hne, hrest]
      grind

theorem coeff_forall_zero_of_bounded (B : Nat) (q : Poly2)
    (hb : monoBounded B q = true)
    (hfin : ∀ i : Fin (B + 1), ∀ j : Fin (B + 1), coeff q i.val j.val = 0) :
    ∀ i j : Nat, coeff q i j = 0 := by
  intro i j
  by_cases hi : i ≤ B
  · by_cases hj : j ≤ B
    · exact hfin ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩
    · exact coeff_eq_zero_outside_bound B q i j hb (Or.inr (by omega))
  · exact coeff_eq_zero_outside_bound B q i j hb (Or.inl (by omega))

def V_harm3 : Poly2 := [(3, 0, 1), (1, 2, -3)]

theorem V_harm3_biharmonic : ∀ i j, coeff (lap (lap V_harm3)) i j = 0 :=
  coeff_forall_zero_of_bounded 6 (lap (lap V_harm3)) (by decide +kernel) (by decide +kernel)

theorem V_harm3_T2_zero : ∀ i j, coeff (Tlist 2 V_harm3) i j = 0 :=
  coeff_forall_zero_of_bounded 6 (Tlist 2 V_harm3) (by decide +kernel) (by decide +kernel)

theorem V_harm3_W1_zero : ∀ i j, coeff (Wlist 1 V_harm3) i j = 0 :=
  coeff_forall_zero_of_bounded 6 (Wlist 1 V_harm3) (by decide +kernel) (by decide +kernel)

theorem V_harm3_counterexample (a c : Rat) :
    (∀ i j, coeff (lap (lap V_harm3)) i j = 0) ∧
    (∀ i j, coeff (RlistParam a 0 c V_harm3) i j = 0) ∧
    coeff V_harm3 3 0 ≠ 0 := by
  refine ⟨V_harm3_biharmonic, ?_, by decide +kernel⟩
  intro i j
  rw [coeff_RlistParam]
  simp only [PsiCParam, alpha, gamma, V_harm3_T2_zero i j, V_harm3_W1_zero i j]
  grind

def V_cub : Poly2 := [(3, 0, 1), (1, 2, 1)]

theorem V_cub_biharmonic : ∀ i j, coeff (lap (lap V_cub)) i j = 0 :=
  coeff_forall_zero_of_bounded 6 (lap (lap V_cub)) (by decide +kernel) (by decide +kernel)

theorem V_cub_T2_zero : ∀ i j, coeff (Tlist 2 V_cub) i j = 0 :=
  coeff_forall_zero_of_bounded 6 (Tlist 2 V_cub) (by decide +kernel) (by decide +kernel)

theorem V_cub_UW_cancel :
    ∀ i j, coeff (Ulist 3 V_cub ++ scale (-3/4) (Wlist 1 V_cub)) i j = 0 :=
  coeff_forall_zero_of_bounded 6 (Ulist 3 V_cub ++ scale (-3/4) (Wlist 1 V_cub))
    (by decide +kernel) (by decide +kernel)

theorem V_cub_counterexample (a : Rat) :
    (∀ i j, coeff (lap (lap V_cub)) i j = 0) ∧
    (∀ i j, coeff (RlistParam a 1 (-3/4) V_cub) i j = 0) ∧
    coeff V_cub 3 0 ≠ 0 := by
  refine ⟨V_cub_biharmonic, ?_, by decide +kernel⟩
  intro i j
  have hUW := V_cub_UW_cancel i j
  rw [coeff_append, coeff_scale] at hUW
  rw [coeff_RlistParam]
  simp only [PsiCParam, alpha, gamma, V_cub_T2_zero i j]
  grind

def V_q1 : Poly2 := [(4, 0, 1), (0, 4, -1)]

theorem V_q1_counterexample :
    (∀ i j, coeff (lap (lap V_q1)) i j = 0) ∧
    (∀ i j, coeff (RlistParam (-2) 1 0 V_q1) i j = 0) ∧
    coeff V_q1 4 0 ≠ 0 := by
  refine ⟨coeff_forall_zero_of_bounded 8 (lap (lap V_q1)) (by decide +kernel) (by decide +kernel),
          coeff_forall_zero_of_bounded 8 (RlistParam (-2) 1 0 V_q1) (by decide +kernel) (by decide +kernel),
          by decide +kernel⟩

def V_q2 : Poly2 := [(4, 0, 5/4), (2, 2, -3/2), (0, 4, -3/4)]

theorem V_q2_counterexample :
    (∀ i j, coeff (lap (lap V_q2)) i j = 0) ∧
    (∀ i j, coeff (RlistParam (-2) 1 (-1/4) V_q2) i j = 0) ∧
    coeff V_q2 4 0 ≠ 0 := by
  refine ⟨coeff_forall_zero_of_bounded 8 (lap (lap V_q2)) (by decide +kernel) (by decide +kernel),
          coeff_forall_zero_of_bounded 8 (RlistParam (-2) 1 (-1/4) V_q2) (by decide +kernel) (by decide +kernel),
          by decide +kernel⟩

/-! #### Section 5: Exhaustion-failure vs quartic-rigidity separation at `(-5/2, 1, 1/8)` -/

theorem neg5half_exhaustion_fails_on_V_q1 :
    (∀ i j, coeff (RlistParam (-5/2) 1 (1/8) V_q1) i j =
            coeff [(2, 0, -72), (0, 2, -72)] i j) ∧
    coeff (lap (RlistParam (-5/2) 1 (1/8) V_q1)) 0 0 / 2 = -144 ∧
    coeff (lap (RlistParam (-5/2) 1 (1/8) V_q1)) 0 0 / 2 < 0 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  have hdiff : ∀ i j,
      coeff (RlistParam (-5/2) 1 (1/8) V_q1 ++ [(2, 0, 72), (0, 2, 72)]) i j = 0 :=
    coeff_forall_zero_of_bounded 8
      (RlistParam (-5/2) 1 (1/8) V_q1 ++ [(2, 0, 72), (0, 2, 72)]) (by decide +kernel) (by decide +kernel)
  intro i j
  have h := hdiff i j
  rw [coeff_append] at h
  have hneg : coeff [(2, 0, 72), (0, 2, 72)] i j = -coeff [(2, 0, -72), (0, 2, -72)] i j := by
    by_cases hi : i ≤ 2
    · by_cases hj : j ≤ 2
      · have hfin : ∀ u : Fin 3, ∀ v : Fin 3,
            coeff [(2, 0, 72), (0, 2, 72)] u.val v.val =
            -coeff [(2, 0, -72), (0, 2, -72)] u.val v.val := by decide +kernel
        exact hfin ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩
      · rw [coeff_eq_zero_outside_bound 2 [(2, 0, 72), (0, 2, 72)] i j (by decide +kernel) (Or.inr (by omega)),
            coeff_eq_zero_outside_bound 2 [(2, 0, -72), (0, 2, -72)] i j (by decide +kernel) (Or.inr (by omega))]
        rfl
    · rw [coeff_eq_zero_outside_bound 2 [(2, 0, 72), (0, 2, 72)] i j (by decide +kernel) (Or.inl (by omega)),
          coeff_eq_zero_outside_bound 2 [(2, 0, -72), (0, 2, -72)] i j (by decide +kernel) (Or.inl (by omega))]
      rfl
  grind

private theorem rat_sq_add_sq_eq_zero {u v : Rat} (h : u * u + v * v = 0) : u = 0 ∧ v = 0 := by
  have hu : (0 : Rat) ≤ u * u := sq_nonneg_rat u
  have hv : (0 : Rat) ≤ v * v := sq_nonneg_rat v
  have hu0 : u * u = 0 := Rat.le_antisymm (by grind) hu
  have hv0 : v * v = 0 := Rat.le_antisymm (by grind) hv
  have h1 : u = 0 := by
    by_cases hc : u = 0
    · exact hc
    · have hinv : u⁻¹ * (u * u) = 0 := by rw [hu0, Rat.mul_zero]
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel u hc, Rat.one_mul] at hinv
      exact hinv
  have h2 : v = 0 := by
    by_cases hc : v = 0
    · exact hc
    · have hinv : v⁻¹ * (v * v) = 0 := by rw [hv0, Rat.mul_zero]
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel v hc, Rat.one_mul] at hinv
      exact hinv
  exact ⟨h1, h2⟩

def quarticR_x2 (ar ai br bi : Rat) : Rat :=
  -72 * (ar * ar + ai * ai) + 2304 * (br * br + bi * bi) - 288 * (ar * br + ai * bi)

def quarticR_y2 (ar ai br bi : Rat) : Rat :=
  -72 * (ar * ar + ai * ai) + 2304 * (br * br + bi * bi) + 288 * (ar * br + ai * bi)

def quarticR_xy (ar ai br bi : Rat) : Rat :=
  576 * (ar * bi - ai * br)

theorem quartic_rigidity_at_neg5half (ar ai br bi : Rat)
    (hx2 : quarticR_x2 ar ai br bi = 0)
    (hy2 : quarticR_y2 ar ai br bi = 0)
    (hxy : quarticR_xy ar ai br bi = 0) :
    ar = 0 ∧ ai = 0 ∧ br = 0 ∧ bi = 0 := by
  unfold quarticR_x2 at hx2
  unfold quarticR_y2 at hy2
  unfold quarticR_xy at hxy
  have hRad : ar * ar + ai * ai = 32 * (br * br + bi * bi) := by grind
  have hDot : ar * br + ai * bi = 0 := by grind
  have hCross : ar * bi - ai * br = 0 := by grind
  have hBrahma :
      (ar * ar + ai * ai) * (br * br + bi * bi) =
      (ar * br + ai * bi) * (ar * br + ai * bi) + (ar * bi - ai * br) * (ar * bi - ai * br) := by
    grind
  rw [hRad, hDot, hCross] at hBrahma
  have hBsq : (br * br + bi * bi) * (br * br + bi * bi) = 0 := by grind
  have hB0 : br * br + bi * bi = 0 := (rat_sq_add_sq_eq_zero (by grind : (br * br + bi * bi) * (br * br + bi * bi) + 0 * 0 = 0)).1
  have ⟨hbr, hbi⟩ := rat_sq_add_sq_eq_zero hB0
  have hA0 : ar * ar + ai * ai = 0 := by rw [hRad, hB0]; decide +kernel
  have ⟨har, hai⟩ := rat_sq_add_sq_eq_zero hA0
  exact ⟨har, hai, hbr, hbi⟩

end ANA301.ParametricExhaustion
