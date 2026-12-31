import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Simplex

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ta
open FiniteLengthSystem PP ValLat

theorem rel_inf {L J : Type} [RkLat L] (a : L) (s : Finset J) (f : J → L) : rel a (s.inf f) ≤ ∑ j ∈ s, rel a (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rel_of_le]
  | insert j s h ih =>
    rw [Finset.inf_insert, Finset.sum_insert h]
    linarith [rel_inf_right_le a (f j) (s.inf f)]

theorem cut {Z K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (hM : M.mass = 1) {m : ℕ} (Γ : M.Sub (Fin m)) (Bad S : Finset Z)
    (t : Z → Matrix Unit (Fin m) K) (z : Z → M.Sub Unit) {δ : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ s ∉ Bad, rel (Γ.map (t s) : M.Sub Unit) (z s) ≤ δ) :
    ∃ Γ' : M.Sub (Fin m), lg Γ - Bad.card - S.card * δ ≤ lg Γ' ∧ ∀ s ∈ S, Γ' ≤ (z s).comap (t s) := by
  classical
  refine ⟨Γ ⊓ S.inf fun s => (z s).comap (t s), ?_, fun s hs => inf_le_right.trans (Finset.inf_le hs)⟩
  have a := rel_inf Γ S fun s => (z s).comap (t s)
  have b : ∑ s ∈ S, rel Γ ((z s).comap (t s)) ≤ ∑ s ∈ S, ((if s ∈ Bad then 1 else 0) + δ) := Finset.sum_le_sum fun s _ => by
    rw [rel, val_eq_length, val_eq_length, length_inf_comap, sub_sub_cancel]
    split_ifs with k
    · have := RkLat.val_le_mass (Γ.map (t s) : M.Sub Unit)
      rw [mass_eq, hM] at this
      rw [rel]
      linarith [RkLat.val_nonneg (L := M.Sub Unit) (Γ.map (t s) ⊓ z s)]
    · simpa using h s k
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul] at b
  have c : ((S.filter (· ∈ Bad)).card : ℝ) ≤ Bad.card := by
    exact_mod_cast Finset.card_le_card fun s hs => (Finset.mem_filter.1 hs).2
  rw [rel, val_eq_length, val_eq_length] at a
  linarith

theorem numbers {N X Y p δ θ Q c b g : ℝ} (N0 : 0 ≤ N) (p0 : 0 ≤ p) (p1 : p ≤ 1) (δ0 : 0 ≤ δ) (θ0 : 0 ≤ θ) (g0 : 0 ≤ g)
    (h : N ≤ (1 + θ) * X) (XY : X ≤ Y) (Y0 : 0 ≤ Y) (YQ : Y ≤ Q * N) (c0 : 0 ≤ c) (cb : c ≤ b) :
    2 * (N * (p + δ)) - 2 * (X * (p - δ) - 2 * (c * (Y * (δ + g * δ)))) ≤
      (2 * θ + δ * (2 + 2 * Q + 4 * b * Q * (g + 1))) * N := by
  have a : N - X ≤ θ * N := by
    rcases le_total X N with l | l
    · nlinarith
    · nlinarith [mul_nonneg θ0 N0]
  have a' : (N - X) * p ≤ θ * N := (mul_le_mul_of_nonneg_right a p0).trans (mul_le_of_le_one_right (by positivity) p1)
  have b' := mul_le_mul_of_nonneg_right (XY.trans YQ) δ0
  have c' := mul_le_mul_of_nonneg_right (mul_le_mul cb YQ Y0 (c0.trans cb)) (show 0 ≤ δ + g * δ by positivity)
  linarith
end Ta

open Ta FiniteLengthSystem PP ValLat in
theorem gridStatement_holds (hN : MonomialMatrixLimitStatement) (_hT : MonomialMatrixTauStatement) (h : CurveProperty) : GridCoordinateInvariance := by
  intro b η hη
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 + b * (1 / ((k : ℝ) + 1))) ^ (b + 1) ≤ 1 + η / 4 := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b : ℝ)).const_add 1).pow (b + 1)
    exact (this.eventually_le_const (by simpa using hη)).exists
  obtain ⟨q, hq⟩ : ∃ q, q = k + (b + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = (k + 1) ^ b * b.factorial := ⟨_, rfl⟩
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, δ * (2 + 2 * (Q : ℝ) + 4 * b * Q * (q + 5 + 1)) = η / 2 :=
    ⟨η / 2 / (2 + 2 * (Q : ℝ) + 4 * b * Q * (q + 5 + 1)), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨ε₁, e₁, h₁⟩ := abs_length_step_sub_le_of_nearUniform hN δ0
  obtain ⟨ε₂, e₂, p₂, h₂⟩ := h δ δ0
  obtain ⟨ε, e0, l₁, l₂, l₃⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ 2 * ε ≤ ε₂ ∧ 2 * ε ≤ 1 :=
    ⟨min ε₁ (min ε₂ 1 / 2), by positivity, min_le_left _ _,
      by linarith [min_le_right ε₁ (min ε₂ 1 / 2), min_le_left ε₂ 1],
      by linarith [min_le_right ε₁ (min ε₂ 1 / 2), min_le_right ε₂ 1]⟩
  obtain ⟨p₀, hp⟩ := eventually_atTop.1 (h₁.and ((eventually_ge_atTop p₂).and
    (((tendsto_rpow_atTop e0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (q * (q + 1)))))
  refine ⟨ε, e0, p₀, fun V _ _ P _ W Ω _ w ν E₀ E T a V₁ c hb hP hw hT TP nu nu₂ c0 c1 => ?_⟩
  obtain ⟨h₁, hp₂, hε⟩ := hp _ hP
  obtain ⟨p, p0, p1, h₁⟩ := h₁ a
  haveI : Fact P.1.Prime := ⟨P.2⟩
  let ι : ZMod P.1 →+* Kbar P := ZMod.castHom dvd_rfl _
  have hι : ∀ s : ZMod P.1, (s.val : Kbar P) = ι s := fun s => by simp [ι]
  let z : (V → ZMod P.1) → W.M.Sub Unit := fun x => (W.F (ν.par (Setoid.ker (E₀ + ∑ v, x v • E v)))).step a
  have near : ∀ x, |lg (z x) - p| ≤ δ := fun x =>
    h₁ _ W Ω w ν _ ((Nat.le_self_pow two_ne_zero _).trans hw) ((nu x).trans l₁)
  have q0 : 0 < q := by omega
  obtain ⟨m, m₁, m₂⟩ : ∃ m, m * q ≤ T ∧ T < q * (m + 1) := ⟨T / q, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ q0⟩
  have P1 : (1 : ℝ) ≤ P.1 := by exact_mod_cast P.2.one_lt.le
  have m₃ : (P.1 : ℝ) ^ (1 - ε₂) ≤ m ∧ q ≤ m := by
    have a1 : 1 ≤ (P.1 : ℝ) ^ (1 - 2 * ε) := Real.one_le_rpow P1 (by linarith)
    have a2 : (P.1 : ℝ) ^ (1 - ε₂) ≤ (P.1 : ℝ) ^ (1 - 2 * ε) := Real.rpow_le_rpow_of_exponent_le P1 (by linarith)
    rw [show 1 - ε = 1 - 2 * ε + ε by ring, Real.rpow_add (by linarith)] at hT
    generalize (P.1 : ℝ) ^ (1 - 2 * ε) = A at *
    have q1 : (1 : ℝ) ≤ q := by exact_mod_cast q0
    have a3 : (T : ℝ) < q * (m + 1) := by exact_mod_cast m₂
    have a4 : (q : ℝ) * (A * (q + 1)) < q * (m + 1) := by
      have := mul_le_mul_of_nonneg_left (show (q : ℝ) * (q + 1) ≤ (P.1 : ℝ) ^ ε from hε) (zero_le_one.trans a1)
      linarith
    have a5 := lt_of_mul_lt_mul_left a4 (by linarith)
    exact ⟨by nlinarith, by
      have : (q : ℝ) ≤ m := by nlinarith
      exact_mod_cast this⟩
  have m₄ : T < m * (q + 1) := by nlinarith [m₃.2]
  have m₅ : m ≤ T + 1 := by nlinarith
  have H : Hyp ι z m (T + 1) p δ ((q + 5) * δ) := by
    refine ⟨m₅, fun i j l l' e => ?_, near, fun v x S hS => ?_, by positivity⟩
    · have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    have up : ∀ s, E₀ + ∑ v', Function.update x v s v' • E v' = E₀ + ∑ v', Function.update x v 0 v' • E v' + s • E v := fun s => by
      rw [add_assoc, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        Function.update_self, Function.update_self, _root_.zero_smul, zero_add, add_comm (s • E v)]
      congr 2
      exact Finset.sum_congr rfl fun v' k => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase k), Function.update_of_ne (Finset.ne_of_mem_erase k)]
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have n0 := mul_le_mul_of_nonneg_left (abs_le.1 (near (Function.update x v 0))).1 m0
    have mq : 0 ≤ m * δ ∧ 0 ≤ q * (m * δ) := ⟨by positivity, by positivity⟩
    rcases nu₂ v with e | e
    · refine ⟨(z (Function.update x v 0)).pow _, by rw [length_pow₃, card_fin]; linarith [mq.1, mq.2], fun s _ => ?_⟩
      have : z (Function.update x v s) = z (Function.update x v 0) := by
        simp only [z]
        rw [up s, e, _root_.smul_zero, add_zero]
      rw [this]
      exact Sub.map_le_iff.1 ((Sub.map_pow_le _ _).trans (Sub.pow_unit _).le)
    · obtain ⟨Γ, Bad, g₁, g₂, g₃⟩ := h₂ P W Ω w ν _ _ m a hp₂ hw ((e (Function.update x v 0)).trans (by linarith)) m₃.1
      simp only [← up, hι] at g₂ g₃
      obtain ⟨Γ', k₁, k₂⟩ := cut W.mass Γ Bad S _ (fun s => z (Function.update x v s)) δ0.le g₃
      refine ⟨Γ', le_trans ?_ k₁, k₂⟩
      have g₂ : m * (lg (z (Function.update x v 0)) - δ) ≤ lg Γ := g₂ 0
      have : (S.card : ℝ) ≤ m + m * (q + 1) := by exact_mod_cast hS.trans (by omega)
      linarith [mul_le_mul_of_nonneg_right this δ0.le]
  have main := simplex (k := k) H c0 c1 (le_trans (Nat.mul_le_mul_left _ (by omega)) m₁)
  have eJ : ∀ x : Mon V T → V → ZMod P.1, (Matrix.of fun s (e : Mon V T) => ι (∏ v, x s v ^ e.1 v)) =
      evM T fun s v => ((x s v).val : Kbar P) := fun x => by
    ext s e
    rw [evM, Finsupp.prod_fintype _ _ (by simp)]
    simp only [hι, Matrix.of_apply, map_prod, map_pow]
  rw [gridCondition_range, gridCondition_range, eJ, eJ] at main
  refine main.trans ?_
  have cv : (card (Mon V T) : ℝ) ≤ (1 + η / 4) * (card (Mon V k) * m ^ card V) := by
    have a1 : (card (Mon V T) : ℝ) ≤ card (Mon V q) * m ^ card V := by exact_mod_cast card_cover (q0.trans_le m₃.2) m₄
    have a2 := (card_grow (k := k) hb (b + 1)).trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
    rw [← hq] at a2
    rw [← mul_assoc]
    exact a1.trans (mul_le_mul_of_nonneg_right a2 (by positivity))
  have YQ : card (Mon V k) * (T + 1) ^ card V ≤ Q * card (Mon V T) := by
    rw [hQ, mul_assoc]
    exact Nat.mul_le_mul (card_le.1.trans (Nat.pow_le_pow_right k.succ_pos hb))
      (card_le.2.trans (Nat.mul_le_mul_right _ (Nat.factorial_le hb)))
  have := numbers (g := q + 5) (Q := Q) (c := card V) (b := b) (Y := card (Mon V k) * (T + 1 : ℕ) ^ card V)
    (Nat.cast_nonneg _) p0 p1 δ0.le (by positivity) (by positivity) cv
    (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m₅ _)) (by positivity) (by exact_mod_cast YQ)
    (Nat.cast_nonneg _) (by exact_mod_cast hb)
  rw [hδ] at this
  linarith

end HeightLimitLattices
