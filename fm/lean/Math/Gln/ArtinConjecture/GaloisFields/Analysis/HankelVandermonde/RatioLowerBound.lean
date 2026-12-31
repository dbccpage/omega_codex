import Gln.ArtinConjecture.GaloisFields.Analysis.HankelVandermonde.HankelRecurrences
set_option autoImplicit false
open Polynomial Matrix Filter Topology
open ArtinGalois.HankelTransformContinuation (pmul hankelDet SubExp)
noncomputable section
namespace ArtinGaloisProofs.HadamardHankelDeterminants

theorem sub_const (c : ℂ) : SubExp fun _ => c := fun ε hε =>
  ⟨‖c‖, fun j => le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))⟩

theorem sub_shift {F : ℕ → ℂ} (h : SubExp F) (t : ℕ) : SubExp fun j => F (j + t) := fun ε hε => by
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨K * Real.exp (ε * t), fun j => (hK (j + t)).trans (le_of_eq ?_)⟩
  rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf

theorem sub_add {f g : ℕ → ℂ} (hf : SubExp f) (hg : SubExp g) : SubExp fun j => f j + g j := fun ε hε => by
  obtain ⟨K, hK⟩ := hf ε hε
  obtain ⟨L, hL⟩ := hg ε hε
  refine ⟨K + L, fun j => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (hK j) (hL j)

theorem sub_mul {f g : ℕ → ℂ} (hf : SubExp f) (hg : SubExp g) : SubExp fun j => f j * g j := fun ε hε => by
  obtain ⟨K, hK⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨L, hL⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨K * L, fun j => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (hK j) (hL j) (norm_nonneg _) ((norm_nonneg _).trans (hK j))).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

theorem sub_prod {ι : Type} (s : Finset ι) (f : ι → ℕ → ℂ) (h : ∀ a ∈ s, SubExp (f a)) :
    SubExp fun j => ∏ a ∈ s, f a j := by
  induction s using Finset.cons_induction with
  | empty => simpa using sub_const 1
  | cons a s ha ih =>
    simp only [Finset.prod_cons]
    exact sub_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sub_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℂ) (h : ∀ a ∈ s, SubExp (f a)) :
    SubExp fun j => ∑ a ∈ s, f a j := by
  induction s using Finset.cons_induction with
  | empty => simpa using sub_const 0
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact sub_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sub_det {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℂ) (h : ∀ a b, SubExp fun j => M j a b) :
    SubExp fun j => (M j).det := by
  simp only [det_apply']
  exact sub_sum _ _ fun σ _ => sub_mul (sub_const _) (sub_prod _ _ fun a _ => h _ _)

theorem sub_hankelDet {F : ℕ → ℂ} (h : SubExp F) (n t : ℕ) : SubExp fun j => hankelDet n F (j + t) :=
  sub_det (fun j => mat n F (j + t)) fun a b => by
    simpa [mat, add_assoc] using sub_shift h (t + (a + b))

theorem sub_adj {F : ℕ → ℂ} (h : SubExp F) (n t : ℕ) (k l : Fin n) :
    SubExp fun j => adjugate (mat n F (j + t)) k l := by
  simp only [adjugate_apply]
  refine sub_det _ fun a b => ?_
  by_cases e : a = l
  · subst e; simpa using sub_const _
  · simpa [updateRow_ne e, mat, add_assoc] using sub_shift h (t + (a + b))

theorem bound_all {f : ℕ → ℂ} {c K : ℝ} (J : ℕ) (h : ∀ i, J ≤ i → ‖f i‖ ≤ K * Real.exp (-c * i)) :
    ∃ K', ∀ i : ℕ, ‖f i‖ ≤ K' * Real.exp (-c * i) := by
  refine ⟨|K| + ∑ i ∈ Finset.range J, ‖f i‖ * Real.exp (c * i), fun i => ?_⟩
  have hs : 0 ≤ ∑ i ∈ Finset.range J, ‖f i‖ * Real.exp (c * i) := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hi : J ≤ i
  · exact (h i hi).trans (mul_le_mul_of_nonneg_right ((le_abs_self K).trans (le_add_of_nonneg_right hs)) (Real.exp_pos _).le)
  · have := Finset.single_le_sum (s := Finset.range J) (f := fun i : ℕ => ‖f i‖ * Real.exp (c * i))
      (fun _ _ => by positivity) (Finset.mem_range.2 (not_le.1 hi))
    calc ‖f i‖ = ‖f i‖ * Real.exp (c * i) * Real.exp (-c * i) := by
          rw [mul_assoc, ← Real.exp_add, show c * i + -c * i = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (this.trans (le_add_of_nonneg_left (abs_nonneg K))) (Real.exp_pos _).le

theorem ratio {a : ℕ → ℝ} {γ K : ℝ} (hγ : 0 < γ) (ha : ∀ i, 0 ≤ a i)
    (hu : ¬ ∃ C, ∀ i : ℕ, a i * Real.exp (γ / 5 * i) ≤ C)
    (hs : ∀ i : ℕ, a (i + 1) ^ 2 - K * Real.exp (-(9 / 10) * γ * i) ≤ a i * a (i + 2)) :
    ∃ J : ℕ, ∀ i : ℕ, J ≤ i → Real.exp (-γ * i / 4) ≤ a i := by
  set rs := Real.exp (-γ / 4) with hrs
  set q := Real.exp (-(2 / 5) * γ) with hq
  set E := |K| * Real.exp (γ / 2) with hE
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set r : ℕ → ℝ := fun i => rs + E * q ^ i / (1 - q) with hr
  have rge : ∀ i, rs ≤ r i := fun i =>
    le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.2 hq1.le))
  have hlim : Tendsto r atTop (𝓝 rs) := by
    simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul E).div_const (1 - q)).const_add rs)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_le_nhds
    (show rs < Real.exp (-γ / 5) from Real.exp_lt_exp.2 (by linarith))))
  set b : ℕ → ℝ := fun i => a i * Real.exp (γ / 5 * i) with hb
  push Not at hu
  set M := 1 + ∑ i ∈ Finset.range (N + 1), b i with hM
  have b0 : ∀ i, 0 ≤ b i := fun i => mul_nonneg (ha i) (Real.exp_pos _).le
  have small : ∀ i ≤ N, b i ≤ M := fun i hi => (Finset.single_le_sum (fun k _ => b0 k)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left zero_le_one)
  have M1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => b0 k)
  have ex : ∃ j, M < b j := hu M
  obtain ⟨i₀, hi₀⟩ : ∃ i, Nat.find ex = i + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
    have := Nat.find_spec ex; rw [e] at this; exact this.not_ge (small 0 N.zero_le)
  have hb1 : M < b (i₀ + 1) := hi₀ ▸ Nat.find_spec ex
  have hb0 : b i₀ ≤ M := not_lt.1 (Nat.find_min ex (by omega))
  have hNi : N ≤ i₀ := not_lt.1 fun hlt => hb1.not_ge (small _ hlt)
  have key : ∀ i, i₀ ≤ i → r i * a i ≤ a (i + 1) ∧ Real.exp (-γ * (i + 1 : ℕ) / 4) ≤ a (i + 1) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      have p : (0 : ℝ) < Real.exp (γ / 5 * (i₀ + 1 : ℕ)) := Real.exp_pos _
      constructor
      · refine (mul_le_mul_of_nonneg_right (hN i₀ hNi) (ha _)).trans (le_of_mul_le_mul_right ?_ p)
        have : Real.exp (-γ / 5) * a i₀ * Real.exp (γ / 5 * (i₀ + 1 : ℕ)) = b i₀ := by
          rw [hb, mul_right_comm, ← Real.exp_add]; push_cast; ring_nf
        rw [this]; exact hb0.trans hb1.le
      · refine le_of_mul_le_mul_right ?_ p
        refine le_trans ?_ (M1.trans hb1.le)
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.2 (by push_cast; nlinarith)
    | succ i hi ih =>
      obtain ⟨h1, h2⟩ := ih
      set η := E * q ^ i with hη
      have hr1 : r i ≤ 1 := (hN i (hNi.trans hi)).trans (Real.exp_le_one_iff.2 (by linarith))
      have hrr : r (i + 1) = r i - η := by
        have : (1 : ℝ) - q ≠ 0 := (sub_pos.2 hq1).ne'
        simp only [hr, hη, pow_succ]; field_simp; ring
      have r0 : 0 < r i := (Real.exp_pos _).trans_le (rge i)
      have hpos : 0 < a (i + 1) := (Real.exp_pos _).trans_le h2
      have hk : K * Real.exp (-(9 / 10) * γ * i) ≤ η * a (i + 1) ^ 2 := by
        calc K * Real.exp (-(9 / 10) * γ * i) ≤ |K| * Real.exp (-(9 / 10) * γ * i) :=
              mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le
          _ = η * Real.exp (-γ * (i + 1 : ℕ) / 4) ^ 2 := by
              simp only [hη, hE, hq, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; push_cast; ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h2 2) (by positivity)
      have η0 : 0 ≤ η := by positivity
      have h3 : r i * (1 - η) * a (i + 1) ^ 2 ≤ a (i + 1) * a (i + 2) := by
        calc r i * (1 - η) * a (i + 1) ^ 2 ≤ r i * (a i * a (i + 2)) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith [hs i]) r0.le
          _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (ha _)
      have h4 : r (i + 1) * a (i + 1) ≤ a (i + 2) := by
        refine le_of_mul_le_mul_left ?_ hpos
        refine le_trans ?_ h3
        have : r i - η ≤ r i * (1 - η) := by
          linarith [mul_le_mul_of_nonneg_right hr1 η0]
        rw [hrr]
        linarith [mul_le_mul_of_nonneg_right this (sq_nonneg (a (i + 1)))]
      refine ⟨h4, le_trans ?_ h4⟩
      refine le_trans ?_ (mul_le_mul (rge _) h2 (Real.exp_pos _).le ((Real.exp_pos _).le.trans (rge _)))
      rw [hrs, ← Real.exp_add]; apply le_of_eq; push_cast; ring_nf
  refine ⟨i₀ + 1, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt (Nat.lt_of_succ_le hi))
  exact (key k (by omega)).2

end ArtinGaloisProofs.HadamardHankelDeterminants
