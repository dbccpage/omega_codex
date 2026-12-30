import Mathlib
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.a12_s4

theorem max_rpow_le (a b x l : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 0 ≤ x) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    max a b ^ (-x) ≤ a ^ (-(x * (1 - l))) * b ^ (-(x * l)) := by
  have hm : 1 ≤ max a b := le_trans ha (le_max_left _ _)
  have e : max a b ^ (-x) = max a b ^ (-(x * (1 - l))) * max a b ^ (-(x * l)) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  rw [e]
  have h1 : max a b ^ (-(x * (1 - l))) ≤ a ^ (-(x * (1 - l))) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (le_max_left _ _) (by nlinarith)
  have h2 : max a b ^ (-(x * l)) ≤ b ^ (-(x * l)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (le_max_right _ _) (by nlinarith)
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem count_summable {α : Type} (rk : α → ℕ) (cd : α → ℝ) (hcd : ∀ ρ, 1 ≤ cd ρ) (R : ℕ) (C K : ℝ) (hC : 0 ≤ C)
    (hcount : ∀ Q ≥ (1 : ℝ), {ρ | rk ρ ≤ R ∧ cd ρ ≤ Q}.Finite ∧ ({ρ | rk ρ ≤ R ∧ cd ρ ≤ Q}.ncard : ℝ) ≤ K * Q ^ C)
    (D : ℝ) (hD : C < D) : Summable fun ρ => if rk ρ ≤ R then cd ρ ^ (-D) else 0 := by
  set J : α → ℕ := fun ρ => ⌊Real.logb 2 (cd ρ)⌋₊
  have hJ1 : ∀ ρ, (2 : ℝ) ^ ((J ρ : ℕ) : ℝ) ≤ cd ρ := by
    intro ρ
    have h0 : 0 ≤ Real.logb 2 (cd ρ) := Real.logb_nonneg (by norm_num) (hcd ρ)
    have := Nat.floor_le h0
    calc (2 : ℝ) ^ ((J ρ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (cd ρ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
      _ = cd ρ := Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hcd ρ])
  have hJ2 : ∀ ρ, cd ρ ≤ (2 : ℝ) ^ (((J ρ : ℕ) : ℝ) + 1) := by
    intro ρ
    have := Nat.lt_floor_add_one (Real.logb 2 (cd ρ))
    calc cd ρ = (2 : ℝ) ^ (Real.logb 2 (cd ρ)) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hcd ρ])).symm
      _ ≤ (2 : ℝ) ^ (((J ρ : ℕ) : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this.le
  have hf : ∀ ρ, (if rk ρ ≤ R then cd ρ ^ (-D) else 0) ≤ if rk ρ ≤ R then (2 : ℝ) ^ (-(D * J ρ)) else 0 := by
    intro ρ; split
    · calc cd ρ ^ (-D) ≤ ((2 : ℝ) ^ ((J ρ : ℕ) : ℝ)) ^ (-D) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (hJ1 ρ) (by linarith)
        _ = (2 : ℝ) ^ (-(D * J ρ)) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
    · exact le_refl _
  set q : ℝ := (2 : ℝ) ^ (C - D)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeo : Summable fun j : ℕ => q ^ j := summable_geometric_of_lt_one hq0 hq1
  have hK : 0 ≤ K := by
    have h := (hcount 1 le_rfl).2
    have : (0 : ℝ) ≤ ({ρ | rk ρ ≤ R ∧ cd ρ ≤ 1}.ncard : ℝ) := Nat.cast_nonneg _
    rw [Real.one_rpow, mul_one] at h; linarith
  refine summable_of_sum_le (c := K * 2 ^ C * ∑' j : ℕ, q ^ j) (fun ρ => by
    split
    · exact Real.rpow_nonneg (by linarith [hcd ρ]) _
    · exact le_refl 0) fun s => ?_
  refine le_trans (Finset.sum_le_sum fun ρ _ => hf ρ) ?_
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := J) (t := (s.filter fun ρ => rk ρ ≤ R).image J)
    (fun ρ hρ => Finset.mem_image_of_mem _ hρ)]
  have exists_place_above₆ : ∀ j ∈ (s.filter fun ρ => rk ρ ≤ R).image J,
      ∑ ρ ∈ (s.filter fun ρ => rk ρ ≤ R).filter (fun ρ => J ρ = j), (2 : ℝ) ^ (-(D * J ρ)) ≤ K * 2 ^ C * q ^ j := by
    intro j _
    rw [Finset.sum_congr rfl (fun ρ hρ => by rw [(Finset.mem_filter.1 hρ).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hQ : (1 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) + 1) := Real.one_le_rpow (by norm_num) (by positivity)
    obtain ⟨hfin, hncard⟩ := hcount _ hQ
    have hsub : (((s.filter fun ρ => rk ρ ≤ R).filter (fun ρ => J ρ = j) : Finset α) : Set α) ⊆
        {ρ | rk ρ ≤ R ∧ cd ρ ≤ (2 : ℝ) ^ ((j : ℝ) + 1)} := by
      intro ρ hρ
      simp only [Finset.mem_coe, Finset.mem_filter] at hρ
      refine ⟨hρ.1.2, ?_⟩
      have := hJ2 ρ; rw [hρ.2] at this; exact this
    have hcard : (((s.filter fun ρ => rk ρ ≤ R).filter (fun ρ => J ρ = j)).card : ℝ) ≤
        K * ((2 : ℝ) ^ ((j : ℝ) + 1)) ^ C := by
      rw [← Set.ncard_coe_finset]
      exact le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hncard
    have e : K * ((2 : ℝ) ^ ((j : ℝ) + 1)) ^ C * (2 : ℝ) ^ (-(D * j)) = K * 2 ^ C * q ^ j := by
      rw [← Real.rpow_mul (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
      simp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
      congr 2; ring
    calc (((s.filter fun ρ => rk ρ ≤ R).filter (fun ρ => J ρ = j)).card : ℝ) * (2 : ℝ) ^ (-(D * j))
        ≤ K * ((2 : ℝ) ^ ((j : ℝ) + 1)) ^ C * (2 : ℝ) ^ (-(D * j)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := e
  refine le_trans (Finset.sum_le_sum exists_place_above₆) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hgeo.sum_le_tsum _ fun j _ => by positivity) (by positivity)

theorem tsum_pi_prod {α : Type} (w : α → ℝ≥0∞) : ∀ m : ℕ, ∑' π : Fin m → α, ∏ a, w (π a) = (∑' x, w x) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => α).tsum_eq (fun π => ∏ a, w (π a))]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left]
    rw [tsum_pi_prod w m, ENNReal.tsum_mul_right, pow_succ]
    ring

end ArtinGaloisProofs.a12_s4
