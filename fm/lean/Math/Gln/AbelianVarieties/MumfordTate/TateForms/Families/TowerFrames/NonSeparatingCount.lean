import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.SeparationNorm

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {N : ℕ}

theorem badCount_pow (d E C₀ ν : ℕ) (hd : d ≠ 0) (hν : ν ≠ 0) :
    d * (2 ^ (E * ν) + 1) ^ (2 * d) * 2 ^ (C₀ * ν) ≤ 2 ^ ((C₀ + d + 2 * d * (E + 1)) * ν) := by
  have hν1 : 1 ≤ ν := Nat.pos_of_ne_zero hν
  have h1 : d ≤ 2 ^ (d * ν) :=
    (Nat.lt_two_pow_self (n := d)).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right d hν1))
  have h2 : 2 ^ (E * ν) + 1 ≤ 2 ^ ((E + 1) * ν) := by
    have h3 : 1 ≤ 2 ^ (E * ν) := Nat.one_le_two_pow
    calc 2 ^ (E * ν) + 1 ≤ 2 ^ (E * ν) * 2 := by omega
      _ = 2 ^ (E * ν + 1) := by rw [pow_succ]
      _ ≤ 2 ^ ((E + 1) * ν) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  calc d * (2 ^ (E * ν) + 1) ^ (2 * d) * 2 ^ (C₀ * ν)
      ≤ 2 ^ (d * ν) * (2 ^ ((E + 1) * ν)) ^ (2 * d) * 2 ^ (C₀ * ν) := by gcongr
    _ = 2 ^ ((C₀ + d + 2 * d * (E + 1)) * ν) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

theorem badCount_exp {F : Type} [Field F] (X : Tow Φ K N) (φ : X.S →+* F) (σ : X.S ≃+* X.S) (a t : ℕ) :
    φ (X.gt a t - σ (X.gt a t)) = ∑ i : Fin (Fintype.card (TowerFrameIndex Φ)), (t : F) ^ (i : ℕ) *
      (φ (X.W a ((Fintype.equivFin (TowerFrameIndex Φ)).symm i)) - φ (σ (X.W a ((Fintype.equivFin (TowerFrameIndex Φ)).symm i)))) := by
  simp only [Tow.gt, map_sum, map_sub, map_mul, map_pow, map_natCast, ← Finset.sum_sub_distrib]
  refine Fintype.sum_equiv (Fintype.equivFin (TowerFrameIndex Φ)) _ _ fun x => ?_
  simp only [Equiv.symm_apply_apply, mul_sub]

def badCount_w {F : Type} [Field F] (X : Tow Φ K N) (φ₁ : X.S →+* F) (a : ℕ) (p : X.G × X.G)
    (i : Fin (Fintype.card (TowerFrameIndex Φ))) : F :=
  φ₁ (p.1.1 (X.W a ((Fintype.equivFin (TowerFrameIndex Φ)).symm i))) -
    φ₁ (p.1.1 (p.2.1 (X.W a ((Fintype.equivFin (TowerFrameIndex Φ)).symm i))))

def badCount_B {F : Type} [NormedField F] (X : Tow Φ K N) (φ₀ : RegK Φ K →+* F) (φ₁ : X.S →+* F)
    (l a s T : ℕ) (p : X.G × X.G) : Set ℕ :=
  {t | t < T ∧ (∃ φ : X.S →+* F, X.Over φ₀ φ ∧ ∀ f, φ f = φ₁ (p.1.1 f)) ∧ X.Fix (l * a) p.2 ∧
    ¬X.Fix a p.2 ∧ ‖∑ i : Fin (Fintype.card (TowerFrameIndex Φ)), (t : F) ^ (i : ℕ) * badCount_w X φ₁ a p i‖ < (2 ^ s : ℝ)⁻¹}

theorem badCount [Φ.InvertsTwo] (hT : Φ.T.Nonempty) (hR : RelAll Φ K) (hl : l ≠ 0) {F : Type} [NormedField F] (hF : NatLow F) (φ₀ : RegK Φ K →+* F) (E : ℕ) :
    ∃ C : ℕ, ∀ C' ≥ C, ∀ ν ≠ 0, ∀ (X : Tow Φ K (l ^ ν)) a, Set.ncard {t | t < 2 ^ (E * ν) ∧ ¬X.SeparatesSheets φ₀ l (C' * ν) a t} ≤
      Fintype.card (TowerFrameIndex Φ) * Fintype.card X.G ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := sepNorm hT hR hl hF φ₀
  have hd : Fintype.card (TowerFrameIndex Φ) ≠ 0 := Fintype.card_ne_zero
  refine ⟨C₀ + Fintype.card (TowerFrameIndex Φ) + 2 * Fintype.card (TowerFrameIndex Φ) * (E + 1), fun C' hC' ν hν X a => ?_⟩
  have hkey : (Fintype.card (TowerFrameIndex Φ) : ℝ) * ((2 : ℝ) ^ (E * ν) + 1) ^ (2 * Fintype.card (TowerFrameIndex Φ)) * 2 ^ (C₀ * ν)
      ≤ 2 ^ (C' * ν) := by
    have h := (badCount_pow (Fintype.card (TowerFrameIndex Φ)) E C₀ ν hd hν).trans
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.mul_le_mul_right ν hC'))
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hdpos : (0 : ℝ) < Fintype.card (TowerFrameIndex Φ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  by_cases h0 : ∃ φ₁ : X.S →+* F, X.Over φ₀ φ₁
  swap
  · have hE : {t | t < 2 ^ (E * ν) ∧ ¬X.SeparatesSheets φ₀ l (C' * ν) a t} = ∅ :=
      Set.subset_empty_iff.mp fun t ht => (ht.2 fun φ hφ => absurd ⟨φ, hφ⟩ h0).elim
    rw [hE, Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨φ₁, hφ₁⟩ := h0
  have hgen : ∀ φ : X.S →+* F, X.Over φ₀ φ → ∃ τ ∈ X.G, ∀ f, φ f = φ₁ (τ f) := by
    intro φ hφ
    refine (X.sep F φ₁).2.1 φ fun f hf => ?_
    exact (DFunLike.congr_fun hφ ⟨f.1, hf⟩).trans (DFunLike.congr_fun hφ₁ ⟨f.1, hf⟩).symm
  have hup : ∀ φ : X.S →+* F, X.Over φ₀ φ → ∀ t < 2 ^ (E * ν), ‖φ (X.gt a t)‖ ≤ 2 ^ (C' * ν) := by
    intro φ hφ t ht
    have hW := (hC₀ ν hν X φ a hφ).1
    have hB1 : (1 : ℝ) ≤ (2 : ℝ) ^ (E * ν) + 1 := by
      have := pow_pos (two_pos (α := ℝ)) (E * ν); linarith
    have htn : ‖(t : F)‖ ≤ (2 : ℝ) ^ (E * ν) + 1 := by
      have h1 := Nat.norm_cast_le (α := F) t
      rw [norm_one, mul_one] at h1
      have h2 : (t : ℝ) ≤ 2 ^ (E * ν) := by exact_mod_cast ht.le
      linarith
    calc ‖φ (X.gt a t)‖ = ‖∑ x, (t : F) ^ (Fintype.equivFin (TowerFrameIndex Φ) x : ℕ) * φ (X.W a x)‖ := by
          simp only [Tow.gt, map_sum, map_mul, map_pow, map_natCast]
      _ ≤ ∑ x, ‖(t : F) ^ (Fintype.equivFin (TowerFrameIndex Φ) x : ℕ) * φ (X.W a x)‖ := norm_sum_le _ _
      _ ≤ ∑ _x : TowerFrameIndex Φ, ((2 : ℝ) ^ (E * ν) + 1) ^ (2 * Fintype.card (TowerFrameIndex Φ)) * 2 ^ (C₀ * ν) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, norm_pow]
          have hk : (Fintype.equivFin (TowerFrameIndex Φ) x : ℕ) ≤ 2 * Fintype.card (TowerFrameIndex Φ) := by
            have := (Fintype.equivFin (TowerFrameIndex Φ) x).isLt; omega
          exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) htn _).trans (pow_le_pow_right₀ hB1 hk))
            (hW x) (norm_nonneg _) (by positivity)
      _ = Fintype.card (TowerFrameIndex Φ) * (((2 : ℝ) ^ (E * ν) + 1) ^ (2 * Fintype.card (TowerFrameIndex Φ)) * 2 ^ (C₀ * ν)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 2 ^ (C' * ν) := by linarith [hkey]
  have hineq : (2 ^ (C' * ν) : ℝ)⁻¹ ≤ (2 ^ (C₀ * ν) : ℝ)⁻¹ /
      ((Fintype.card (TowerFrameIndex Φ) : ℝ) * (((2 ^ (E * ν) : ℕ) : ℝ) + 1) ^ (2 * Fintype.card (TowerFrameIndex Φ))) := by
    rw [div_eq_mul_inv, ← mul_inv]
    apply inv_anti₀ (mul_pos (pow_pos two_pos _) (mul_pos hdpos (pow_pos (by positivity) _)))
    push_cast
    linarith [hkey]
  have hBfin : ∀ p, (badCount_B X φ₀ φ₁ l a (C' * ν) (2 ^ (E * ν)) p).Finite := fun p =>
    (Set.finite_lt_nat (2 ^ (E * ν))).subset fun t ht => ht.1
  have hBcard : ∀ p, (badCount_B X φ₀ φ₁ l a (C' * ν) (2 ^ (E * ν)) p).ncard ≤ Fintype.card (TowerFrameIndex Φ) := by
    intro p
    rcases (badCount_B X φ₀ φ₁ l a (C' * ν) (2 ^ (E * ν)) p).eq_empty_or_nonempty with hB | ⟨t₀, ht₀⟩
    · rw [hB, Set.ncard_empty]
      exact Nat.zero_le _
    obtain ⟨-, ⟨φ, hφ, hφτ⟩, hs1, hs2, -⟩ := ht₀
    obtain ⟨x, hx⟩ := (hC₀ ν hν X φ a hφ).2 p.2 hs1 hs2
    have hw : ∃ i, (2 ^ (C₀ * ν) : ℝ)⁻¹ ≤ ‖badCount_w X φ₁ a p i‖ := by
      refine ⟨Fintype.equivFin (TowerFrameIndex Φ) x, ?_⟩
      rw [hφτ, map_sub, map_sub] at hx
      simpa only [badCount_w, Equiv.symm_apply_apply] using hx
    have hfb := ncard_small_polynomial_values_lt hF (Fintype.card (TowerFrameIndex Φ)) (2 ^ (E * ν)) (badCount_w X φ₁ a p) _ hw
    refine le_of_lt (lt_of_le_of_lt (Set.ncard_le_ncard ?_ ((Set.finite_lt_nat _).subset fun t ht => ht.1)) hfb)
    intro t ht
    obtain ⟨ht1, -, -, -, ht5⟩ := ht
    show _ ∧ _
    exact ⟨ht1, lt_of_lt_of_le ht5 hineq⟩
  have hsub : {t | t < 2 ^ (E * ν) ∧ ¬X.SeparatesSheets φ₀ l (C' * ν) a t} ⊆
      ⋃ p, badCount_B X φ₀ φ₁ l a (C' * ν) (2 ^ (E * ν)) p := by
    intro t ht
    obtain ⟨ht1, ht2⟩ : t < 2 ^ (E * ν) ∧ ¬X.SeparatesSheets φ₀ l (C' * ν) a t := ht
    by_contra hnot
    apply ht2
    intro φ hφ
    refine ⟨hup φ hφ t ht1, fun σ hσ1 hσ2 => ?_⟩
    by_contra hlt
    push_neg at hlt
    apply hnot
    obtain ⟨τ, hτG, hτ⟩ := hgen φ hφ
    refine Set.mem_iUnion.mpr ⟨(⟨τ, hτG⟩, σ), ?_⟩
    show _ ∧ _
    refine ⟨ht1, ⟨φ, hφ, hτ⟩, hσ1, hσ2, ?_⟩
    have hx := badCount_exp X φ σ.1 a t
    rw [hx] at hlt
    simp only [hτ] at hlt
    exact hlt
  calc Set.ncard {t | t < 2 ^ (E * ν) ∧ ¬X.SeparatesSheets φ₀ l (C' * ν) a t}
      ≤ (⋃ p, badCount_B X φ₀ φ₁ l a (C' * ν) (2 ^ (E * ν)) p).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_iUnion hBfin)
    _ ≤ ∑ p, (badCount_B X φ₀ φ₁ l a (C' * ν) (2 ^ (E * ν)) p).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _p : X.G × X.G, Fintype.card (TowerFrameIndex Φ) := Finset.sum_le_sum fun p _ => hBcard p
    _ = Fintype.card (TowerFrameIndex Φ) * Fintype.card X.G ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]; ring

end MumfordTateTateForms.LG
