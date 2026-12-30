import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.PrincipalIdealDomain

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter

noncomputable section

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem norm_finset_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → F) {D : ℝ} (hD : 0 < D)
    (h : ∀ i ∈ s, ‖f i‖ < D) : ‖∑ i ∈ s, f i‖ < D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hD
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem fin_one_add_eq_of_mem_antidiagonal (t : Fin 1 →₀ ℕ) (x : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ))
    (hx : x ∈ Finset.HasAntidiagonal.antidiagonal t) : x.1 0 + x.2 0 = t 0 := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]; rfl

theorem norm_coeff_mul_weierstrassDegree_add {q G : MvPowerSeries (Fin 1) F}
    (hq : q ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (hG : G ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
    {n N : ℕ} (hqn : hasWeierstrassDegree q n) (hGN : hasWeierstrassDegree G N) :
    ‖coeff (Finsupp.single 0 (n + N)) (q * G)‖ =
        polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G ∧
      ∀ t : Fin 1 →₀ ℕ, n + N < t 0 → ‖coeff t (q * G)‖ <
        polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G := by
  obtain ⟨hq0, hqn1, hqn2⟩ := hqn
  obtain ⟨hG0, hGN1, hGN2⟩ := hGN
  set gq := polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q
  set gG := polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G
  have hqpos : 0 < gq := polyradiusGaussNorm_pos (fun _ => one_pos) hq hq0
  have hGpos : 0 < gG := polyradiusGaussNorm_pos (fun _ => one_pos) hG hG0
  have hqle : ∀ t, ‖coeff t q‖ ≤ gq := norm_coeff_le_polyradiusGaussNorm_one hq
  have hGle : ∀ t, ‖coeff t G‖ ≤ gG := norm_coeff_le_polyradiusGaussNorm_one hG
  have hsmall : ∀ x : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ), n + N ≤ x.1 0 + x.2 0 → x.1 0 ≠ n →
      ‖coeff x.1 q * coeff x.2 G‖ < gq * gG := by
    intro x hx hne
    rw [norm_mul]
    rcases lt_or_gt_of_ne hne with h | h
    · have h2 : N < x.2 0 := by omega
      calc ‖coeff x.1 q‖ * ‖coeff x.2 G‖ ≤ gq * ‖coeff x.2 G‖ :=
            mul_le_mul_of_nonneg_right (hqle _) (norm_nonneg _)
        _ < gq * gG := mul_lt_mul_of_pos_left (hGN2 _ h2) hqpos
    · calc ‖coeff x.1 q‖ * ‖coeff x.2 G‖ ≤ ‖coeff x.1 q‖ * gG :=
            mul_le_mul_of_nonneg_left (hGle _) (norm_nonneg _)
        _ < gq * gG := mul_lt_mul_of_pos_right (hqn2 _ h) hGpos
  refine ⟨?_, fun t ht => ?_⟩
  · rw [coeff_mul]
    set tN := Finsupp.single (0 : Fin 1) (n + N) with htNdef
    set x0 : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) := (Finsupp.single 0 n, Finsupp.single 0 N) with hyp514
    have hx0 : x0 ∈ Finset.HasAntidiagonal.antidiagonal tN := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal, hyp514, htNdef, Finsupp.single_add]
    rw [← Finset.add_sum_erase _ _ hx0]
    have htN : tN 0 = n + N := by rw [htNdef, Finsupp.single_eq_same]
    have hrest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal tN).erase x0, coeff x.1 q * coeff x.2 G‖ < gq * gG := by
      refine norm_finset_sum_lt_of_forall_lt _ _ (mul_pos hqpos hGpos) fun x hx => ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      have hs := fin_one_add_eq_of_mem_antidiagonal tN x hmem
      refine hsmall x (by omega) fun h1 => hne ?_
      have h2 : x.2 0 = N := by omega
      refine Prod.ext ?_ ?_
      · rw [finsupp_fin_one_eq_single₃ x.1, h1]
      · rw [finsupp_fin_one_eq_single₃ x.2, h2]
    have htop : ‖coeff x0.1 q * coeff x0.2 G‖ = gq * gG := by
      rw [norm_mul, hyp514]; exact congrArg₂ (· * ·) hqn1 hGN1
    calc ‖coeff x0.1 q * coeff x0.2 G +
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal tN).erase x0, coeff x.1 q * coeff x.2 G‖
        = max ‖coeff x0.1 q * coeff x0.2 G‖
            ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal tN).erase x0, coeff x.1 q * coeff x.2 G‖ :=
          IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [htop]; exact ne_of_gt hrest)
      _ = gq * gG := by rw [htop]; exact max_eq_left hrest.le
  · rw [coeff_mul]
    refine norm_finset_sum_lt_of_forall_lt _ _ (mul_pos hqpos hGpos) fun x hx => ?_
    have hs := fin_one_add_eq_of_mem_antidiagonal t x hx
    by_cases h1 : x.1 0 = n
    · rw [norm_mul]
      have h2 : N < x.2 0 := by omega
      calc ‖coeff x.1 q‖ * ‖coeff x.2 G‖ ≤ gq * ‖coeff x.2 G‖ :=
            mul_le_mul_of_nonneg_right (hqle _) (norm_nonneg _)
        _ < gq * gG := mul_lt_mul_of_pos_left (hGN2 _ h2) hqpos
    · exact hsmall x (by omega) h1

theorem hasWeierstrassDegree_mul {q G : MvPowerSeries (Fin 1) F}
    (hq : q ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (hG : G ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
    {n N : ℕ} (hqn : hasWeierstrassDegree q n) (hGN : hasWeierstrassDegree G N) : hasWeierstrassDegree (q * G) (n + N) := by
  obtain ⟨h1, h2⟩ := norm_coeff_mul_weierstrassDegree_add hq hG hqn hGN
  have hmul := polyradiusGaussNorm_mul (fun _ : Fin 1 => one_pos) hq hG
  have hpos : 0 < polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G :=
    mul_pos (polyradiusGaussNorm_pos (fun _ => one_pos) hq hqn.1) (polyradiusGaussNorm_pos (fun _ => one_pos) hG hGN.1)
  refine ⟨fun h0 => ?_, ?_, ?_⟩
  · rw [h0, map_zero, norm_zero] at h1; linarith
  · rw [h1]; exact hmul.symm
  · intro t ht; rw [show polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (q * G) = _ from hmul]; exact h2 t ht

theorem polyradiusGaussNorm_mul_add_eq_max {G q r : MvPowerSeries (Fin 1) F}
    (hG : G ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) {N : ℕ} (hGN : hasWeierstrassDegree G N)
    (hq : q ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (hr : r ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
    (hrN : ∀ t : Fin 1 →₀ ℕ, N ≤ t 0 → coeff t r = 0) :
    polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (q * G + r) =
      max (polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G)
        (polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) r) := by
  have hrh : ∀ i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) i := fun _ => one_pos
  have hmul := polyradiusGaussNorm_mul hrh hq hG
  have hsum : q * G + r ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := add_mem (mul_mem hq hG) hr
  have hz : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (0 : MvPowerSeries (Fin 1) F) = 0 :=
    (polyradiusGaussNorm_eq_zero_iff hrh (zero_mem (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))))).mpr rfl
  apply le_antisymm
  · rw [← hmul]; exact polyradiusGaussNorm_add_le_max hrh (mul_mem hq hG) hr
  have ha : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G ≤
      polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (q * G + r) := by
    by_cases hq0 : q = 0
    · rw [hq0, hz, zero_mul]; exact polyradiusGaussNorm_nonneg _ _
    obtain ⟨n, hn⟩ := hasWeierstrassDegree_exists hq hq0
    have htop := (norm_coeff_mul_weierstrassDegree_add hq hG hn hGN).1
    have hc : coeff (Finsupp.single 0 (n + N)) (q * G + r) = coeff (Finsupp.single 0 (n + N)) (q * G) := by
      rw [map_add, hrN _ (by rw [Finsupp.single_eq_same]; omega), add_zero]
    rw [← htop, ← hc]
    exact norm_coeff_le_polyradiusGaussNorm_one hsum _
  refine max_le ha ?_
  by_cases hr0 : r = 0
  · rw [hr0, hz]; exact polyradiusGaussNorm_nonneg _ _
  obtain ⟨t0, ht0⟩ := exists_norm_coeff_mul_eq_polyradiusGaussNorm hrh hr hr0
  rw [fin_one_prod_one_pow, mul_one] at ht0
  by_cases hle : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) r ≤
      polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G
  · exact hle.trans ha
  push Not at hle
  have hlt : ‖coeff t0 (q * G)‖ < ‖coeff t0 r‖ := by
    rw [ht0]; exact lt_of_le_of_lt ((norm_coeff_le_polyradiusGaussNorm_one (mul_mem hq hG) t0).trans hmul.le) hle
  have heq : ‖coeff t0 (q * G + r)‖ = ‖coeff t0 r‖ := by
    rw [map_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt), max_eq_right hlt.le]
  rw [← ht0, ← heq]
  exact norm_coeff_le_polyradiusGaussNorm_one hsum t0

theorem exists_inverse_of_hasWeierstrassDegree_zero [CompleteSpace F] {w : MvPowerSeries (Fin 1) F}
    (hw : w ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (hw0 : hasWeierstrassDegree w 0) :
    ∃ a ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)), a * w = 1 := by
  obtain ⟨q, hq, r, _, hr0, h⟩ := tateAlgebra_weierstrass_division hw hw0 (one_mem _)
  have hr : r = 0 := MvPowerSeries.ext fun t => by rw [hr0 t (Nat.zero_le _), map_zero]
  exact ⟨q, hq, by rw [h, hr, add_zero]⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
