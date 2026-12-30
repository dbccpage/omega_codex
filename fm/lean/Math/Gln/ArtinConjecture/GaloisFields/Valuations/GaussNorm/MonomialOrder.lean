import Gln.ArtinConjecture.GaloisFields.Valuations.GaussNorm.RootsOfUnityEvaluation
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
open MvPowerSeries Filter Topology
namespace ArtinGaloisProofs.F8A_gauss

section comb
variable {e : ℕ} {W : Type} [CommRing W]

theorem monomial_eq_prod (β : Fin e →₀ ℕ) (c : W) :
    monomial β c = C c * ∏ i, X i ^ β i := by
  have h := monomial_eq (R := W) β (fun _ => 1)
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)] at h
  simp only [one_pow, Finset.prod_const_one, one_smul] at h
  rw [← h, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]

def gam (α0 : Fin e →₀ ℕ) (k : Fin e) : Fin e →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i < k then α0 i else if i = k then α0 k + 1 else 0)

theorem gam_apply (α0 : Fin e →₀ ℕ) (k i : Fin e) :
    gam α0 k i = if i < k then α0 i else if i = k then α0 k + 1 else 0 := rfl

def IsFirst (β α0 : Fin e →₀ ℕ) (k : Fin e) : Prop := β k ≠ α0 k ∧ ∀ i < k, β i = α0 i

theorem first_exists {β α0 : Fin e →₀ ℕ} (h : β ≠ α0) : ∃ k, IsFirst β α0 k := by
  classical
  have hne : (Finset.univ.filter (fun i => β i ≠ α0 i)).Nonempty := by
    by_contra H
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at H
    exact h (Finsupp.ext fun i => by simpa using H (Finset.mem_univ i))
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ id hne
  refine ⟨k, (Finset.mem_filter.1 hk).2, fun i hi => ?_⟩
  by_contra H
  exact absurd (hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, H⟩)) (not_le.2 hi)

theorem first_unique {β α0 : Fin e →₀ ℕ} {k k' : Fin e} (h : IsFirst β α0 k) (h' : IsFirst β α0 k') : k = k' := by
  rcases lt_trichotomy k k' with hl | hl | hl
  · exact absurd (h'.2 k hl) h.1
  · exact hl
  · exact absurd (h.2 k' hl) h'.1

theorem gam_le {β α0 : Fin e →₀ ℕ} {k : Fin e} (h : IsFirst β α0 k) (hgt : α0 k < β k) : gam α0 k ≤ β := by
  intro i
  rw [gam_apply]
  split_ifs with h1 h2
  · exact (h.2 i h1).ge
  · subst h2; exact hgt
  · exact Nat.zero_le _

theorem decomp [IsLocalRing W] (a : MvPowerSeries (Fin e) W) (α0 : Fin e →₀ ℕ) (ϖ : W)
    (hϖ : ∀ c ∈ IsLocalRing.maximalIdeal W, ϖ ∣ c)
    (hmin : ∀ β : Fin e →₀ ℕ, toLex (⇑β) < toLex (⇑α0) → coeff β a ∈ IsLocalRing.maximalIdeal W) :
    ∃ (h : MvPowerSeries (Fin e) W) (g : Fin e → MvPowerSeries (Fin e) W),
      a = monomial α0 (coeff α0 a) + C ϖ * h + ∑ k, monomial (gam α0 k) 1 * g k := by
  classical
  set M := IsLocalRing.maximalIdeal W
  let d : W → W := fun c => if hc : c ∈ M then (hϖ c hc).choose else 0
  have hd : ∀ c ∈ M, ϖ * d c = c := fun c hc => by
    simp only [d, dif_pos hc]; exact (hϖ c hc).choose_spec.symm
  let h : MvPowerSeries (Fin e) W := fun β => if β ≠ α0 ∧ coeff β a ∈ M then d (coeff β a) else 0
  let g : Fin e → MvPowerSeries (Fin e) W := fun k μ =>
    if μ + gam α0 k ≠ α0 ∧ coeff (μ + gam α0 k) a ∉ M ∧ IsFirst (μ + gam α0 k) α0 k then coeff (μ + gam α0 k) a else 0
  refine ⟨h, g, ?_⟩
  ext β
  have hterm : ∀ k, coeff β (monomial (gam α0 k) 1 * g k) =
      if β ≠ α0 ∧ coeff β a ∉ M ∧ IsFirst β α0 k then coeff β a else 0 := fun k => by
    rw [coeff_monomial_mul, one_mul]
    by_cases hle : gam α0 k ≤ β
    · rw [if_pos hle]
      change (if β - gam α0 k + gam α0 k ≠ α0 ∧ _ then _ else _) = _
      rw [tsub_add_cancel_of_le hle]
    · rw [if_neg hle, if_neg]
      rintro ⟨hb, hu, hf⟩
      refine hle (gam_le hf ?_)
      rcases lt_trichotomy (α0 k) (β k) with hl | hl | hl
      · exact hl
      · exact absurd hl.symm hf.1
      · exact absurd (hmin β ⟨k, fun i hi => hf.2 i hi, hl⟩) hu
  rw [map_add, map_add, map_sum, coeff_monomial, coeff_C_mul]
  simp_rw [hterm]
  change _ = _ + ϖ * (if β ≠ α0 ∧ coeff β a ∈ M then d (coeff β a) else 0) + _
  by_cases hb : β = α0
  · subst hb; simp
  by_cases hm : coeff β a ∈ M
  · simp [hb, hm, hd _ hm]
  · obtain ⟨k0, hk0⟩ := first_exists hb
    rw [if_neg hb, if_neg (fun H => hm H.2), zero_add, mul_zero, zero_add,
      Finset.sum_eq_single k0 (fun k _ hk => if_neg fun H => hk (first_unique H.2.2 hk0)) (by simp),
      if_pos ⟨hb, hm, hk0⟩]

end comb


section est
variable {e : ℕ} (p : ℕ) [Fact p.Prime]

def nn (i : Fin e) (j : ℕ) : ℕ := (i.val + 1) * (j + 1)

theorem gam_lt (α0 : Fin e →₀ ℕ) (k : Fin e) (j : ℕ) (hj : ∑ i, α0 i < p ^ (j + 1)) :
    ∏ i, tt p (nn i j) ^ (gam α0 k i) < ∏ i, tt p (nn i j) ^ (α0 i) := by
  classical
  set T : Fin e → ℝ := fun i => tt p (nn i j) with hT
  set x := tt p (nn k j + (j + 1)) with hx
  have hx0 : 0 < x := tt_pos p _
  have hx1 : x < 1 := tt_lt_one p _
  have hpt : ∀ i, T i ^ gam α0 k i * (if k < i then T i ^ α0 i else 1) = T i ^ α0 i * (if i = k then T k else 1) := by
    intro i
    rw [gam_apply]
    rcases lt_trichotomy i k with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp [pow_succ]
    · simp [h, not_lt.2 h.le, h.ne']
  set R := ∏ i, (if k < i then T i ^ α0 i else 1) with hR
  have hprod : (∏ i, T i ^ gam α0 k i) * R = (∏ i, T i ^ α0 i) * T k := by
    rw [hR, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => hpt i, Finset.prod_mul_distrib]
    simp
  set S := ∑ i, (if k < i then α0 i else 0) with hS
  have hRge : x ^ S ≤ R := by
    rw [hS, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> positivity) fun i _ => ?_
    split_ifs with h
    · refine pow_le_pow_left₀ hx0.le (tt_mono p ?_) _
      have : k.val + 1 ≤ i.val := h
      simp only [nn]; nlinarith
    · simp
  have hS_lt : S < p ^ (j + 1) :=
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ => by split_ifs <;> simp) hj
  have hTk : T k < R := by
    have : T k = x ^ p ^ (j + 1) := (tt_pow p (nn k j) (j + 1)).symm
    rw [this]
    exact lt_of_lt_of_le (pow_lt_pow_right_of_lt_one₀ hx0 hx1 hS_lt) hRge
  have hD : 0 < ∏ i, T i ^ α0 i := Finset.prod_pos fun i _ => pow_pos (tt_pos p _) _
  have hR0 : 0 < R := lt_of_lt_of_le (pow_pos hx0 _) hRge
  have := mul_lt_mul_of_pos_left hTk hD
  rw [← hprod] at this
  exact lt_of_mul_lt_mul_right this hR0.le

end est


section gauss
variable {e : ℕ} (p : ℕ) [Fact p.Prime]

theorem gauss_tendsto {W K : Type} [CommRing W] [IsLocalRing W] [Field K] [Algebra W K] (v : Valuation K NNReal)
    (φ : ℕ → MvPowerSeries (Fin e) W →+* K)
    (hle : ∀ j a, v (φ j a) ≤ 1)
    (hC : ∀ j w, φ j (C w) = algebraMap W K w)
    (hX : ∀ j (i : Fin e), ((v (φ j (X i)) : NNReal) : ℝ) = tt p (nn i j))
    (hunit : ∀ u : W, IsUnit u → v (algebraMap W K u) = 1)
    (ϖ : W) (hϖ : ∀ c ∈ IsLocalRing.maximalIdeal W, ϖ ∣ c) (hϖv : v (algebraMap W K ϖ) < 1)
    (a : MvPowerSeries (Fin e) W) (β0 : Fin e →₀ ℕ) (hβ0 : IsUnit (coeff β0 a)) :
    Tendsto (fun j => ((v (φ j a) : NNReal) : ℝ)) atTop (𝓝 1) := by
  classical
  let U : Set (Lex (Fin e → ℕ)) := {x | IsUnit (coeff (Finsupp.equivFunOnFinite.symm (ofLex x)) a)}
  have hne : toLex (⇑β0) ∈ U := by
    show IsUnit (coeff (Finsupp.equivFunOnFinite.symm (ofLex (toLex ⇑β0))) a)
    rwa [ofLex_toLex, Finsupp.equivFunOnFinite_symm_coe]
  set m := WellFounded.min wellFounded_lt U (Set.nonempty_of_mem hne) with hm
  set α0 : Fin e →₀ ℕ := Finsupp.equivFunOnFinite.symm (ofLex m) with hα0def
  have hα0c : toLex (⇑α0) = m := by rw [hα0def, Finsupp.coe_equivFunOnFinite_symm, toLex_ofLex]
  have hα0 : IsUnit (coeff α0 a) := WellFounded.min_mem wellFounded_lt U (Set.nonempty_of_mem hne)
  have hmin : ∀ β : Fin e →₀ ℕ, toLex (⇑β) < toLex (⇑α0) → coeff β a ∈ IsLocalRing.maximalIdeal W := by
    intro β hβ
    by_contra H
    have hU : toLex (⇑β) ∈ U := by
      show IsUnit (coeff (Finsupp.equivFunOnFinite.symm (ofLex (toLex ⇑β))) a)
      rw [ofLex_toLex, Finsupp.equivFunOnFinite_symm_coe]
      by_contra H'
      exact H ((IsLocalRing.mem_maximalIdeal _).2 H')
    rw [hα0c] at hβ
    exact absurd hβ (not_lt.2 (WellFounded.min_le wellFounded_lt hU))
  obtain ⟨h, g, hdec⟩ := decomp a α0 ϖ hϖ hmin
  set D : ℕ → ℝ := fun j => ∏ i, tt p (nn i j) ^ (α0 i) with hDdef
  have hmono : ∀ (β : Fin e →₀ ℕ) j, ((v (φ j (monomial β 1)) : NNReal) : ℝ) = ∏ i, tt p (nn i j) ^ β i := by
    intro β j
    rw [monomial_eq_prod, map_mul, map_prod, hC, map_one, one_mul, map_prod, NNReal.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, NNReal.coe_pow, hX]
  have hmain : ∀ j, ((v (φ j (monomial α0 (coeff α0 a))) : NNReal) : ℝ) = D j := by
    intro j
    show _ = ∏ i, tt p (nn i j) ^ α0 i
    rw [← hmono α0 j, show monomial α0 (coeff α0 a) = C (coeff α0 a) * monomial α0 1 by
      rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one], map_mul, map_mul, hC, hunit _ hα0,
      one_mul]
  have hDlim : Tendsto D atTop (𝓝 1) := by
    have hL : Tendsto (fun j => tt p j ^ (∑ i, α0 i)) atTop (𝓝 1) := by
      simpa using (tendsto_tt p).pow (∑ i, α0 i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds (fun j => ?_) (fun j => ?_)
    · rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (tt_pos p _).le _) fun i _ =>
        pow_le_pow_left₀ (tt_pos p _).le (tt_mono p ?_) _
      simp only [nn]; nlinarith
    · exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (tt_pos p _).le _) fun i _ =>
        pow_le_one₀ (tt_pos p _).le (tt_lt_one p _).le
  have hE1 : ∀ᶠ j in atTop, ((v (algebraMap W K ϖ) : NNReal) : ℝ) < D j :=
    (tendsto_order.1 hDlim).1 _ (by exact_mod_cast hϖv)
  have hE2 : ∀ᶠ j in atTop, ∀ k, ∏ i, tt p (nn i j) ^ (gam α0 k i) < D j := by
    filter_upwards [eventually_ge_atTop (∑ i, α0 i)] with j hj k
    refine gam_lt p α0 k j (lt_of_le_of_lt hj ?_)
    exact lt_trans (Nat.lt_succ_self j) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  have hEq : ∀ᶠ j in atTop, ((v (φ j a) : NNReal) : ℝ) = D j := by
    filter_upwards [hE1, hE2] with j h1 h2
    rw [← hmain j]
    congr 1
    conv_lhs => rw [hdec]
    rw [map_add (φ j), map_add (φ j), add_assoc]
    refine Valuation.map_add_eq_of_lt_left v (Valuation.map_add_lt v ?_ ?_)
    · rw [map_mul, map_mul, hC]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (hle j h)) ?_
      rw [← NNReal.coe_lt_coe, hmain j]; exact h1
    · rw [map_sum]
      refine Valuation.map_sum_lt' v ?_ fun k _ => ?_
      · rw [← NNReal.coe_pos, hmain j]; exact Finset.prod_pos fun i _ => pow_pos (tt_pos p _) _
      · rw [map_mul, map_mul]
        refine lt_of_le_of_lt (mul_le_of_le_one_right' (hle j _)) ?_
        rw [← NNReal.coe_lt_coe, hmain j, hmono]; exact h2 k
  exact hDlim.congr' (hEq.mono fun j hj => hj.symm)

end gauss

end ArtinGaloisProofs.F8A_gauss
