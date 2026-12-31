import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.AxSenTate.AxConstant

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

section lmC102
open Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem ax_lemma_exists_fixed_norm_sub_le (Γ : Subgroup (Gp p)) : ∀ d (x : PadicAlgCl p) (D : ℝ) (G : (PadicAlgCl p)[X]),
    G ≠ 0 → G.eval x = 0 → (∀ s ∈ Γ, ∀ i, s (G.coeff i) = G.coeff i) → G.natDegree ≤ d →
    (∀ s ∈ Γ, ‖s x - x‖ ≤ D) →
    ∃ a, (∀ s ∈ Γ, s a = a) ∧ ‖x - a‖ ≤ (p : ℝ) ^ axConstantExponent p d * D := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro x D G hG0 hGx hGfix hGd hx
  classical
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hD : 0 ≤ D := (norm_nonneg _).trans (hx 1 Γ.one_mem)
  set S := G.roots.toFinset.filter (fun y => ∃ s ∈ Γ, s x = y) with hS
  have hxS : x ∈ S := by
    rw [hS, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hG0]
    exact ⟨hGx, 1, Γ.one_mem, AlgEquiv.one_apply x⟩
  have hSc : ∀ y ∈ S, ‖y - x‖ ≤ D := by
    intro y hy
    rw [hS, Finset.mem_filter] at hy
    obtain ⟨s, hs, rfl⟩ := hy.2
    exact hx s hs
  have hSst : ∀ s ∈ Γ, ∀ y ∈ S, s y ∈ S := by
    intro s hs y hy
    rw [hS, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hG0] at hy ⊢
    obtain ⟨hyr, t, ht, rfl⟩ := hy
    exact ⟨eval_galois_root_eq_zero_of_coeff_fixed s G (hGfix s hs) _ hyr, s * t, Γ.mul_mem hs ht, AlgEquiv.mul_apply s t x⟩
  have hcard : S.card ≤ d := le_trans (Finset.card_filter_le _ _)
    (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' G) hGd))
  by_cases h1 : S.card ≤ 1
  · refine ⟨x, fun s hs => Finset.card_le_one.mp h1 _ (hSst s hs x hxS) x hxS, ?_⟩
    rw [sub_self, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hp0.le _) hD
  push_neg at h1
  have key : ∀ q : ℕ, ∀ t : ℝ, 0 < q → q < S.card → 0 ≤ t →
      (∀ β : PadicAlgCl p, ‖((S.card.choose q : ℕ) : PadicAlgCl p)‖ * ‖x - β‖ ^ (S.card - q) ≤
        D ^ (S.card - q) → ‖x - β‖ ≤ (p : ℝ) ^ t * D) →
      axConstantExponent p (S.card - q) + t ≤ axConstantExponent p d →
      ∃ a, (∀ s ∈ Γ, s a = a) ∧ ‖x - a‖ ≤ (p : ℝ) ^ axConstantExponent p d * D := by
    intro q t hq0 hq ht hβ hc
    obtain ⟨H, hH0, hPointStabilizer, hHd, β, hβr, hβn⟩ := exists_root_norm_choose_mul_norm_sub_pow_le Γ S x hSst hD hSc q hq
    have hxβ := hβ β hβn
    have hpt : (1 : ℝ) ≤ (p : ℝ) ^ t := Real.one_le_rpow hp1 ht
    have hDD : D ≤ (p : ℝ) ^ t * D := le_mul_of_one_le_left hD hpt
    have hD' : 0 ≤ (p : ℝ) ^ t * D := mul_nonneg (Real.rpow_nonneg hp0.le _) hD
    have hmove : ∀ s ∈ Γ, ‖s β - β‖ ≤ (p : ℝ) ^ t * D := by
      intro s hs
      have e : s β - β = (s (β - x) + (s x - x)) + (x - β) := by rw [map_sub]; ring
      rw [e]
      refine (padicAlgCl_norm_add_le_max _ _).trans (max_le ((padicAlgCl_norm_add_le_max _ _).trans (max_le ?_ ?_)) hxβ)
      · rw [norm_galois_apply_padicAlgCl, norm_sub_rev]; exact hxβ
      · exact (hx s hs).trans hDD
    obtain ⟨a, ha, hβa⟩ := ih (S.card - q) (by omega) β ((p : ℝ) ^ t * D) H hH0 hβr hPointStabilizer hHd hmove
    refine ⟨a, ha, ?_⟩
    have hpc : (1 : ℝ) ≤ (p : ℝ) ^ axConstantExponent p (S.card - q) :=
      Real.one_le_rpow hp1 (axConstantExponent_nonneg _)
    have e2 : x - a = (x - β) + (β - a) := by ring
    calc ‖x - a‖ = ‖(x - β) + (β - a)‖ := by rw [e2]
      _ ≤ max ‖x - β‖ ‖β - a‖ := padicAlgCl_norm_add_le_max _ _
      _ ≤ (p : ℝ) ^ axConstantExponent p (S.card - q) * ((p : ℝ) ^ t * D) :=
          max_le (hxβ.trans (le_mul_of_one_le_left hD' hpc)) hβa
      _ = (p : ℝ) ^ (axConstantExponent p (S.card - q) + t) * D := by rw [Real.rpow_add hp0]; ring
      _ ≤ (p : ℝ) ^ axConstantExponent p d * D :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1 hc) hD
  obtain ⟨e, m1, hm1, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := S.card) (by omega) p hp.ne_one
  by_cases mirabolic_castSucc_castSucc : m1 = 1
  · subst mirabolic_castSucc_castSucc
    rw [mul_one] at hm
    obtain ⟨r, rfl⟩ : ∃ r, e = r + 1 := by
      rcases e with _ | r
      · rw [pow_zero] at hm; omega
      · exact ⟨r, rfl⟩
    have hlt : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
    have hpos : 0 < p ^ r := pow_pos hp.pos r
    have hk0 : p ^ (r + 1) - p ^ r ≠ 0 := by omega
    refine key (p ^ r) (((p ^ (r + 1) - p ^ r : ℕ) : ℝ)⁻¹) hpos (by omega) (by positivity) ?_ ?_
    · intro β hβ
      rw [hm, norm_choose_prime_pow_succ r] at hβ
      have h3 : ‖x - β‖ ^ (p ^ (r + 1) - p ^ r) ≤
          ((p : ℝ) ^ (((p ^ (r + 1) - p ^ r : ℕ) : ℝ)⁻¹) * D) ^ (p ^ (r + 1) - p ^ r) := by
        rw [mul_pow, Real.rpow_inv_natCast_pow hp0.le hk0]
        have := mul_le_mul_of_nonneg_left hβ hp0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul] at this
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hp0.le _) hD) hk0).mp h3
    · rw [hm]
      exact (axConstantExponent_add_inv_le r).trans (axConstantExponent_mono (by rw [← hm]; exact hcard))
  · have hm1pos : 1 < m1 := by
      rcases m1 with _ | _ | m1
      · rw [mul_zero] at hm; omega
      · exact absurd rfl mirabolic_castSucc_castSucc
      · omega
    have hpos : 0 < p ^ e := pow_pos hp.pos e
    have hlt : p ^ e < p ^ e * m1 := lt_mul_of_one_lt_right hpos hm1pos
    refine key (p ^ e) 0 hpos (by rw [hm]; exact hlt) le_rfl ?_ ?_
    · intro β hβ
      rw [hm, norm_choose_prime_pow_mul_eq_one₂ e m1 hm1, one_mul] at hβ
      rw [Real.rpow_zero, one_mul]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hD (by omega)).mp hβ
    · rw [add_zero]
      exact axConstantExponent_mono (by omega)

end lmC102

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]

theorem ax_lemma (Γ : Subgroup (Gp p)) (x : PadicAlgCl p) {D : ℝ} (h : ∀ s ∈ Γ, ‖s x - x‖ ≤ D) :
    ∃ a, (∀ s ∈ Γ, s a = a) ∧ ‖x - a‖ ≤ p ^ 2 * D := by
  have hp : p.Prime := Fact.out
  have hint : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hP0 : (minpoly ℚ_[p] x).map (algebraMap ℚ_[p] (PadicAlgCl p)) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hPx : ((minpoly ℚ_[p] x).map (algebraMap ℚ_[p] (PadicAlgCl p))).eval x = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have hPfix : ∀ s ∈ Γ, ∀ i, s (((minpoly ℚ_[p] x).map (algebraMap ℚ_[p] (PadicAlgCl p))).coeff i) =
      ((minpoly ℚ_[p] x).map (algebraMap ℚ_[p] (PadicAlgCl p))).coeff i := by
    intro s _ i
    rw [Polynomial.coeff_map]
    exact s.commutes _
  obtain ⟨a, ha, hxa⟩ := ax_lemma_exists_fixed_norm_sub_le Γ _ x D _ hP0 hPx hPfix le_rfl h
  refine ⟨a, ha, hxa.trans ?_⟩
  have hD : 0 ≤ D := (norm_nonneg _).trans (h 1 Γ.one_mem)
  apply mul_le_mul_of_nonneg_right _ hD
  have := Real.rpow_le_rpow_of_exponent_le (x := (p : ℝ)) (by exact_mod_cast hp.one_lt.le)
    (axConstantExponent_le_two (p := p) ((minpoly ℚ_[p] x).map (algebraMap ℚ_[p] (PadicAlgCl p))).natDegree)
  rwa [Real.rpow_two] at this

end MumfordTateTateForms
