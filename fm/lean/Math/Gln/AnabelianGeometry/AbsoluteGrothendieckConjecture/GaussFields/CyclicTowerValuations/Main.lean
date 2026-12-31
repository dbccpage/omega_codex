import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.CyclicTowerValuations.FrobeniusEstimates

namespace AbsoluteGrothendieck.GaussFields.CyclicTowerValuations

open Finset IsUltrametricDist

universe u

theorem isNormBoundOn_mono {Ω : Type u} [NormedField Ω] {S : Set Ω} {T : Ω → Ω} {ρ ρ' : ℝ}
    (h : ρ ≤ ρ') (hb : isNormBoundOn S T ρ) : isNormBoundOn S T ρ' :=
  fun x hx => (hb x hx).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))

theorem max_pow_le_max_pow_left (a c : ℝ) (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ) (hk : k ≠ 0) :
    max a c ^ k ≤ max (a ^ k) c := by
  rcases le_total a c with h | h
  · rw [max_eq_right h]; exact (pow_le_of_le_one hc0 hc1 hk).trans (le_max_right _ _)
  · rw [max_eq_left h]; exact le_max_left _ _

theorem cyclicTowerRecursiveEstimate_thm : cyclicTowerRecursiveEstimate.{u} := by
  intro Ω _ _ p hp hpΩ E γ hT n σ τ hσ0 hσ1 hbσ hbτ w hw
  obtain ⟨hiso, hmono, hstab, hper, hfix⟩ := hT
  by_cases hw0 : w = 0
  · subst hw0; simp [hp.ne_zero]
  set g := γ ^ (p ^ n) with hgdef
  have hgiso : ∀ x, ‖g x‖ = ‖x‖ := norm_ringEquiv_pow_apply γ hiso _
  have hgS : ∀ x ∈ E (n + 1), g x ∈ E (n + 1) := ringEquiv_pow_apply_mem_subfield _ γ (hstab _) _
  have hgp : ∀ x ∈ E (n + 1), (g ^ p) x = x := by
    intro x hx; rw [hgdef, ← pow_mul, ← pow_succ]; exact hper (n + 1) x hx
  set w' := ∏ i ∈ range p, (g ^ i) w with hw'
  have hw'mem : w' ∈ E (n + 1) := prod_mem (fun i _ => ringEquiv_pow_apply_mem_subfield _ g hgS i w hw)
  have hgw' : g w' = w' := by
    rw [hw', map_prod]
    simp_rw [← ringEquiv_pow_succ_apply]
    have e1 := prod_range_succ' (fun i => (g ^ i) w) p
    have e2 := prod_range_succ (fun i => (g ^ i) w) p
    rw [e1, hgp w hw, ringEquiv_pow_zero_apply] at e2
    exact mul_right_cancel₀ hw0 e2
  have hw'E : w' ∈ E n := hfix n w' hw'mem (by rw [← hgdef]; exact hgw')
  have hnw' : ‖w'‖ = ‖w‖ ^ p := by
    rw [hw', norm_prod]; simp_rw [norm_ringEquiv_pow_apply g hgiso]; rw [prod_const, card_range]
  have hN := cyclicTowerNormEstimate_thm Ω p (E (n + 1)) g hgiso σ hσ0 hσ1 hbσ w hw
  have hF := cyclicTowerFrobeniusEstimate_thm Ω p hp hpΩ γ hiso w
  have hC := hbτ w' hw'E
  set M := max (p : ℝ)⁻¹ (max σ τ)
  have hwp : 0 ≤ ‖w‖ ^ p := by positivity
  have e : (γ w - w) ^ p = ((γ w - w) ^ p - (γ (w ^ p) - w ^ p)) +
      (γ (w ^ p - w') + (-(w ^ p - w') + (γ w' - w'))) := by rw [map_sub]; ring
  rw [← norm_pow, e]
  have hB : ‖w ^ p - w'‖ ≤ σ * ‖w‖ ^ p := by rw [← norm_neg, neg_sub]; exact hN
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact hF.trans (by gcongr; exact le_max_left _ _)
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [hiso]; exact hB.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_neg]; exact hB.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · rw [hnw'] at hC; exact hC.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

theorem cyclicTowerBoundAttained_thm : cyclicTowerBoundAttained.{u} := by
  intro Ω _ _ p E γ hT hSt hIn n
  obtain ⟨hiso, hmono, hstab, hper, hfix⟩ := hT
  obtain ⟨r, b, hb, hrep⟩ := hSt n
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; obtain ⟨a, _, h1⟩ := hrep 1 (E n).one_mem; simp at h1
    · exact h
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (univ : Finset (Fin r))
    (fun i => ‖γ (b i) - b i‖) ⟨⟨0, hr⟩, mem_univ _⟩
  refine ⟨b i0, (hb i0).1, (hb i0).2, hIn n _ (hb i0).1 (hb i0).2.le, ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := hrep x hx
  have hfix0 : ∀ i, γ (a i) = a i := fun i => by simpa using hper 0 (a i) (ha i).1
  have e : γ (∑ i, a i * b i) - ∑ i, a i * b i = ∑ i, a i * (γ (b i) - b i) := by
    rw [map_sum]; simp_rw [map_mul, hfix0, mul_sub]; rw [sum_sub_distrib]
  show ‖γ (∑ i, a i * b i) - ∑ i, a i * b i‖ ≤ _
  rw [e]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro i _
  rw [norm_mul]
  calc _ ≤ ‖∑ j, a j * b j‖ * ‖γ (b i0) - b i0‖ :=
        mul_le_mul (ha i).2 (hi0 i (mem_univ _)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem isNormBoundOn_prime_pow_iterate {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ) (hp : p.Prime)
    (hpΩ : ‖(p : Ω)‖ = (p : ℝ)⁻¹) (S : Subfield Ω) (g : Ω ≃+* Ω) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hS : ∀ x ∈ S, g x ∈ S) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb : isNormBoundOn (S : Set Ω) (fun x => g x - x) ρ) (m : ℕ) :
    isNormBoundOn (S : Set Ω) (fun x => (g ^ (p ^ m)) x - x) (max (ρ ^ (p ^ m)) (p : ℝ)⁻¹) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  induction m with
  | zero =>
    simp only [pow_zero, pow_one]
    exact isNormBoundOn_mono (le_max_left _ _) hb
  | succ m ih =>
    set g' := g ^ (p ^ m)
    have hg' : ∀ x, ‖g' x‖ = ‖x‖ := norm_ringEquiv_pow_apply g hg _
    have hS' : ∀ x ∈ S, g' x ∈ S := ringEquiv_pow_apply_mem_subfield S g hS _
    have h0 : 0 ≤ max (ρ ^ (p ^ m)) (p : ℝ)⁻¹ := le_max_of_le_right hp0
    have h1 : max (ρ ^ (p ^ m)) (p : ℝ)⁻¹ ≤ 1 := max_le (pow_le_one₀ hρ0 hρ1) hp1
    have := cyclicTowerPowEstimate_thm Ω p hp hpΩ S g' hg' hS' _ h0 h1 ih
    rw [← pow_mul, ← pow_succ] at this
    refine isNormBoundOn_mono ?_ this
    refine (max_pow_le_max_pow_left _ _ (by positivity) hp0 hp1 p hp.ne_zero |> max_le_max_right _).trans ?_
    rw [max_assoc, max_self, ← pow_mul, ← pow_succ]

theorem cyclicTowerRamificationEstimate_thm : cyclicTowerRamificationEstimate.{u} := by
  intro Ω _ _ p hp hpΩ E γ hT hSt hIn
  have hA := cyclicTowerBoundAttained_thm Ω p E γ hT hSt hIn
  have hT' := hT
  obtain ⟨hiso, hmono, hstab, hper, hfix⟩ := hT'
  choose b hbE hb1 hblt hbd using hA
  set r : ℕ → ℝ := fun n => ‖γ (b n) - b n‖ with hr
  have hr0 : ∀ n, 0 ≤ r n := fun n => norm_nonneg _
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.pos; positivity
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hrec : ∀ m, 2 ≤ m → r (m + 1) ^ p ≤ max (p : ℝ)⁻¹ (r m) := by
    intro m hm
    set R := r (m + 1)
    have hR0 : 0 ≤ R := hr0 _
    have hR1 : R < 1 := hblt (m + 1)
    have hσ := isNormBoundOn_prime_pow_iterate p hp hpΩ (E (m + 1)) γ hiso (hstab _) R hR0 hR1.le (hbd (m + 1)) m
    have hσ0 : 0 ≤ max (R ^ (p ^ m)) (p : ℝ)⁻¹ := le_max_of_le_right hp0.le
    have hσ1 : max (R ^ (p ^ m)) (p : ℝ)⁻¹ ≤ 1 := max_le (pow_le_one₀ hR0 hR1.le) hp1.le
    have hs := cyclicTowerRecursiveEstimate_thm Ω p hp hpΩ E γ hT m _ (r m) hσ0 hσ1 hσ (hbd m) (b (m + 1)) (hbE _)
    rw [hb1, one_pow, mul_one] at hs
    have hpm : p + 1 ≤ p ^ m := by
      have h2 : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
      have := hp.two_le
      nlinarith
    have norms_le_uniformBound : R ^ (p ^ m) ≤ R ^ p * R := by
      rw [← pow_succ]; exact pow_le_pow_of_le_one hR0 hR1.le hpm
    have h3 : R ^ p ≤ max (max (p : ℝ)⁻¹ (r m)) (R ^ (p ^ m)) := hs.trans
      (max_le (le_max_of_le_left (le_max_left _ _))
        (max_le (max_le (le_max_right _ _) (le_max_of_le_left (le_max_left _ _)))
          (le_max_of_le_left (le_max_right _ _))))
    rcases le_max_iff.mp h3 with h4 | h4
    · exact h4
    · have hRp : 0 ≤ R ^ p := by positivity
      have : R ^ p ≤ 0 := by nlinarith
      exact this.trans (le_max_of_le_left hp0.le)
  set s := max (p : ℝ)⁻¹ (r 2)
  have hs1 : (p : ℝ)⁻¹ ≤ s := le_max_left _ _
  have hslt : s < 1 := max_lt hp1 (hblt 2)
  have hA2 : ∀ k, r (k + 2) ^ (p ^ k) ≤ s := by
    intro k
    induction k with
    | zero => simp only [pow_zero, pow_one]; exact le_max_right _ _
    | succ k ih =>
      have h1 := hrec (k + 2) (by omega)
      rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ', pow_mul]
      calc (r (k + 2 + 1) ^ p) ^ (p ^ k) ≤ (max (p : ℝ)⁻¹ (r (k + 2))) ^ (p ^ k) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = (max (r (k + 2)) (p : ℝ)⁻¹) ^ (p ^ k) := by rw [max_comm]
        _ ≤ max (r (k + 2) ^ (p ^ k)) (p : ℝ)⁻¹ :=
            max_pow_le_max_pow_left _ _ (hr0 _) hp0.le hp1.le _ (pow_ne_zero _ hp.ne_zero)
        _ ≤ s := max_le ih hs1
  refine ⟨s, hs1, hslt, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    refine ⟨r (k + 2), hr0 _, ?_, hbd _⟩
    rw [show k + 2 - 2 = k by omega]; exact hA2 k
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hb := isNormBoundOn_prime_pow_iterate p hp hpΩ (E (k + 3)) γ hiso (hstab _) (r (k + 3)) (hr0 _)
      (hblt _).le (hbd _) (k + 2)
    rw [show k + 3 - 1 = k + 2 by omega]
    refine isNormBoundOn_mono (max_le ?_ hs1) hb
    have h5 := hA2 (k + 1)
    rw [show k + 1 + 2 = k + 3 by omega] at h5
    rw [pow_succ, pow_mul]
    calc (r (k + 3) ^ (p ^ (k + 1))) ^ p ≤ s ^ p := pow_le_pow_left₀ (hr0 _ |> pow_nonneg <| _) h5 _
      _ ≤ s := pow_le_of_le_one (hp0.le.trans hs1) hslt.le hp.ne_zero

end AbsoluteGrothendieck.GaussFields.CyclicTowerValuations
