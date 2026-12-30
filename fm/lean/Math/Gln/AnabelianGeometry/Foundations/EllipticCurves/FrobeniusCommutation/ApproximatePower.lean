import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.Coordinates
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def IsApproxFrobeniusPower {l : ℕ} [Fact l.Prime] (m : ℕ) (ρ : ℝ) (a a' : ℂ_[l]) : Prop := ‖a‖ ≤ 1 ∧ ‖a'‖ ≤ 1 ∧ ‖a' - a ^ l ^ m‖ ≤ ρ

section R
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {ρ : ℝ}

theorem isApproxFrobeniusPower_add (hl : ‖(l : ℂ_[l])‖ ≤ ρ) {a a' b b' : ℂ_[l]} (ha : IsApproxFrobeniusPower m ρ a a') (hb : IsApproxFrobeniusPower m ρ b b') :
    IsApproxFrobeniusPower m ρ (a + b) (a' + b') := by
  refine ⟨padicComplex_norm_add_le₂ ha.1 hb.1, padicComplex_norm_add_le₂ ha.2.1 hb.2.1, ?_⟩
  have e : a' + b' - (a + b) ^ l ^ m = (a' - a ^ l ^ m) + ((b' - b ^ l ^ m) + -((a + b) ^ l ^ m - a ^ l ^ m - b ^ l ^ m)) := by ring
  rw [e]
  exact padicComplex_norm_add_le₂ ha.2.2 (padicComplex_norm_add_le₂ hb.2.2 (by rw [norm_neg]; exact (norm_add_pow_prime_pow_sub_le₂ l m ha.1 hb.1).trans hl))

theorem isApproxFrobeniusPower_neg (hq : Odd (l ^ m)) {a a' : ℂ_[l]} (ha : IsApproxFrobeniusPower m ρ a a') : IsApproxFrobeniusPower m ρ (-a) (-a') := by
  refine ⟨by rw [norm_neg]; exact ha.1, by rw [norm_neg]; exact ha.2.1, ?_⟩
  rw [hq.neg_pow, show -a' - -a ^ l ^ m = -(a' - a ^ l ^ m) by ring, norm_neg]
  exact ha.2.2

theorem isApproxFrobeniusPower_sub (hl : ‖(l : ℂ_[l])‖ ≤ ρ) (hq : Odd (l ^ m)) {a a' b b' : ℂ_[l]} (ha : IsApproxFrobeniusPower m ρ a a')
    (hb : IsApproxFrobeniusPower m ρ b b') : IsApproxFrobeniusPower m ρ (a - b) (a' - b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact isApproxFrobeniusPower_add hl ha (isApproxFrobeniusPower_neg hq hb)

theorem isApproxFrobeniusPower_mul {a a' b b' : ℂ_[l]} (ha : IsApproxFrobeniusPower m ρ a a') (hb : IsApproxFrobeniusPower m ρ b b') :
    IsApproxFrobeniusPower m ρ (a * b) (a' * b') := by
  refine ⟨by rw [norm_mul]; exact mul_le_one₀ ha.1 (norm_nonneg _) hb.1, by rw [norm_mul]; exact mul_le_one₀ ha.2.1 (norm_nonneg _) hb.2.1, ?_⟩
  have e : a' * b' - (a * b) ^ l ^ m = a' * (b' - b ^ l ^ m) + (a' - a ^ l ^ m) * b ^ l ^ m := by ring
  rw [e]
  refine padicComplex_norm_add_le₂ ?_ ?_
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.2.1).trans hb.2.2
  · rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb.1)).trans ha.2.2

theorem isApproxFrobeniusPower_const (hρ : 0 ≤ ρ) {c : ℂ_[l]} (hc : ‖c‖ ≤ 1) (hcq : c ^ l ^ m = c) : IsApproxFrobeniusPower m ρ c c :=
  ⟨hc, hc, by rw [hcq, sub_self, norm_zero]; exact hρ⟩

theorem isApproxFrobeniusPower_div {a a' b b' : ℂ_[l]} (ha : IsApproxFrobeniusPower m ρ a a') (hb : IsApproxFrobeniusPower m ρ b b') (hb1 : ‖b‖ = 1)
    (hb1' : ‖b'‖ = 1) : IsApproxFrobeniusPower m ρ (a / b) (a' / b') := by
  have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hb1; exact zero_ne_one hb1
  have hb0' : b' ≠ 0 := by intro h; rw [h, norm_zero] at hb1'; exact zero_ne_one hb1'
  have hbq : ‖b ^ l ^ m‖ = 1 := by rw [norm_pow, hb1, one_pow]
  have hbq0 : b ^ l ^ m ≠ 0 := pow_ne_zero _ hb0
  refine ⟨by rw [norm_div, hb1, div_one]; exact ha.1, by rw [norm_div, hb1', div_one]; exact ha.2.1, ?_⟩
  rw [div_pow, div_sub_div _ _ hb0' hbq0, norm_div, norm_mul, hb1', hbq, mul_one, div_one]
  have e : a' * b ^ l ^ m - b' * a ^ l ^ m = a' * (b ^ l ^ m - b') + (a' - a ^ l ^ m) * b' := by ring
  rw [e]
  refine padicComplex_norm_add_le₂ ?_ ?_
  · rw [norm_mul, norm_sub_rev]; exact (mul_le_of_le_one_left (norm_nonneg _) ha.2.1).trans hb.2.2
  · rw [norm_mul, hb1', mul_one]; exact ha.2.2

theorem exists_sqrt_near_unit (h2 : ‖(2 : ℂ_[l])‖ = 1) {z y₀ : ℂ_[l]} (hy : ‖y₀‖ = 1) (hz : ‖z - y₀ ^ 2‖ ≤ ρ) :
    ∃ y, y ^ 2 = z ∧ ‖y - y₀‖ ≤ ρ := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  have hp : ‖w - y₀‖ * ‖w + y₀‖ ≤ ρ := by
    rw [← norm_mul, show (w - y₀) * (w + y₀) = w ^ 2 - y₀ ^ 2 by ring, hw]; exact hz
  by_cases ha : ‖w - y₀‖ < 1
  · have hb : ‖w + y₀‖ = 1 := by
      have e : w + y₀ = (w - y₀) + 2 * y₀ := by ring
      have h3 : ‖2 * y₀‖ = 1 := by rw [norm_mul, h2, hy, one_mul]
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h3]; exact ha.ne), h3]
      exact max_eq_right ha.le
    exact ⟨w, hw, by rw [hb, mul_one] at hp; exact hp⟩
  · push Not at ha
    refine ⟨-w, by rw [neg_sq]; exact hw, ?_⟩
    rw [show -w - y₀ = -(w + y₀) by ring, norm_neg]
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) ha) hp
end R

theorem exists_norm_sub_eq_one_forall_mem {l : ℕ} [Fact l.Prime] (s : Finset ℂ_[l]) (hs : ∀ c ∈ s, ‖c‖ ≤ 1) :
    ∃ x₀ : ℂ_[l], ‖x₀‖ ≤ 1 ∧ ∀ c ∈ s, ‖x₀ - c‖ = 1 := by
  classical
  have hs' : ∀ c ∈ insert (0 : ℂ_[l]) s, ‖c‖ ≤ 1 := by
    intro c hc
    rcases Finset.mem_insert.1 hc with h | h
    · rw [h, norm_zero]; exact zero_le_one
    · exact hs c h
  have hmon : (∏ c ∈ insert (0 : ℂ_[l]) s, (X - C c)).Monic := monic_prod_of_monic _ _ fun c _ => monic_X_sub_C c
  have hnd : (∏ c ∈ insert (0 : ℂ_[l]) s, (X - C c)).natDegree = (insert (0 : ℂ_[l]) s).card := by
    rw [natDegree_prod_of_monic _ _ fun c _ => monic_X_sub_C c]; simp
  have hpos : 0 < (∏ c ∈ insert (0 : ℂ_[l]) s, (X - C c)).degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hnd]
    exact_mod_cast Finset.card_pos.2 ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root ((∏ c ∈ insert (0 : ℂ_[l]) s, (X - C c)) - C 1)
    (by rw [degree_sub_C hpos]; exact hpos.ne')
  have hev : ∏ c ∈ insert (0 : ℂ_[l]) s, (x₀ - c) = 1 := by
    have h3 := hx₀
    simp only [IsRoot, eval_sub, eval_C, eval_prod, eval_X] at h3
    exact sub_eq_zero.1 h3
  have hnorm : ∏ c ∈ insert (0 : ℂ_[l]) s, ‖x₀ - c‖ = 1 := by rw [← norm_prod, hev, norm_one]
  have hx1 : ‖x₀‖ ≤ 1 := by
    by_contra hc
    push Not at hc
    have hge : ∀ c ∈ insert (0 : ℂ_[l]) s, 1 ≤ ‖x₀ - c‖ := fun c hc' => by
      have h3 := IsUltrametricDist.norm_add_le_max (x₀ - c) c
      rw [sub_add_cancel] at h3
      rcases le_max_iff.1 h3 with h | h
      · linarith
      · linarith [hs' c hc']
    have h4 : 1 ≤ ∏ c ∈ (insert (0 : ℂ_[l]) s).erase 0, ‖x₀ - c‖ := by
      have := Finset.prod_le_prod₀ (s := (insert (0 : ℂ_[l]) s).erase 0) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
        fun c hc' => hge c (Finset.mem_of_mem_erase hc')
      simpa using this
    have h5 : (1 : ℝ) < ∏ c ∈ insert (0 : ℂ_[l]) s, ‖x₀ - c‖ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_insert_self 0 s), sub_zero]
      calc (1 : ℝ) < ‖x₀‖ := hc
        _ ≤ ‖x₀‖ * ∏ c ∈ (insert (0 : ℂ_[l]) s).erase 0, ‖x₀ - c‖ := le_mul_of_one_le_right (norm_nonneg _) h4
    rw [hnorm] at h5
    exact lt_irrefl _ h5
  refine ⟨x₀, hx1, fun c hc => ?_⟩
  have hle : ∀ c ∈ insert (0 : ℂ_[l]) s, ‖x₀ - c‖ ≤ 1 := fun c hc' => by
    rw [sub_eq_add_neg]; exact padicComplex_norm_add_le₂ hx1 (by rw [norm_neg]; exact hs' c hc')
  have hcs : c ∈ insert (0 : ℂ_[l]) s := Finset.mem_insert_of_mem hc
  by_contra hne
  have hlt : ‖x₀ - c‖ < 1 := lt_of_le_of_ne (hle c hcs) hne
  have h6 : ∏ c' ∈ insert (0 : ℂ_[l]) s, ‖x₀ - c'‖ < 1 := by
    rw [← Finset.mul_prod_erase _ _ hcs]
    calc ‖x₀ - c‖ * ∏ c' ∈ (insert (0 : ℂ_[l]) s).erase c, ‖x₀ - c'‖ ≤ ‖x₀ - c‖ * 1 :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
            fun c' hc' => hle c' (Finset.mem_of_mem_erase hc')) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  rw [hnorm] at h6
  exact lt_irrefl _ h6

end PadicSections.G.LocalCurveModels
