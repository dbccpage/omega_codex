import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.PolynomialDivision

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem inv_L_mul {L : Subfield K} {a b : K[X]} (ha : ∀ k, a.coeff k ∈ L) (hb : ∀ k, b.coeff k ∈ L)
    (k : ℕ) : (a * b).coeff k ∈ L := by
  rw [Polynomial.coeff_mul]; exact L.sum_mem fun x _ => L.mul_mem (ha _) (hb _)

theorem inv_L_C {L : Subfield K} {c : K} (hc : c ∈ L) (k : ℕ) : (C c).coeff k ∈ L := by
  rw [Polynomial.coeff_C]; split_ifs
  · exact hc
  · exact L.zero_mem

theorem inv_G_prop {L : Subfield K} {g : K[X]} {d : ℕ} (hgL : ∀ k, g.coeff k ∈ L)
    (hg1 : ∀ k, ‖g.coeff k‖ ≤ 1) (hgd : ‖g.coeff d‖ = 1) :
    (inv_G g d).Monic ∧ (inv_G g d).natDegree = d ∧ ∀ k, (inv_G g d).coeff k ∈ inv_R L := by
  have hd0 : g.coeff d ≠ 0 := norm_pos_iff.1 (by rw [hgd]; exact one_pos)
  have hc : (inv_G g d).coeff d = 1 := by rw [inv_G_coeff, if_pos le_rfl, inv_mul_cancel₀ hd0]
  have hle : (inv_G g d).natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [inv_G_coeff, if_neg (not_le.2 hN)]
  refine ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one d hle hc,
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)), fun k => ?_⟩
  rw [inv_G_coeff]
  split_ifs
  · refine ⟨L.mul_mem (L.inv_mem (hgL d)) (hgL k), ?_⟩
    rw [norm_mul, norm_inv, hgd, inv_one, one_mul]; exact hg1 k
  · exact (inv_R L).zero_mem

theorem inv_theta (g : K[X]) (d : ℕ) (h : ∀ k, d < k → ‖g.coeff k‖ < 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ k, d < k → ‖g.coeff k‖ ≤ θ := by
  classical
  have hne : (Finset.range (g.natDegree + 1)).Nonempty := ⟨0, by simp⟩
  let f : ℕ → ℝ := fun k => if d < k then ‖g.coeff k‖ else 0
  have hf0 : ∀ k, 0 ≤ f k := fun k => by
    show 0 ≤ (if d < k then ‖g.coeff k‖ else 0)
    split_ifs <;> simp
  have hle : ∀ k ∈ Finset.range (g.natDegree + 1), f k ≤ (Finset.range (g.natDegree + 1)).sup' hne f :=
    fun k hk => Finset.le_sup' f hk
  have h0 : 0 ≤ (Finset.range (g.natDegree + 1)).sup' hne f :=
    (hf0 0).trans (hle 0 (Finset.mem_range.2 (Nat.succ_pos _)))
  refine ⟨(Finset.range (g.natDegree + 1)).sup' hne f, h0, ?_, fun k hk => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hne f
    rw [hk]
    show (if d < k then ‖g.coeff k‖ else 0) < 1
    split_ifs with h1
    · exact h k h1
    · exact zero_lt_one
  · by_cases hkN : k ≤ g.natDegree
    · have := hle k (Finset.mem_range.2 (Nat.lt_succ_of_le hkN))
      have hfk : f k = ‖g.coeff k‖ := if_pos hk
      rwa [hfk] at this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hkN), norm_zero]
      exact h0

theorem inv_approx_iter {L : Subfield K} {g : K[X]} {d : ℕ} (hgL : ∀ k, g.coeff k ∈ L)
    (hg1 : ∀ k, ‖g.coeff k‖ ≤ 1) (hgd : ‖g.coeff d‖ = 1) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : ∀ k, d < k → ‖g.coeff k‖ ≤ θ) (N : ℕ) :
    ∀ (f : K[X]) (B : ℝ), 0 ≤ B → (∀ k, f.coeff k ∈ L) → (∀ k, ‖f.coeff k‖ ≤ B) →
    ∃ h r : K[X], (∀ k, h.coeff k ∈ L) ∧ (∀ k, r.coeff k ∈ L) ∧ (∀ k, d ≤ k → r.coeff k = 0) ∧
      ∀ k, ‖(f - h * g - r).coeff k‖ ≤ θ ^ N * B := by
  obtain ⟨hGm, hGd, hGR⟩ := inv_G_prop hgL hg1 hgd
  have hd0 : g.coeff d ≠ 0 := norm_pos_iff.1 (by rw [hgd]; exact one_pos)
  have hg'' : ∀ n, ‖(g - C (g.coeff d) * inv_G g d).coeff n‖ ≤ θ := fun n => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, inv_G_coeff]
    split_ifs with h
    · rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul, sub_self, norm_zero]; exact hθ0
    · rw [mul_zero, sub_zero]; exact hθ n (not_le.1 h)
  induction N with
  | zero =>
    intro f B hB hfL hfB
    exact ⟨0, 0, fun k => by simp [L.zero_mem], fun k => by simp [L.zero_mem], fun k _ => by simp,
      fun k => by simpa using hfB k⟩
  | succ N ih =>
    intro f B hB hfL hfB
    obtain ⟨q, r, hqL, hqB, hrL, -, hrd, he⟩ := inv_div2 hGm hGR hfL hB hfB
    have hCC : C (g.coeff d)⁻¹ * C (g.coeff d) = (1 : K[X]) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hd0, Polynomial.C_1]
    have hq1L : ∀ k, (C (g.coeff d)⁻¹ * q).coeff k ∈ L := inv_L_mul (inv_L_C (L.inv_mem (hgL d))) hqL
    have hq1B : ∀ k, ‖(C (g.coeff d)⁻¹ * q).coeff k‖ ≤ B := fun k => by
      rw [Polynomial.coeff_C_mul, norm_mul, norm_inv, hgd, inv_one, one_mul]; exact hqB k
    have hf1 : f - C (g.coeff d)⁻¹ * q * g - r =
        -(C (g.coeff d)⁻¹ * q * (g - C (g.coeff d) * inv_G g d)) := by
      rw [he]; linear_combination (-(q * inv_G g d)) * hCC
    have hf1L : ∀ k, (f - C (g.coeff d)⁻¹ * q * g - r).coeff k ∈ L := fun k => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
      exact L.sub_mem (L.sub_mem (hfL k) (inv_L_mul hq1L hgL k)) (hrL k)
    have hf1B : ∀ k, ‖(f - C (g.coeff d)⁻¹ * q * g - r).coeff k‖ ≤ θ * B := fun k => by
      rw [hf1, Polynomial.coeff_neg, norm_neg, mul_comm θ B]
      exact inv_coeff_mul_le hB hθ0 hq1B hg'' k
    obtain ⟨h', r', hh'L, hr'L, hr'd, hb⟩ := ih _ (θ * B) (mul_nonneg hθ0 hB) hf1L hf1B
    refine ⟨C (g.coeff d)⁻¹ * q + h', r + r', fun k => ?_, fun k => ?_, fun k hk => ?_, fun k => ?_⟩
    · rw [Polynomial.coeff_add]; exact L.add_mem (hq1L k) (hh'L k)
    · rw [Polynomial.coeff_add]; exact L.add_mem (hrL k) (hr'L k)
    · rw [Polynomial.coeff_add, hrd k (hGd.le.trans hk), hr'd k hk, add_zero]
    · have e : f - (C (g.coeff d)⁻¹ * q + h') * g - (r + r') =
          f - C (g.coeff d)⁻¹ * q * g - r - h' * g - r' := by ring
      rw [e, pow_succ, mul_assoc (θ ^ N)]
      exact hb k

theorem inv_approx {L : Subfield K} {g f : K[X]} {d : ℕ} (hgL : ∀ k, g.coeff k ∈ L)
    (hg1 : ∀ k, ‖g.coeff k‖ ≤ 1) (hgd : ‖g.coeff d‖ = 1) (hgl : ∀ k, d < k → ‖g.coeff k‖ < 1)
    (hfL : ∀ k, f.coeff k ∈ L) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ k, ‖f.coeff k‖ ≤ B) {η : ℝ}
    (hη : 0 < η) : ∃ h r : K[X], (∀ k, h.coeff k ∈ L) ∧ (∀ k, r.coeff k ∈ L) ∧
      (∀ k, d ≤ k → r.coeff k = 0) ∧ ∀ k, ‖(f - h * g - r).coeff k‖ ≤ η := by
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := inv_theta g d hgl
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < η / (B + 1) by positivity) hθ1
  obtain ⟨h, r, h1, h2, h3, h4⟩ := inv_approx_iter hgL hg1 hgd hθ0 hθ N f B hB hfL hfB
  refine ⟨h, r, h1, h2, h3, fun k => (h4 k).trans ?_⟩
  have : θ ^ N * (B + 1) ≤ η := by
    rw [lt_div_iff₀ (by positivity)] at hN; exact hN.le
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hθ0 N)) this

theorem inv_ev_add (Z : T1 K) (a b : K[X]) : inv_ev Z (a + b) = inv_ev Z a + inv_ev Z b :=
  Polynomial.eval₂_add _ _

theorem inv_ev_sub (Z : T1 K) (a b : K[X]) : inv_ev Z (a - b) = inv_ev Z a - inv_ev Z b :=
  Polynomial.eval₂_sub _

theorem inv_ev_mul (Z : T1 K) (a b : K[X]) : inv_ev Z (a * b) = inv_ev Z a * inv_ev Z b :=
  Polynomial.eval₂_mul _ _

theorem inv_coeff_le_ev {Z : T1 K} {Q : ℕ} (hZ : inv_wd Z Q) (hZ1 : nT Z = 1) (hQ : 1 ≤ Q)
    (g : K[X]) (k : ℕ) : ‖g.coeff k‖ ≤ nT (inv_ev Z g) := by
  by_cases hg : g = 0
  · rw [hg, Polynomial.coeff_zero, norm_zero]; exact tateNorm_nonneg _
  obtain ⟨j, B, hB, hj, hle, hlt⟩ := inv_top g hg
  rw [(inv_ev_wd hZ hZ1 hQ g hB hj hle hlt).2]
  exact hle k

theorem inv_W {L : Subfield K} {Z : T1 K} {Q : ℕ} (hZ : inv_wd Z Q) (hZ1 : nT Z = 1) (hQ : 1 ≤ Q)
    {t : T1 K} {g1 g2 : K[X]} (hg1 : ∀ k, g1.coeff k ∈ L) (hg2 : ∀ k, g2.coeff k ∈ L)
    (hg2n : ∀ k, ‖g2.coeff k‖ ≤ 1) (hg2d : ∃ k, ‖g2.coeff k‖ = 1) {η : ℝ} (hη : 0 < η)
    (ht : nT (t * inv_ev Z g2 - inv_ev Z g1) ≤ η) :
    ∃ h : K[X], (∀ k, h.coeff k ∈ L) ∧ (∀ k, ‖h.coeff k‖ ≤ max (nT t) η) ∧
      nT (t - inv_ev Z h) ≤ η := by
  obtain ⟨k2, hk2⟩ := hg2d
  have hg20 : g2 ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero, norm_zero] at hk2; exact zero_ne_one hk2
  obtain ⟨d, B, hB, hd, hle, hlt⟩ := inv_top g2 hg20
  have hB1 : B = 1 := le_antisymm (hd ▸ hg2n d) (hk2 ▸ hle k2)
  subst hB1
  obtain ⟨hwd2, hn2⟩ := inv_ev_wd hZ hZ1 hQ g2 one_pos hd hle hlt
  have hmax : 0 ≤ max (nT t) η := le_max_of_le_right hη.le
  have hg1B : ∀ k, ‖g1.coeff k‖ ≤ max (nT t) η := fun k => by
    refine (inv_coeff_le_ev hZ hZ1 hQ g1 k).trans ?_
    have e : inv_ev Z g1 = t * inv_ev Z g2 - (t * inv_ev Z g2 - inv_ev Z g1) := by ring
    rw [e]
    refine (tateGaussNorm_sub_le_max _ _).trans (max_le (le_max_of_le_left ?_) (le_max_of_le_right ht))
    rw [tateGaussNorm_mul_eq_mul, hn2, mul_one]
  obtain ⟨h, r, hhL, -, hrd, hb⟩ := inv_approx hg2 hg2n hd hlt hg1 hmax hg1B hη
  have hkey : nT ((t - inv_ev Z h) * inv_ev Z g2 - inv_ev Z r) ≤ η := by
    have e : (t - inv_ev Z h) * inv_ev Z g2 - inv_ev Z r =
        (t * inv_ev Z g2 - inv_ev Z g1) + inv_ev Z (g1 - h * g2 - r) := by
      rw [inv_ev_sub, inv_ev_sub, inv_ev_mul]; ring
    rw [e]
    exact (tateGaussNorm_add_le_max _ _).trans (max_le ht (inv_ev_le hZ1.le _ hη.le hb))
  have hu : nT (t - inv_ev Z h) ≤ η := by
    by_contra hcon
    rw [not_le] at hcon
    set u := t - inv_ev Z h
    have hu0 : u ≠ 0 := fun h0 => by
      rw [h0] at hcon
      have : nT (0 : T1 K) = 0 := by
        have := tateNorm_const (K := K) 0
        rwa [map_zero, norm_zero] at this
      linarith
    obtain ⟨s, hs⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.hasWeierstrassDegree_exists (inv_mem u) (fun h0 => hu0 (Subtype.ext h0))
    have hwu : inv_wd (u * inv_ev Z g2) (s + Q * d) := inv_wd_mul hs hwd2
    have hnu : nT (u * inv_ev Z g2) = nT u := by rw [tateGaussNorm_mul_eq_mul, hn2, mul_one]
    have hlt' : nT (inv_ev Z r - u * inv_ev Z g2) < nT (u * inv_ev Z g2) := by
      rw [hnu, ← tateGaussNorm_neg_eq, neg_sub]
      exact lt_of_le_of_lt hkey hcon
    obtain ⟨hwr, hnr⟩ := inv_wd_perturb hwu hlt'
    have hr0 : r ≠ 0 := fun h0 => by
      have : inv_ev Z r = 0 := by rw [h0, inv_ev, Polynomial.eval₂_zero]
      rw [this, hnu] at hnr
      have h00 : nT (0 : T1 K) = 0 := by
        have := tateNorm_const (K := K) 0
        rwa [map_zero, norm_zero] at this
      linarith
    obtain ⟨j, Br, hBr, hj, hler, hltr⟩ := inv_top r hr0
    have hjd : j < d := by
      by_contra hjd
      rw [hrd j (not_lt.1 hjd), norm_zero] at hj
      linarith
    have := inv_wd_unique hwr (inv_ev_wd hZ hZ1 hQ r hBr hj hler hltr).1
    have : Q * j < Q * d := Nat.mul_lt_mul_of_pos_left hjd (by omega)
    omega
  refine ⟨h, hhL, fun k => (inv_coeff_le_ev hZ hZ1 hQ h k).trans ?_, hu⟩
  have e : inv_ev Z h = t - (t - inv_ev Z h) := by ring
  rw [e]
  exact (tateGaussNorm_sub_le_max _ _).trans (max_le (le_max_left _ _) (le_max_of_le_right hu))

end

end
end AbsoluteGrothendieck.DifferentialModuleFamily
