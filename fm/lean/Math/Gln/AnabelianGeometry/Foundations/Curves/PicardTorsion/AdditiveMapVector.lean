import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap

noncomputable section
open Classical

namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B

variable {l : ℕ} [hl : Fact l.Prime]

theorem one_lt_prime_real₂ : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt

theorem padic_norm_prime_pow₂ (r : ℕ) : ‖((l : ℚ_[l]) ^ r)‖ = ((l : ℝ) ^ r)⁻¹ := by
  rw [norm_pow, Padic.norm_p, inv_pow]

theorem padic_norm_add_le_max (a b : ℚ_[l]) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := Padic.nonarchimedean a b

theorem exists_pow_mul_norm_le_one (c : ℚ_[l]) : ∃ r : ℕ, ‖(l : ℚ_[l]) ^ r * c‖ ≤ 1 := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt ‖c‖ (one_lt_prime_real₂ (l := l))
  refine ⟨r, ?_⟩
  rw [norm_mul, padic_norm_prime_pow₂]
  have h0 : (0:ℝ) < (l:ℝ)^r := pow_pos (by linarith [one_lt_prime_real₂ (l := l)]) r
  rw [inv_mul_le_iff₀ h0]; linarith

theorem exists_nat_norm_sub_le_inv_pow (a : ℚ_[l]) (ha : ‖a‖ ≤ 1) (r : ℕ) :
    ∃ n : ℕ, ‖a - n‖ ≤ ((l:ℝ)^r)⁻¹ := by
  let x : ℤ_[l] := ⟨a, ha⟩
  refine ⟨PadicInt.appr x r, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (x - ((PadicInt.appr x r : ℕ) : ℤ_[l])) r).2
    (PadicInt.appr_spec r x)
  have e : ‖x - ((PadicInt.appr x r : ℕ) : ℤ_[l])‖ = ‖a - (PadicInt.appr x r : ℚ_[l])‖ := by
    rw [PadicInt.norm_def]; push_cast; rfl
  rw [← e]; convert h using 1; rw [zpow_neg, zpow_natCast]


theorem inv_pow_ne (r : ℕ) : ((l : ℚ_[l]) ^ r) ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast hl.out.ne_zero)

theorem exists_vector_of_addHom_killing_padicInt {k F : Type} [Field k] [Field F] [Algebra k F] (T : PicardTorsionBasis l k F)
    (ψ : ℚ_[l] →+ Pic k F) (hψ : ∀ c : ℚ_[l], ‖c‖ ≤ 1 → ψ c = 0) :
    ∃ m : Fin T.w → ℚ_[l], (∀ i, ‖m i‖ ≤ 1) ∧ ∀ c, ψ c = T.b (c • m) := by
  have htor : ∀ r : ℕ, l ^ r • ψ (((l : ℚ_[l]) ^ r)⁻¹) = 0 := by
    intro r
    rw [← map_nsmul, nsmul_eq_mul]; push_cast
    rw [mul_inv_cancel₀ (inv_pow_ne r)]; exact hψ 1 (by simp)
  have hex : ∀ r : ℕ, ∃ u, T.b u = ψ (((l : ℚ_[l]) ^ r)⁻¹) := fun r => T.rng _ r (htor r)
  choose u hu using hex
  set m : ℕ → Fin T.w → ℚ_[l] := fun r => ((l : ℚ_[l]) ^ r) • u r with hmdef
  have hm_nsmul : ∀ r, m r = (l ^ r) • u r := by
    intro r; ext i; simp [hmdef, nsmul_eq_mul]
  have hm1 : ∀ r i, ‖m r i‖ ≤ 1 := by
    intro r
    apply (T.ker (m r)).1
    rw [hm_nsmul, map_nsmul, hu]; exact htor r
  have hcomp : ∀ r i, ‖(l : ℚ_[l]) * u (r + 1) i - u r i‖ ≤ 1 := by
    intro r
    have : T.b (l • u (r + 1) - u r) = 0 := by
      rw [map_sub, map_nsmul, hu, hu, ← map_nsmul, ← map_sub, nsmul_eq_mul]
      convert map_zero ψ using 2
      have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
      field_simp
      ring
    intro i
    have h := (T.ker _).1 this i
    simpa [nsmul_eq_mul] using h
  have hstep : ∀ r i, ‖m (r + 1) i - m r i‖ ≤ ((l : ℝ) ^ r)⁻¹ := by
    intro r i
    have e : m (r + 1) i - m r i = (l : ℚ_[l]) ^ r * ((l : ℚ_[l]) * u (r + 1) i - u r i) := by
      simp only [hmdef, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, norm_mul, padic_norm_prime_pow₂]
    have h0 : (0:ℝ) ≤ ((l:ℝ)^r)⁻¹ := by positivity
    calc ((l:ℝ)^r)⁻¹ * ‖(l : ℚ_[l]) * u (r + 1) i - u r i‖ ≤ ((l:ℝ)^r)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hcomp r i) h0
      _ = _ := mul_one _
  have hlim : ∀ i, ∃ a : ℚ_[l], ∀ r, ‖a - m r i‖ ≤ ((l:ℝ)^r)⁻¹ := by
    intro i
    have hlinv : (1:ℝ)/l < 1 := by
      rw [div_lt_one (by linarith [one_lt_prime_real₂ (l:=l)])]; exact one_lt_prime_real₂
    have hd : ∀ n, dist (m n i) (m (n+1) i) ≤ 1 * (1/(l:ℝ))^n := by
      intro n; rw [dist_eq_norm, norm_sub_rev, one_mul, one_div, inv_pow]; exact hstep n i
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hlinv hd)
    have hb : ∀ r n, r ≤ n → ‖m n i - m r i‖ ≤ ((l:ℝ)^r)⁻¹ := by
      intro r n hrn
      induction n, hrn using Nat.le_induction with
      | base => simp
      | succ n hrn ih =>
        have e : m (n+1) i - m r i = (m (n+1) i - m n i) + (m n i - m r i) := by ring
        rw [e]
        refine (padic_norm_add_le_max _ _).trans (max_le ((hstep n i).trans ?_) ih)
        exact inv_anti₀ (pow_pos (by linarith [one_lt_prime_real₂ (l := l)]) r) (pow_le_pow_right₀ (one_lt_prime_real₂ (l:=l)).le hrn)
    refine ⟨a, fun r => ?_⟩
    have := Metric.isClosed_closedBall.mem_of_tendsto ha (Filter.eventually_atTop.2 ⟨r, fun n hn =>
      (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hb r n hn))⟩)
    rw [Metric.mem_closedBall, dist_eq_norm] at this; exact this
  choose a ha using hlim
  have ha1 : ∀ i, ‖a i‖ ≤ 1 := by
    intro i
    have e : a i = (a i - m 0 i) + m 0 i := by ring
    rw [e]; refine (padic_norm_add_le_max _ _).trans (max_le ?_ (hm1 0 i))
    simpa using ha i 0
  refine ⟨a, ha1, fun c => ?_⟩
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  obtain ⟨r, hr⟩ := exists_pow_mul_norm_le_one c
  obtain ⟨n, hn⟩ := exists_nat_norm_sub_le_inv_pow _ hr r
  have hsplit : c = n • ((l : ℚ_[l]) ^ r)⁻¹ + ((l:ℚ_[l])^r * c - n) * ((l : ℚ_[l]) ^ r)⁻¹ := by
    rw [nsmul_eq_mul]; field_simp; ring
  have h0 : (0:ℝ) < (l:ℝ)^r := pow_pos (by linarith [one_lt_prime_real₂ (l := l)]) r
  have hrest : ‖((l:ℚ_[l])^r * c - n) * ((l : ℚ_[l]) ^ r)⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, padic_norm_prime_pow₂, inv_inv]
    calc _ ≤ ((l:ℝ)^r)⁻¹ * (l:ℝ)^r := mul_le_mul_of_nonneg_right hn h0.le
      _ = 1 := inv_mul_cancel₀ h0.ne'
  have hψc : ψ c = n • T.b (u r) := by
    conv_lhs => rw [hsplit]
    rw [map_add, hψ _ hrest, add_zero, map_nsmul, hu]
  rw [hψc, ← map_nsmul, ← sub_eq_zero, ← map_sub]
  apply (T.ker _).2
  intro i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [nsmul_eq_mul]
  have hu' : u r i = ((l:ℚ_[l])^r)⁻¹ * m r i := by
    simp only [hmdef, Pi.smul_apply, smul_eq_mul]; field_simp
  rw [hu']
  have e : (n:ℚ_[l]) * (((l:ℚ_[l])^r)⁻¹ * m r i) - c * a i =
      -(((l:ℚ_[l])^r * c - n) * ((l : ℚ_[l]) ^ r)⁻¹ * a i) +
        -((n:ℚ_[l]) * ((l:ℚ_[l])^r)⁻¹ * (a i - m r i)) := by
    field_simp; ring
  rw [e]
  refine (padic_norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_neg, norm_mul]; exact mul_le_one₀ hrest (norm_nonneg _) (ha1 i)
  · rw [norm_neg, norm_mul, norm_mul, norm_inv, padic_norm_prime_pow₂, inv_inv]
    have hn1 : ‖(n:ℚ_[l])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := l) (n:ℤ)
    calc ‖(n:ℚ_[l])‖ * (l:ℝ)^r * ‖a i - m r i‖ ≤ 1 * (l:ℝ)^r * ((l:ℝ)^r)⁻¹ := by
          gcongr
          exact ha i r
      _ = 1 := by field_simp

end PadicSections.G.ArtinSchreierPicard
