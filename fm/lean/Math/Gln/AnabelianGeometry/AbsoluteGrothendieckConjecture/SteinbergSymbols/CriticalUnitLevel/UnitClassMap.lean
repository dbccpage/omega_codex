import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CriticalUnitLevel.Additivity
import Gln.ForMathlib.Compatibility.MemLp
namespace AbsoluteGrothendieck.LocalSteinbergForms.FilB
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
variable {ρ : ℝ} {e : ℕ} {ζ : K}

def criticalUnitClass (p : ℕ) (ζ y : K) : UnitsModPowers K p := cl p (1 + (ζ - 1) ^ p * y)

theorem unit_condition_succ_critical_level (B : Base p K ρ e ζ) : SteinbergSymbolBasics.LC K p (ρ ^ (p * e + 1)) :=
  ⟨pow_pos B.pos _, pow_lt_one₀ B.pos.le B.lt (by omega), fun x h => by
    obtain ⟨s, hs, -⟩ := exists_pow_prime_eq_one_sub_near_one B 1 x le_rfl h
    rw [← hs, SteinbergSymbolBasics.cl_pow_self]⟩

theorem norm_sub_one_pow_mul_lt_one (B : Base p K ρ e ζ) {y : K} (hy : ‖y‖ ≤ 1) : ‖(ζ - 1) ^ p * y‖ < 1 := by
  have hp1 : 1 < p := hp.out.one_lt
  rw [norm_mul, norm_zeta_sub_one_pow_prime B]
  have h1 : ρ ^ (p * e) < 1 := pow_lt_one₀ B.pos.le B.lt (by have := B.e_pos; positivity)
  calc ρ ^ (p * e) * ‖y‖ ≤ ρ ^ (p * e) * 1 := mul_le_mul_of_nonneg_left hy (pow_pos B.pos _).le
    _ < 1 := by rw [mul_one]; exact h1

theorem criticalUnitClass_add (B : Base p K ρ e ζ) {y y' : K} (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1) :
    criticalUnitClass p ζ (y + y') = criticalUnitClass p ζ y + criticalUnitClass p ζ y' := by
  set L := (ζ - 1) ^ p
  have hX := one_add_ne_zero_of_norm_lt_one (norm_sub_one_pow_mul_lt_one B hy)
  have hY := one_add_ne_zero_of_norm_lt_one (norm_sub_one_pow_mul_lt_one B hy')
  have hyy : ‖y + y'‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hy')
  have hW := one_add_ne_zero_of_norm_lt_one (norm_sub_one_pow_mul_lt_one B hyy)
  have hWn := norm_one_add_eq_one_of_norm_lt_one (norm_sub_one_pow_mul_lt_one B hyy)
  have hd : ‖(1 + L * y) * (1 + L * y') - (1 + L * (y + y'))‖ ≤ ρ ^ (p * e + 1) * ‖1 + L * (y + y')‖ := by
    rw [hWn, mul_one, show (1 + L * y) * (1 + L * y') - (1 + L * (y + y')) = L * L * (y * y') by ring,
      norm_mul, norm_mul, norm_mul, norm_zeta_sub_one_pow_prime B]
    have h1 : ‖y‖ * ‖y'‖ ≤ 1 := mul_le_one₀ hy (norm_nonneg _) hy'
    have h2 : ρ ^ (p * e) ≤ ρ := by
      have := pow_le_pow_of_le_one B.pos.le B.lt.le (show 1 ≤ p * e by have := B.e_pos; have := hp.out.one_lt; nlinarith)
      simpa using this
    have h3 : 0 < ρ ^ (p * e) := pow_pos B.pos _
    calc ρ ^ (p * e) * ρ ^ (p * e) * (‖y‖ * ‖y'‖) ≤ ρ ^ (p * e) * ρ ^ (p * e) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ρ ^ (p * e) * ρ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 h3.le
      _ = ρ ^ (p * e + 1) := by rw [pow_succ]
  obtain ⟨-, hc⟩ := SteinbergSymbolBasics.cl_near (unit_condition_succ_critical_level B) hW hd
  simp only [criticalUnitClass]
  rw [← hc, SteinbergSymbolBasics.cl_mul hX hY]

theorem phi_small (B : Base p K ρ e ζ) {d : K} (hd : ‖d‖ < 1) : criticalUnitClass p ζ d = 0 := by
  have h1 : ‖d‖ ≤ ρ ^ (0 + 1) := SteinbergSymbolBasics.norm_le_of_lt_nat B (n := 0) (by simpa using hd)
  have h2 : ‖(1 + (ζ - 1) ^ p * d) - 1‖ ≤ ρ ^ (p * e + 1) * ‖(1 : K)‖ := by
    rw [add_sub_cancel_left, norm_one, mul_one, norm_mul, norm_zeta_sub_one_pow_prime B, pow_succ]
    simp only [zero_add, pow_one] at h1
    exact mul_le_mul_of_nonneg_left h1 (pow_pos B.pos _).le
  obtain ⟨-, hc⟩ := SteinbergSymbolBasics.cl_near (unit_condition_succ_critical_level B) one_ne_zero h2
  rw [criticalUnitClass, hc, SteinbergSymbolBasics.cl_one]

theorem criticalUnitClass_artinSchreierLift (B : Base p K ρ e ζ) (t : K) : criticalUnitClass p ζ (artinSchreierLift p ζ t) = 0 := by
  rw [criticalUnitClass, ← one_add_mul_pow_eq_artinSchreierLift B, SteinbergSymbolBasics.cl_pow_self]

theorem exists_artinSchreierLift_eq_of_criticalUnitClass_eq_zero (B : Base p K ρ e ζ) {y : K} (hy : ‖y‖ ≤ 1) (h : criticalUnitClass p ζ y = 0) :
    ∃ t : K, ‖t‖ ≤ 1 ∧ artinSchreierLift p ζ t = y := by
  have hp1 : 1 < p := hp.out.one_lt
  have hW := one_add_ne_zero_of_norm_lt_one (norm_sub_one_pow_mul_lt_one B hy)
  obtain ⟨s, hs⟩ := (SteinbergSymbolBasics.cl_eq_zero_iff hW).1 h
  have hpr := pow_sub_one_eq_prod_sub_primitiveRoot_pow B.prim s
  have hsm : ‖s ^ p - 1‖ ≤ ρ ^ (p * e) := by
    rw [hs, add_sub_cancel_left, norm_mul, norm_zeta_sub_one_pow_prime B]
    exact (mul_le_mul_of_nonneg_left hy (pow_pos B.pos _).le).trans (mul_one _).le
  obtain ⟨i, hi, hsi⟩ : ∃ i < p, ‖s - ζ ^ i‖ ≤ ρ ^ e := by
    by_contra hno
    push Not at hno
    have hlt : ∏ i ∈ Finset.range p, ρ ^ e < ∏ i ∈ Finset.range p, ‖s - ζ ^ i‖ :=
      Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => pow_pos B.pos e)
        (fun i hi => hno i (Finset.mem_range.1 hi)) ⟨0, Finset.mem_range.2 hp.out.pos⟩
    rw [Finset.prod_const, Finset.card_range, ← norm_prod, ← hpr, ← pow_mul, mul_comm] at hlt
    linarith
  have hz1 : ‖ζ ^ (p - i)‖ = 1 := by rw [norm_pow, norm_primitiveRoot_prime_eq_one B.prim, one_pow]
  set s' := s * ζ ^ (p - i)
  have hs'p : s' ^ p = s ^ p := by
    rw [mul_pow, ← pow_mul, mul_comm (p - i) p, pow_mul, B.prim.pow_eq_one, one_pow, mul_one]
  have hs'1 : s' - 1 = (s - ζ ^ i) * ζ ^ (p - i) := by
    rw [sub_mul, ← pow_add, Nat.add_sub_cancel' hi.le, B.prim.pow_eq_one]
  have hl := zeta_sub_one_ne_zero_of_base B
  have hln : 0 < ‖ζ - 1‖ := norm_pos_iff.2 hl
  refine ⟨(s' - 1) / (ζ - 1), ?_, ?_⟩
  · rw [norm_div, div_le_one hln, hs'1, norm_mul, hz1, mul_one, B.zeta]; exact hsi
  · rw [artinSchreierLift, mul_div_cancel₀ _ hl, add_sub_cancel, hs'p, hs, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hl)]

end
end AbsoluteGrothendieck.LocalSteinbergForms.FilB
