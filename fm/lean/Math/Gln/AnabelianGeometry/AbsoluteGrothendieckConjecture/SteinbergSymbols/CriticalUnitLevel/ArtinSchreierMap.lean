import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CriticalUnitLevel.NewtonRoot
import Gln.ForMathlib.Compatibility.MemLp
namespace AbsoluteGrothendieck.LocalSteinbergForms.FilB
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]

def artinSchreierLift (p : ℕ) (ζ t : K) : K := ((1 + (ζ - 1) * t) ^ p - 1) / (ζ - 1) ^ p

variable {ρ : ℝ} {e : ℕ} {ζ : K}

theorem zeta_sub_one_ne_zero_of_base (B : Base p K ρ e ζ) : ζ - 1 ≠ 0 := by
  intro h; have := B.zeta; rw [h, norm_zero] at this; exact (pow_pos B.pos e).ne' this.symm

theorem one_add_mul_pow_eq_artinSchreierLift (B : Base p K ρ e ζ) (t : K) : (1 + (ζ - 1) * t) ^ p = 1 + (ζ - 1) ^ p * artinSchreierLift p ζ t := by
  rw [artinSchreierLift, mul_div_cancel₀ _ (pow_ne_zero _ (zeta_sub_one_ne_zero_of_base B))]; ring

theorem f_prod (B : Base p K ρ e ζ) (t : K) :
    artinSchreierLift p ζ t = ∏ i ∈ Finset.range p, (t - (ζ ^ i - 1) / (ζ - 1)) := by
  have hl := zeta_sub_one_ne_zero_of_base B
  have h := pow_sub_one_eq_prod_sub_primitiveRoot_pow B.prim (1 + (ζ - 1) * t)
  have h2 : ∀ i ∈ Finset.range p, 1 + (ζ - 1) * t - ζ ^ i = (ζ - 1) * (t - (ζ ^ i - 1) / (ζ - 1)) := by
    intro i _; field_simp; ring
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h
  rw [artinSchreierLift, h, mul_div_cancel_left₀ _ (pow_ne_zero _ hl)]

theorem norm_pow_sub_one_div_sub_one_le_one (B : Base p K ρ e ζ) (i : ℕ) : ‖(ζ ^ i - 1) / (ζ - 1)‖ ≤ 1 := by
  have hl : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (zeta_sub_one_ne_zero_of_base B)
  rw [norm_div, div_le_one hl]; exact norm_pow_sub_one_le_norm_sub_one₂ (norm_primitiveRoot_prime_eq_one B.prim).le i

theorem norm_sub_pow_sub_one_div_le_one (B : Base p K ρ e ζ) {t : K} (ht : ‖t‖ ≤ 1) (i : ℕ) :
    ‖t - (ζ ^ i - 1) / (ζ - 1)‖ ≤ 1 :=
  (SteinbergSymbolBasics.norm_sub_le _ _).trans (max_le ht (norm_pow_sub_one_div_sub_one_le_one B i))

theorem norm_artinSchreierLift_le_one (B : Base p K ρ e ζ) {t : K} (ht : ‖t‖ ≤ 1) : ‖artinSchreierLift p ζ t‖ ≤ 1 := by
  rw [f_prod B, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_sub_pow_sub_one_div_le_one B ht i)

theorem norm_artinSchreierLift_lt_one (B : Base p K ρ e ζ) {d : K} (hd : ‖d‖ < 1) : ‖artinSchreierLift p ζ d‖ < 1 := by
  rw [f_prod B, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_range.2 hp.out.pos), norm_mul]
  simp only [pow_zero, sub_self, zero_div, sub_zero]
  calc ‖d‖ * ‖∏ i ∈ Finset.range p \ {0}, (d - (ζ ^ i - 1) / (ζ - 1))‖ ≤ ‖d‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_sub_pow_sub_one_div_le_one B hd.le i)
    _ < 1 := by rw [mul_one]; exact hd

theorem exists_root_near_of_norm_artinSchreierLift_lt_one (B : Base p K ρ e ζ) {t : K} (ht : ‖t‖ ≤ 1) (h : ‖artinSchreierLift p ζ t‖ < 1) :
    ∃ i < p, ‖t - (ζ ^ i - 1) / (ζ - 1)‖ < 1 := by
  by_contra hno
  push Not at hno
  have : ‖artinSchreierLift p ζ t‖ = 1 := by
    rw [f_prod B, norm_prod]
    exact Finset.prod_eq_one (fun i hi => le_antisymm (norm_sub_pow_sub_one_div_le_one B ht i) (hno i (Finset.mem_range.1 hi)))
  linarith

theorem artinSchreierLift_one (B : Base p K ρ e ζ) : artinSchreierLift p ζ 1 = 0 := by
  simp [artinSchreierLift, B.prim.pow_eq_one]

theorem artinSchreierLift_zero : artinSchreierLift p ζ 0 = 0 := by simp [artinSchreierLift]

end
end AbsoluteGrothendieck.LocalSteinbergForms.FilB
