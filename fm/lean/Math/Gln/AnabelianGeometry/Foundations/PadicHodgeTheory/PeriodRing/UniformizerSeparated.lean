import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

theorem pow_succ_dvd_pow_prime_sub_pow_prime {A : Type} [CommRing A] (l : ℕ) (hl : l.Prime) (π a b : A) (hπ : π ∣ (l : A)) (n : ℕ)
    (h : π ^ (n + 1) ∣ a - b) : π ^ (n + 2) ∣ a ^ l - b ^ l := by
  obtain ⟨d, hd⟩ := h
  have ha : a = b + π ^ (n + 1) * d := by rw [← hd]; ring
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl b (π ^ (n + 1) * d)
  obtain ⟨e, he⟩ := hπ
  have h2 : 2 ≤ l := hl.two_le
  have key : a ^ l - b ^ l = (π ^ (n + 1) * d) ^ l + (l : A) * b * (π ^ (n + 1) * d) * r := by
    rw [ha, hr]; ring
  rw [key]
  refine dvd_add ?_ ?_
  · rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow π (by nlinarith)) _
  · rw [he]; exact ⟨e * b * d * r, by ring⟩

theorem pow_succ_dvd_pow_primePow_sub {A : Type} [CommRing A] (l : ℕ) (hl : l.Prime) (π a b : A) (hπ : π ∣ (l : A))
    (h : π ∣ a - b) : ∀ n : ℕ, π ^ (n + 1) ∣ a ^ l ^ n - b ^ l ^ n := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := pow_succ_dvd_pow_prime_sub_pow_prime l hl π (a ^ l ^ n) (b ^ l ^ n) hπ n ih
    have e1 : a ^ l ^ (n + 1) = (a ^ l ^ n) ^ l := by rw [pow_succ, pow_mul]
    have e2 : b ^ l ^ (n + 1) = (b ^ l ^ n) ^ l := by rw [pow_succ, pow_mul]
    rw [e1, e2]; exact this

theorem padicComplex_norm_prime_lt_one₇ (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ < 1 := by
  have : ‖(l : ℂ_[l])‖ = ‖(l : ℚ_[l])‖ := by
    rw [← PadicComplex.norm_extends']; simp
  rw [this]; exact Padic.norm_p_lt_one

section S
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem periodRing_norm_coe_le_one (a : D.A) : ‖(a : R)‖ ≤ 1 := by
  have := (D.idl a 0).2 (by simp)
  simpa using this

theorem norm_scalar_mul_periodRing (c : k.1) (y : R) : ‖D.al c * y‖ = ‖(c : ℂ_[l])‖ * ‖y‖ := (D.nr y).1 c

theorem norm_uniformizer_pos_and_lt_one (D : BmaxPeriodRing O sh k ϖ q R) : 0 < ‖(ϖ : ℂ_[l])‖ ∧ ‖(ϖ : ℂ_[l])‖ < 1 := by
  refine ⟨norm_pos_iff.2 ?_, D.uf.1.2.1⟩
  have h := D.uf.1.1
  intro h0; apply h; exact Subtype.ext h0

def PeriodRingUniformizer : D.A := ⟨D.al ϖ, (D.cst ϖ (norm_uniformizer_pos_and_lt_one D).2.le).fst⟩

theorem periodRingUniformizer_dvd_prime : PeriodRingUniformizer D ∣ (l : D.A) := by
  have hl : ((l : k.1) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  have hlk : ‖((l : k.1) : ℂ_[l])‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
    rw [hl]
    exact (D.uf.1.2.2.2 _ (by rw [← hl]; exact ((l : k.1)).2)).1 (padicComplex_norm_prime_lt_one₇ l)
  have hv := norm_uniformizer_pos_and_lt_one D
  have hϖ : ϖ ≠ 0 := D.uf.1.1
  set c : k.1 := (l : k.1) / ϖ with hc
  have hcn : ‖(c : ℂ_[l])‖ ≤ 1 := by
    rw [hc]
    have : (((l : k.1) / ϖ : k.1) : ℂ_[l]) = ((l : k.1) : ℂ_[l]) / (ϖ : ℂ_[l]) := by simp
    rw [this, norm_div, div_le_one hv.1]; exact hlk
  obtain ⟨hcA, -⟩ := D.cst c hcn
  refine ⟨⟨D.al c, hcA⟩, Subtype.ext ?_⟩
  simp only [PeriodRingUniformizer, Subring.coe_mul, Subring.coe_natCast]
  rw [← map_mul, hc, mul_div_cancel₀ _ hϖ]; simp

theorem periodRingUniformizer_dvd_of_pr_eq_zero (a : D.A) (h : D.pr a = 0) : PeriodRingUniformizer D ∣ a := by
  obtain ⟨b, hb, e⟩ := (D.str.2.1 a).1 h
  exact ⟨⟨b, hb⟩, Subtype.ext (by simpa [PeriodRingUniformizer] using e)⟩

theorem norm_uniformizer_pow_mul (m : ℕ) (w : R) : ‖D.al ϖ ^ m * w‖ = ‖(ϖ : ℂ_[l])‖ ^ m * ‖w‖ := by
  rw [← map_pow, norm_scalar_mul_periodRing]; simp

theorem eq_zero_of_forall_periodRingUniformizer_pow_dvd (z : D.A) (h : ∀ m : ℕ, PeriodRingUniformizer D ^ m ∣ z) : z = 0 := by
  have hv := norm_uniformizer_pos_and_lt_one D
  have hb : ∀ m : ℕ, ‖(z : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
    intro m
    obtain ⟨w, hw⟩ := h m
    have : (z : R) = D.al ϖ ^ m * (w : R) := by rw [hw]; simp [PeriodRingUniformizer]
    rw [this, norm_uniformizer_pow_mul]
    exact mul_le_of_le_one_right (pow_nonneg hv.1.le _) (periodRing_norm_coe_le_one D w)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hv.1.le hv.2
  have h0 : ‖(z : R)‖ ≤ 0 := ge_of_tendsto' ht hb
  exact Subtype.ext (by simpa using h0)

end S
end PadicSections.G.HilbertFormsHodgeTate
