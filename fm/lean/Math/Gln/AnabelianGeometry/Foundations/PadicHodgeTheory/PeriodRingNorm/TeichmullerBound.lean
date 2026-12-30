import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingNorm.TiltComplete
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
section P1Cl1
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem integralSubringIsClosed_alN (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (N : ℕ) (v : R) :
    ‖D.al ϖ ^ N * v‖ = ‖(ϖ : ℂ_[l])‖ ^ N * ‖v‖ := by
  rw [← map_pow, (D.nr v).1]; simp [norm_pow]

theorem integralSubringIsClosed_I1 (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (a : D.A)
    (h : a ∈ Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖}) : ‖sh (D.pr a)‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy =>
    have e : ((D.pr (x + y) : O) : B) = (D.pr x : B) + (D.pr y : B) := by rw [map_add]; rfl
    rw [e]
    exact (norm_sharp_add_le_max_of_mem D _ _ (D.pr x).2 (D.pr y).2).trans (max_le hx hy)
  | smul c x _ hx =>
    have e : ((D.pr (c • x) : O) : B) = (D.pr c : B) * (D.pr x : B) := by rw [smul_eq_mul, map_mul]; rfl
    rw [e, map_mul, norm_mul]
    calc ‖sh (D.pr c : B)‖ * ‖sh (D.pr x : B)‖ ≤ 1 * ‖(ϖ : ℂ_[l])‖ := by
          gcongr; exact norm_sharp_le_one_of_integral D _
      _ = _ := one_mul _

theorem norm_sh_le_pow_of_mem_span_pow (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (K : ℕ) : ∀ a : D.A,
    a ∈ Ideal.span {b : D.A | ‖sh (D.pr b)‖ ≤ ‖(ϖ : ℂ_[l])‖} ^ K → ‖sh (D.pr a)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ K := by
  induction K with
  | zero => intro a _; simpa using norm_sharp_le_one_of_integral D (D.pr a)
  | succ K ih =>
    intro a h
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro x hx y hy
      have e : ((D.pr (x * y) : O) : B) = (D.pr x : B) * (D.pr y : B) := by rw [map_mul]; rfl
      rw [e, map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih x hx) (integralSubringIsClosed_I1 D y hy) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    · intro x y hx hy
      have e : ((D.pr (x + y) : O) : B) = (D.pr x : B) + (D.pr y : B) := by rw [map_add]; rfl
      rw [e]
      exact (norm_sharp_add_le_max_of_mem D _ _ (D.pr x).2 (D.pr y).2).trans (max_le hx hy)

theorem integralSubringIsClosed_teS (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (γ : O) (s : ℕ)
    (h : ‖sh γ‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (l ^ s)) : ‖((te γ : D.A) : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ (l ^ s) := by
  have hl : l.Prime := Fact.out
  have hw0 : 0 < ‖(ϖ : ℂ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast D.uf.1.1)
  obtain ⟨d, hd⟩ := exists_prime_pow_root_tiltIntegers D γ s
  have hd' : ‖sh d‖ ≤ ‖(ϖ : ℂ_[l])‖ := by
    have e : ‖sh γ‖ = ‖sh d‖ ^ (l ^ s) := by rw [← hd]; simp [map_pow, norm_pow]
    rw [e] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hw0.le (pow_ne_zero _ hl.ne_zero)).1 h
  have e : ((te γ : D.A) : R) = ((te d : D.A) : R) ^ (l ^ s) := by rw [← hd, map_pow]; simp
  rw [e]
  calc _ ≤ ‖((te d : D.A) : R)‖ ^ (l ^ s) := norm_pow_le' _ (pow_pos hl.pos s)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (norm_teichmuller_le_of_norm_sharp_le D te θ hB d hd') _
end P1Cl1
end PadicSections.G.LocalCurveModels
