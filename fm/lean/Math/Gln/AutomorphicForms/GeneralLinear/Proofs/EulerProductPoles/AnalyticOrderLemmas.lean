import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open Filter Complex Set Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductPoleOrder₃

theorem ordNat_zero {f : ℂ → ℂ} {s₀ : ℂ} (h : f s₀ ≠ 0) : analyticOrderNatAt f s₀ = 0 := by
  simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (Or.inr h)]

theorem ord_prod {ι : Type*} (l : Multiset ι) (f : ι → ℂ → ℂ) (s₀ : ℂ)
    (h : ∀ i ∈ l, AnalyticAt ℂ (f i) s₀ ∧ analyticOrderAt (f i) s₀ ≠ ⊤) :
    AnalyticAt ℂ (fun s => (l.map fun i => f i s).prod) s₀ ∧
      analyticOrderAt (fun s => (l.map fun i => f i s).prod) s₀ ≠ ⊤ ∧
      analyticOrderNatAt (fun s => (l.map fun i => f i s).prod) s₀ = (l.map fun i => analyticOrderNatAt (f i) s₀).sum := by
  induction l using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero]
    have h0 : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) s₀ = 0 := analyticOrderAt_eq_zero.2 (Or.inr one_ne_zero)
    exact ⟨analyticAt_const, by rw [h0]; exact ENat.zero_ne_top, by simp [analyticOrderNatAt, h0]⟩
  | cons a l ih =>
    have ha := h a (by simp)
    obtain ⟨h1, h2, h3⟩ := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have e : (fun s => f a s * (l.map fun i => f i s).prod) = f a * (fun s => (l.map fun i => f i s).prod) := rfl
    rw [e]
    refine ⟨ha.1.mul h1, ?_, ?_⟩
    · rw [analyticOrderAt_mul ha.1 h1]; exact WithTop.add_ne_top.2 ⟨ha.2, h2⟩
    · rw [analyticOrderNatAt_mul ha.1 h1 ha.2 h2, h3]

theorem mono_ord (c s₀ : ℂ) (k : ℕ) : AnalyticAt ℂ (fun s => (s - c) ^ k) s₀ ∧
    analyticOrderAt (fun s => (s - c) ^ k) s₀ ≠ ⊤ ∧
    analyticOrderNatAt (fun s => (s - c) ^ k) s₀ = if s₀ = c then k else 0 := by
  refine ⟨by fun_prop, ?_⟩
  by_cases h : s₀ = c
  · subst h
    have e : (fun s => (s - s₀) ^ k) = (· - s₀) ^ k := rfl
    rw [e, analyticOrderAt_centeredMonomial, if_pos rfl]
    refine ⟨ENat.natCast_ne_top k, ?_⟩
    simp [analyticOrderNatAt]
  · have h1 : (s₀ - c) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h)
    have h2 : analyticOrderAt (fun s => (s - c) ^ k) s₀ = 0 := analyticOrderAt_eq_zero.2 (Or.inr h1)
    rw [if_neg h, h2]
    exact ⟨ENat.zero_ne_top, ordNat_zero (f := fun s => (s - c) ^ k) h1⟩

theorem ord_shift (f : ℂ → ℂ) (c s₀ : ℂ) :
    analyticOrderAt (fun s => f (s - c)) s₀ = analyticOrderAt f (s₀ - c) := by
  have hg : AnalyticAt ℂ (fun s : ℂ => s - c) s₀ := by fun_prop
  have hd : deriv (fun s : ℂ => s - c) s₀ ≠ 0 := by simp
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := f) hg hd

theorem ne_top_half {H : ℂ → ℂ} {t : ℝ} (hH : DifferentiableOn ℂ H {s | t < s.re}) (p : ℂ) (hp : t < p.re)
    (hne : H p ≠ 0) : ∀ y : ℂ, t < y.re → AnalyticAt ℂ H y ∧ analyticOrderAt H y ≠ ⊤ := by
  have ho : IsOpen {s : ℂ | t < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have han : AnalyticOnNhd ℂ H {s | t < s.re} := hH.analyticOnNhd ho
  intro y hy
  refine ⟨han y hy, ?_⟩
  refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected han (convex_halfSpace_re_gt t).isPreconnected
    (x := p) hp hy ?_
  rw [analyticOrderAt_eq_zero.2 (Or.inr hne)]
  exact ENat.zero_ne_top

theorem eqc (w y v : ℝ) : ((1 : ℂ) + (w : ℂ) = 1 + (y : ℂ) + (v : ℂ) * I) ↔ (w - y = 0 ∧ v = 0) := by
  rw [Complex.ext_iff]
  simp
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

end GeneralLinearForms.Proofs₂.EulerProductPoleOrder₃
