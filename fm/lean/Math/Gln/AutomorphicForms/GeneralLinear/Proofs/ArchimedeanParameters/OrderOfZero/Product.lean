import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Poles

open Filter Complex
open scoped Topology

namespace GeneralLinearForms.Proofs₂.OrderOfZeroProduct
open GeneralLinearForms.ArchimedeanParameters

theorem ord_prod {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ) (hf : ∀ i, Differentiable ℂ (f i)) :
    analyticOrderAt (fun s => ∏ i ∈ t, f i s) z = ∑ i ∈ t, analyticOrderAt (f i) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact (analyticAt_const.analyticOrderAt_eq_zero).2 one_ne_zero
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [← ih]
    exact analyticOrderAt_mul ((hf a).analyticAt z) ((Differentiable.fun_finset_prod fun i _ => hf i).analyticAt z)

theorem main : ProductPoleOrderOfVanishing := by
  intro ι _ Z p H H₀ s₁ σ hs₁ hP hH hH₀ h
  classical
  choose σi D E hD hE hZ hne hle using hP
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hDD : Differentiable ℂ fun s => ∏ i, D i s := Differentiable.fun_finset_prod fun i _ => hD i
  have hEE : Differentiable ℂ fun s => ∏ i, E i s := Differentiable.fun_finset_prod fun i _ => hE i
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 0 < B ∧ σ < B ∧ ∀ i, σi i < B := by
    refine ⟨|σ| + ∑ i, |σi i| + 1, ?_, ?_, fun i => ?_⟩
    · have : 0 ≤ ∑ i, |σi i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have := abs_nonneg σ; linarith
    · have : 0 ≤ ∑ i, |σi i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have := le_abs_self σ; linarith
    · have h1 : |σi i| ≤ ∑ i, |σi i| := Finset.single_le_sum (f := fun i => |σi i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
      have := le_abs_self (σi i); have := abs_nonneg σ; linarith
  let G : ℂ → ℂ := fun s => H s * (∏ i, D i s) - (∏ i, E i s) * H₀ s
  have hG : DifferentiableOn ℂ G U := (hH.mul hDD.differentiableOn).sub (hEE.differentiableOn.mul hH₀)
  have hF : DifferentiableOn ℂ (fun s => G s * ∏ i, E i s) U := hG.mul hEE.differentiableOn
  have hz : Set.EqOn (fun s => G s * ∏ i, E i s) 0 U := by
    refine (hF.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc (z₀ := ((B + 1 : ℝ) : ℂ)) ?_ ?_
    · show 0 < (((B + 1 : ℝ) : ℂ)).re
      rw [Complex.ofReal_re]; linarith [hB.1]
    · have ho : IsOpen {s : ℂ | B < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have hm : ((B + 1 : ℝ) : ℂ) ∈ {s : ℂ | B < s.re} := by
        show B < (((B + 1 : ℝ) : ℂ)).re
        rw [Complex.ofReal_re]; linarith
      filter_upwards [ho.mem_nhds hm] with s hs
      have hs' : B < s.re := hs
      show G s * ∏ i, E i s = 0
      by_cases h0 : ∏ i, E i s = 0
      · rw [h0, mul_zero]
      · have e1 : (∏ i, Z i s) * ∏ i, D i s = ∏ i, E i s := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => hZ i s (lt_trans (hB.2.2 i) hs')
        have hz0 : ∏ i, Z i s ≠ 0 := by
          intro t; rw [t, zero_mul] at e1; exact h0 e1.symm
        have := h s (lt_trans hB.2.1 hs') hz0
        have : G s = 0 := by
          show H s * (∏ i, D i s) - (∏ i, E i s) * H₀ s = 0
          rw [this, ← e1]; ring
        rw [this, zero_mul]
  have hn : U ∈ 𝓝 s₁ := hUo.mem_nhds hs₁
  have aG : AnalyticAt ℂ G s₁ := hG.analyticAt hn
  have aH : AnalyticAt ℂ H s₁ := hH.analyticAt hn
  have aH₀ : AnalyticAt ℂ H₀ s₁ := hH₀.analyticAt hn
  have oE : analyticOrderAt (fun s => ∏ i, E i s) s₁ = ∑ i, analyticOrderAt (E i) s₁ := ord_prod _ _ _ hE
  have oD : analyticOrderAt (fun s => ∏ i, D i s) s₁ = ∑ i, analyticOrderAt (D i) s₁ := ord_prod _ _ _ hD
  have oEt : analyticOrderAt (fun s => ∏ i, E i s) s₁ ≠ ⊤ := by
    rw [oE]; exact (ENat.sum_ne_top).2 fun i _ => hne i
  have t1 : analyticOrderAt (fun s => G s * ∏ i, E i s) s₁ = ⊤ := by
    rw [analyticOrderAt_eq_top]
    filter_upwards [hn] with s hs using hz hs
  have t2 : analyticOrderAt G s₁ = ⊤ := by
    have := analyticOrderAt_mul aG (hEE.analyticAt s₁)
    have e : analyticOrderAt G s₁ + analyticOrderAt (fun s => ∏ i, E i s) s₁ = ⊤ := by rw [← this]; exact t1
    by_contra hc
    exact (WithTop.add_ne_top.2 ⟨hc, oEt⟩) e
  have e3 : (fun s => H s * ∏ i, D i s) =ᶠ[𝓝 s₁] fun s => (∏ i, E i s) * H₀ s := by
    filter_upwards [analyticOrderAt_eq_top.1 t2] with s hs
    exact sub_eq_zero.1 hs
  have e4 : analyticOrderAt H s₁ + ∑ i, analyticOrderAt (D i) s₁ = (∑ i, analyticOrderAt (E i) s₁) + analyticOrderAt H₀ s₁ := by
    rw [← oD, ← oE, ← analyticOrderAt_mul aH (hDD.analyticAt s₁), ← analyticOrderAt_mul (hEE.analyticAt s₁) aH₀]
    exact analyticOrderAt_congr e3
  have e5 : (∑ i, analyticOrderAt (E i) s₁) + ((∑ i, p i : ℕ) : ℕ∞) ≤ ∑ i, analyticOrderAt (D i) s₁ := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hle i
  rw [oE] at oEt
  have e6 : (∑ i, analyticOrderAt (E i) s₁) + ((∑ i, p i : ℕ) : ℕ∞) ≤ (∑ i, analyticOrderAt (E i) s₁) + analyticOrderAt H₀ s₁ := by
    rw [← e4]; exact le_trans e5 le_add_self
  exact (ENat.add_le_add_iff_left oEt).1 e6

end GeneralLinearForms.Proofs₂.OrderOfZeroProduct
