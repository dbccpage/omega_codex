import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem multiset_eq_of_esymm_eq₁₃ (a a' : Multiset ℂ) (hc : a.card = a'.card) (h : ∀ i ≤ a.card, a.esymm i = a'.esymm i) : a = a' := by
  have hp : (a.map fun r => X + C r).prod = (a'.map fun r => X + C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, ← hc]
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have e : ∀ s : Multiset ℂ, (s.map fun r => X + C r).prod = ((s.map fun r => -r).map fun r => X - C r).prod := fun s => by
    rw [Multiset.map_map]; congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  rw [e a, e a'] at hp
  have := congrArg Polynomial.roots hp
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective neg_injective this

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → SatakeParametersUnique := by
  intro _ hq k _ _ u n φ a a' hne h h'
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  have hg' : φ g ≠ 0 := hg
  obtain ⟨ϖ, hϖ⟩ := exUnif u
  have hq0 : (0 : ℝ) < q u := by have := (hq k).1 u; linarith
  refine multiset_eq_of_esymm_eq₁₃ a a' (by rw [h.1, h'.1]) fun i hi => ?_
  rw [h.1] at hi
  have e := (h.2.2 ϖ hϖ i hi g).symm.trans (h'.2.2 ϖ hϖ i hi g)
  have hs : ((√(q u) : ℝ) : ℂ) ^ (i * (n - i)) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq0).ne')
  exact mul_left_cancel₀ hs (mul_right_cancel₀ hg' e)

end GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂
