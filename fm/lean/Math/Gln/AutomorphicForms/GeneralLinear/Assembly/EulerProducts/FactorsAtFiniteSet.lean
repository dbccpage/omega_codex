import Gln.AutomorphicForms.GeneralLinear.Assembly.EulerProducts.FiniteProducts

open Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements

theorem FiniteSetEulerFactors.fac_bind (T : Finset Nat.Primes) (β : Nat.Primes → Multiset ℂ) (s : ℂ) :
    fac (T.val.bind fun p => (β p).map fun x => (p, x)) s =
      ∏ p ∈ T, ((β p).map fun x => 1 - x * ((p : ℕ) : ℂ) ^ (-s)).prod := by
  rw [fac, Multiset.map_bind, Multiset.prod_bind, Finset.prod]
  simp only [Multiset.map_map, Function.comp_def]

theorem s_move : St_move := by
  rintro β β' μ hb hT ⟨H, ⟨N, D, T, Q, η, Ξ, h1, h2, h3, h4, h5, h6⟩, hH⟩
  have hfin : {p | ¬ β p = β' p}.Finite := hT
  set U := hfin.toFinset
  have ne : ∀ s : ℂ, 1 < s.re → ∀ (γ : Nat.Primes → Multiset ℂ), (∀ p, ∀ z ∈ γ p, ‖z‖ ≤ 1) → ∀ p,
      ((γ p).map fun x => 1 - x * ((p : ℕ) : ℂ) ^ (-s)).prod ≠ 0 := fun s hs γ hγ p =>
    Multiset.prod_ne_zero fun h => by
      obtain ⟨x, hx, h0⟩ := Multiset.mem_map.1 h
      exact FiniteSetEulerFactors.factor_ne_zero p (hγ p x hx) (one_pos.trans hs) h0
  have b1 : ∀ p, ∀ z ∈ β p, ‖z‖ ≤ 1 := fun p z hz => hb p z (Multiset.mem_add.2 (Or.inl hz))
  have b2 : ∀ p, ∀ z ∈ β' p, ‖z‖ ≤ 1 := fun p z hz => hb p z (Multiset.mem_add.2 (Or.inr hz))
  have bb : ∀ (γ : Nat.Primes → Multiset ℂ), (∀ p, ∀ z ∈ γ p, ‖z‖ ≤ 1) →
      ∀ x ∈ U.val.bind fun p => (γ p).map fun x => (p, x), ‖x.2‖ ≤ 1 := fun γ hγ x hx => by
    obtain ⟨p, -, hx⟩ := Multiset.mem_bind.1 hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact hγ p z hz
  refine ⟨fun s => H s * (fac (U.val.bind fun p => (β p).map fun x => (p, x)) s / fac (U.val.bind fun p => (β' p).map fun x => (p, x)) s),
    ⟨N + U.val.bind fun p => (β' p).map fun x => (p, x), D + U.val.bind fun p => (β p).map fun x => (p, x), T, Q, η, Ξ,
      fun x hx => ?_, h2, h3, h4, h5, fun s hs => ?_⟩, fun s hs => ?_⟩
  · simp only [Multiset.mem_add] at hx h1
    rcases hx with (hx | hx) | hx | hx
    exacts [h1 x (Or.inl hx), bb β' b2 x hx, h1 x (Or.inr hx), bb β b1 x hx]
  · have h0 : fac (U.val.bind fun p => (β' p).map fun x => (p, x)) s ≠ 0 := by
      rw [FiniteSetEulerFactors.fac_bind]
      exact Finset.prod_ne_zero_iff.2 fun p _ => ne s hs β' b2 p
    rw [FiniteSetEulerFactors.fac_add, FiniteSetEulerFactors.fac_add, ← mul_assoc, h6 s hs]
    have alg : ∀ X n h b b' : ℂ, b' ≠ 0 → X * n * h * b = X * (n * b') * (h * (b / b')) := fun X n h b b' hb => by field_simp
    exact alg _ _ _ _ _ h0
  · have hg : HasProd (fun p : Nat.Primes => ((β p).map fun x => 1 - x * ((p : ℕ) : ℂ) ^ (-s)).prod /
        ((β' p).map fun x => 1 - x * ((p : ℕ) : ℂ) ^ (-s)).prod) _ :=
      hasProd_prod_of_ne_finset_one (s := U) fun p hp => by
        have e : β p = β' p := by simpa [U] using hp
        rw [e]
        exact div_self (ne s hs β' b2 p)
    have hm := (hH s hs).mul hg
    rw [Finset.prod_div_distrib, ← FiniteSetEulerFactors.fac_bind, ← FiniteSetEulerFactors.fac_bind] at hm
    convert hm using 2 with p
    rw [Multiset.prod_map_inv, Multiset.prod_map_inv, div_eq_mul_inv, inv_mul_cancel_left₀ (ne s hs β b1 p)]

end GeneralLinearForms.LanglandsGroupStatements
