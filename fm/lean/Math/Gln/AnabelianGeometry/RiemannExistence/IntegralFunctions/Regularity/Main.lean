import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctionRing
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Regularity.RestrictionToLines

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open MvPolynomial

theorem regular {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (hh : h ≠ 0) (c : NonvanishingLocus₃ h → ℂ) (hc : Continuous c)
    (hi : IntegralOverLocalizationAway h (fun w : NonvanishingLocus₃ h => (w : Fin n → ℂ)) c) : c ∈ LocalizationAwayFunctions h := by
  obtain ⟨d, N, a, hroot⟩ := hi
  have hHev : ∀ w : NonvanishingLocus₃ h, eval (w : Fin n → ℂ) (h ^ N) ≠ 0 := fun w => by
    rw [map_pow]; exact pow_ne_zero _ w.2
  let c1 : (Fin n → ℂ) → ℂ := fun w => if hw : w ∈ NonvanishingLocus₃ h then eval w (h ^ N) * c ⟨w, hw⟩ else 0
  have hc1U : ∀ w : NonvanishingLocus₃ h, c1 w = eval (w : Fin n → ℂ) (h ^ N) * c w := fun w => by
    simp only [c1, dif_pos w.2]
  have hUo : IsOpen (NonvanishingLocus₃ h) := isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  have hc1c : ContinuousOn c1 (NonvanishingLocus₃ h) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (NonvanishingLocus₃ h).domRestrict c1 = fun w : NonvanishingLocus₃ h => eval (w : Fin n → ℂ) (h ^ N) * c w := by
      funext w; exact hc1U w
    rw [this]
    exact ((MvPolynomial.continuous_eval (h ^ N)).comp continuous_subtype_val).mul hc
  let b : Fin d → MvPolynomial (Fin n) ℂ := fun j => a j * (h ^ N) ^ (d - 1 - (j : ℕ))
  have hroot1 : ∀ w, eval w h ≠ 0 →
      c1 w ^ d + ∑ j : Fin d, eval w (b j) * c1 w ^ (j : ℕ) = 0 := by
    intro w hw
    have e := hroot ⟨w, hw⟩
    have hc1w := hc1U ⟨w, hw⟩
    simp only at hc1w e
    rw [hc1w]
    set e0 := eval w (h ^ N) with he0
    have he0' : eval w h ^ N = e0 := by rw [he0, map_pow]
    rw [he0'] at e
    have he0ne : e0 ≠ 0 := hHev ⟨w, hw⟩
    set x := c ⟨w, hw⟩
    calc (e0 * x) ^ d + ∑ j : Fin d, eval w (b j) * (e0 * x) ^ (j : ℕ)
        = e0 ^ d * (x ^ d + ∑ j : Fin d, eval w (a j) / e0 * x ^ (j : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := j.2
          have hpow : e0 ^ d = e0 ^ (d - 1 - (j : ℕ)) * e0 ^ (j : ℕ) * e0 := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          simp only [b, map_mul, map_pow]
          rw [he0', hpow]
          field_simp
          try ring
      _ = 0 := by rw [e, mul_zero]
  set M : ℕ := ∑ j : Fin d, (b j).totalDegree with hMdef
  have hline : ∀ t, eval t h ≠ 0 → ∀ i, ∃ p : Polynomial ℂ, p.natDegree ≤ M ∧
      ∀ z, eval (Function.update t i z) h ≠ 0 → c1 (Function.update t i z) = p.eval z := by
    intro t ht i
    let φ : Fin n → Polynomial ℂ := fun k => if k = i then Polynomial.X else Polynomial.C (t k)
    have hφ : ∀ k, (φ k).natDegree ≤ 1 := by
      intro k
      simp only [φ]
      split_ifs
      · exact Polynomial.natDegree_X_le
      · rw [Polynomial.natDegree_C]; exact zero_le_one
    have hρ : ∀ (G : MvPolynomial (Fin n) ℂ) (z : ℂ),
        (MvPolynomial.aeval φ G).eval z = eval (Function.update t i z) G := by
      intro G z
      rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      have hfun : (fun k => Polynomial.aeval z (φ k)) = Function.update t i z := by
        funext k
        simp only [φ, Function.update_apply]
        split_ifs <;> simp
      rw [hfun]; rfl
    have hρh : MvPolynomial.aeval φ h ≠ 0 := by
      intro h0
      have := hρ h (t i)
      rw [h0, Polynomial.eval_zero, Function.update_eq_self] at this
      exact ht this.symm
    set S : Finset ℂ := (MvPolynomial.aeval φ h).roots.toFinset with hS
    have hSiff : ∀ z, z ∉ S ↔ eval (Function.update t i z) h ≠ 0 := by
      intro z
      rw [hS, Multiset.mem_toFinset, Polynomial.mem_roots hρh, Polynomial.IsRoot.def, hρ]
    have hf : ContinuousOn (fun z => c1 (Function.update t i z)) (↑S)ᶜ := by
      have hcu : Continuous (fun z : ℂ => Function.update t i z) := continuous_const.update i continuous_id
      refine hc1c.comp hcu.continuousOn ?_
      intro z hz
      exact (hSiff z).1 hz
    have hr : ∀ z ∉ S, c1 (Function.update t i z) ^ d +
        ∑ j : Fin d, (MvPolynomial.aeval φ (b j)).eval z * c1 (Function.update t i z) ^ (j : ℕ) = 0 := by
      intro z hz
      simp only [hρ]
      exact hroot1 _ ((hSiff z).1 hz)
    have hM : ∀ j, (MvPolynomial.aeval φ (b j)).natDegree ≤ M := by
      intro j
      refine (natDegree_aeval_le_totalDegree φ hφ (b j)).trans ?_
      rw [hMdef]
      exact Finset.single_le_sum (f := fun j => (b j).totalDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    obtain ⟨p, hpd, hp⟩ := exists_polynomial_eq_of_continuous_root d (fun j => MvPolynomial.aeval φ (b j)) M hM S _ hf hr
    exact ⟨p, hpd, fun z hz => hp z ((hSiff z).2 hz)⟩
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_of_polynomial_on_lines M n h c1 hline
  refine ⟨Q, N, fun w => ?_⟩
  have h1 := hQ w w.2
  rw [hc1U w] at h1
  rw [← map_pow]
  exact eq_div_of_mul_eq (hHev w) (by rw [mul_comm]; exact h1)

end NonPolarizableAndCovers

end
