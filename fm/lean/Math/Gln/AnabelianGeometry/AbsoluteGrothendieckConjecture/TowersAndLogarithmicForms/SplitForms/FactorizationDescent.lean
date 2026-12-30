import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.Descent

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ}
variable {Ω0 : Type} [Field Ω0] [Algebra ℂ_[p] Ω0]

theorem splitsOnHyperplanes_descend [IsAlgClosed Ω0] (φ : Ω0 →ₐ[ℂ_[p]] Ω) {δ : ℕ} {Ch : BigradedPolynomial p n} (hF : SplitsOnHyperplanes p Ω δ Ch) :
    SplitsOnHyperplanes p Ω0 δ Ch := by
  have : Infinite Ω0 := Infinite.of_injective _ (algebraMap ℂ_[p] Ω0).injective
  have : Infinite Ω := Infinite.of_injective _ (algebraMap ℂ_[p] Ω).injective
  have hφ : Function.Injective φ := φ.toRingHom.injective
  refine ⟨hF.1, hF.2.1, hF.2.2.1, fun t ht => ?_⟩
  have hmap := chAt_algHom_eq_map φ Ch t
  have hne : polynomialInSecondVariables p Ch (fun i => φ (t i)) ≠ 0 := by
    rw [hmap]; intro h; apply ht
    exact MvPolynomial.map_injective (φ : Ω0 →+* Ω) hφ (h.trans (map_zero _).symm)
  obtain ⟨c, y, he, hi⟩ := hF.2.2.2 _ hne
  obtain ⟨hc, hy⟩ := ne_zero_of_linProd_ne_zero₂ (he ▸ hne)
  obtain ⟨b, hb⟩ : ∃ b : Fin n → Ω0, MvPolynomial.eval b (polynomialInSecondVariables p Ch t) ≠ 0 := by
    by_contra hc'; push Not at hc'; exact ht (MvPolynomial.funext fun x => by rw [hc' x, map_zero])
  have hev : ∀ w : Fin n → Ω0,
      MvPolynomial.eval (fun l => φ (w l)) (polynomialInSecondVariables p Ch (fun i => φ (t i))) = φ (MvPolynomial.eval w (polynomialInSecondVariables p Ch t)) := by
    intro w
    rw [eval_chAt₂, eval_chAt₂]
    have h2 := AlgHom.congr_fun (MvPolynomial.comp_aeval (Sum.elim t w) φ) Ch
    rw [AlgHom.comp_apply] at h2
    have e : (Sum.elim (fun i => φ (t i)) fun l => φ (w l) : Fin n ⊕ Fin n → Ω) = fun i => φ (Sum.elim t w i) := by
      funext v; cases v <;> rfl
    rw [h2, e]
  set β : Fin δ → Ω := fun i => ∑ j, y i j * φ (b j) with hβd
  have hprod : c * ∏ i, β i = φ (MvPolynomial.eval b (polynomialInSecondVariables p Ch t)) := by
    rw [← hev, he, eval_linProd₂]
  have hβ : ∀ i, β i ≠ 0 := by
    intro i h0
    apply (map_ne_zero_iff φ hφ).mpr hb
    rw [← hprod, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
  set y' : Fin δ → Fin n → Ω := fun i j => (β i)⁻¹ * y i j with hy'd
  have he' : polynomialInSecondVariables p Ch (fun i => φ (t i)) = linProd (φ (MvPolynomial.eval b (polynomialInSecondVariables p Ch t))) y' := by
    rw [he, linProd_rescale c y β hβ, hprod]
  have hy'b : ∀ i, ∑ j, y' i j * φ (b j) = 1 := by
    intro i
    simp only [hy'd, mul_assoc, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (hβ i)
  have hc' : φ (MvPolynomial.eval b (polynomialInSecondVariables p Ch t)) ≠ 0 := (map_ne_zero_iff φ hφ).mpr hb
  have hz : ∀ i j, ∃ z, φ z = y' i j := by
    intro i j
    set g : Polynomial Ω0 := MvPolynomial.eval₂ Polynomial.C
      (fun l => Polynomial.C ((Pi.single j (1 : Ω0) : Fin n → Ω0) l) - Polynomial.X * Polynomial.C (b l)) (polynomialInSecondVariables p Ch t)
    have hg : ∀ x : Ω, Polynomial.eval₂ (φ : Ω0 →+* Ω) x g =
        φ (MvPolynomial.eval b (polynomialInSecondVariables p Ch t)) * ∏ i', (y' i' j - x) := by
      intro x
      rw [eval_restriction_to_line_eq_eval_map, ← hmap]
      simp only [AlgHom.coe_toRingHom]
      rw [he', eval_linProd₂]
      congr 1; refine Finset.prod_congr rfl fun i' _ => ?_
      have h1 : ∀ l, φ ((Pi.single j (1 : Ω0) : Fin n → Ω0) l) = (Pi.single j (1 : Ω) : Fin n → Ω) l := by
        intro l; by_cases hl : l = j
        · subst hl; simp
        · simp [Pi.single_apply, hl]
      simp only [h1, mul_sub, Finset.sum_sub_distrib]
      have h4 : ∑ l, y' i' l * (x * φ (b l)) = x := by
        rw [Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _, ← Finset.mul_sum, hy'b i', mul_one]
      rw [h4]; congr 1
      simp [Pi.single_apply]
    have hg0 : g ≠ 0 := by
      classical
      intro h0
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i' => y' i' j)
      have := hg x
      rw [h0, Polynomial.eval₂_zero] at this
      refine mul_ne_zero hc' (Finset.prod_ne_zero_iff.mpr fun i' _ => sub_ne_zero.mpr fun h => hx ?_) this.symm
      exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h⟩
    exact exists_preimage_root_of_isAlgClosed (φ : Ω0 →+* Ω) hg0 (by rw [hg, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero])
  choose z hzd using hz
  have hlp : polynomialInSecondVariables p Ch t = linProd (MvPolynomial.eval b (polynomialInSecondVariables p Ch t)) z := by
    apply MvPolynomial.map_injective (φ : Ω0 →+* Ω) hφ
    rw [← linProd_map, ← hmap, he']
    simp only [AlgHom.coe_toRingHom, hzd]
  refine ⟨_, z, hlp, fun i => ⟨?_, ?_⟩⟩
  · apply hφ
    rw [map_sum, map_zero]
    simp only [map_mul, hzd, hy'd]
    calc ∑ j, φ (t j) * ((β i)⁻¹ * y i j) = (β i)⁻¹ * ∑ j, φ (t j) * y i j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [(hi i).1, mul_zero]
  · apply supp_down φ
    have e : (fun j => φ (z i j)) = (β i)⁻¹ • y i := by
      funext j; simp [hzd, hy'd]
    rw [e]; exact supp_smul_of_ne_zero (inv_ne_zero (hβ i)) (hi i).2

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms
