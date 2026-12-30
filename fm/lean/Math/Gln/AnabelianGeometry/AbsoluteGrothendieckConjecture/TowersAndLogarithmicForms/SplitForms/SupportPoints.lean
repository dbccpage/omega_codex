import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitForms.FactorizationDescent

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitForms
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem aeval_subst_linear_family_hyperplanes {n g : ℕ} (Ch : BigradedPolynomial p n) (w : Fin g → Fin n → ℂ_[p]) (w' : Fin n → ℂ_[p]) {A : Type} [Field A]
    [Algebra ℂ_[p] A] (x : Fin g → A) :
    MvPolynomial.aeval x (MvPolynomial.aeval (Sum.elim (fun i => ∑ j, MvPolynomial.X j * MvPolynomial.C (w j i))
      (fun i => MvPolynomial.C (w' i))) Ch : MvPolynomial (Fin g) ℂ_[p]) =
    MvPolynomial.aeval (Sum.elim (fun i => ∑ j, x j * algebraMap ℂ_[p] A (w j i)) (fun i => algebraMap ℂ_[p] A (w' i)))
      Ch := by
  have h2 := AlgHom.congr_fun (MvPolynomial.comp_aeval (Sum.elim (fun i => ∑ j, MvPolynomial.X j *
    MvPolynomial.C (w j i)) (fun i => MvPolynomial.C (w' i)) : Fin n ⊕ Fin n → MvPolynomial (Fin g) ℂ_[p])
    (MvPolynomial.aeval x)) Ch
  rw [AlgHom.comp_apply] at h2
  have e : (fun v => (MvPolynomial.aeval x : MvPolynomial (Fin g) ℂ_[p] →ₐ[ℂ_[p]] A)
      (Sum.elim (fun i => ∑ j, MvPolynomial.X j * MvPolynomial.C (w j i)) (fun i => MvPolynomial.C (w' i)) v)) =
      Sum.elim (fun i => ∑ j, x j * algebraMap ℂ_[p] A (w j i)) (fun i => algebraMap ℂ_[p] A (w' i)) := by
    funext v; cases v <;> simp [map_sum]
  rw [h2, e]

theorem chowFormHyperplanePoints_holds : ChowFormHyperplanePoints p := by
  intro Ω _ _ _ n δ Ch hF
  have : Infinite Ω := Infinite.of_injective _ (algebraMap ℂ_[p] Ω).injective
  have hA : ∀ (K : Type) [Field K] [Algebra ℂ_[p] K], SplitsOnHyperplanes p K δ Ch → ∀ y : Fin n → K, y ≠ 0 →
      ∃ t : Fin n → K, ∑ j, t j * y j = 0 ∧ polynomialInSecondVariables p Ch t ≠ 0 := fun K _ _ hK y hy =>
    exists_hyperplane_chAt_ne_zero hK.1 hK.2.2.1 (fun t ht => by
      obtain ⟨c, y, he, hi⟩ := hK.2.2.2 t ht; exact ⟨c, y, he, fun i => (hi i).1⟩) hy
  have hD : ∀ (Ω0 : Type) [Field Ω0] [IsAlgClosed Ω0] [Algebra ℂ_[p] Ω0] (φ : Ω0 →ₐ[ℂ_[p]] Ω), SplitsOnHyperplanes p Ω0 δ Ch ∧
      (∀ y : Fin n → Ω0, Supp p Ch y ↔ Supp p Ch fun i => φ (y i)) ∧
      ∀ (t : Fin n → Ω0) (y' : Fin n → Ω), polynomialInSecondVariables p Ch t ≠ 0 → ∑ j, φ (t j) * y' j = 0 → Supp p Ch y' →
        ∃ (la : Ω) (y : Fin n → Ω0), y' = la • fun i => φ (y i) := by
    intro Ω0 _ _ _ φ
    have : Infinite Ω0 := Infinite.of_injective _ (algebraMap ℂ_[p] Ω0).injective
    have hφ : Function.Injective φ := φ.toRingHom.injective
    have hF0 := splitsOnHyperplanes_descend φ hF
    have hmap : ∀ (t : Fin n → Ω0) (c : Ω0) (z : Fin δ → Fin n → Ω0), polynomialInSecondVariables p Ch t ≠ 0 → polynomialInSecondVariables p Ch t = linProd c z →
        polynomialInSecondVariables p Ch (fun i => φ (t i)) ≠ 0 ∧
          polynomialInSecondVariables p Ch (fun i => φ (t i)) = linProd (φ c) (fun i j => φ (z i j)) := by
      intro t c z ht he
      refine ⟨?_, by rw [chAt_algHom_eq_map, he, ← linProd_map]; rfl⟩
      rw [chAt_algHom_eq_map]; intro h; apply ht
      exact MvPolynomial.map_injective (φ : Ω0 →+* Ω) hφ (h.trans (map_zero _).symm)
    refine ⟨hF0, fun y => ⟨fun hS => ?_, supp_down φ⟩, fun t y' ht hperp hS => ?_⟩
    · by_cases hy : y = 0
      · exfalso
        obtain ⟨t, w, h⟩ := exists_aeval_bigraded_ne_zero (Ω := Ω0) hF.1
        exact h (hS t w (by simp [hy]) (by simp [hy]))
      obtain ⟨t, ht, htc⟩ := hA Ω0 hF0 y hy
      obtain ⟨c, z, he, -⟩ := hF0.2.2.2 t htc
      obtain ⟨i, la, hla⟩ := (factor_smul_iff_hyperplane_and_supp hF0 htc he hy).mpr ⟨ht, hS⟩
      have hla0 : la ≠ 0 := by rintro rfl; apply hy; rw [hla, zero_smul]
      obtain ⟨hne', he'⟩ := hmap t c z htc he
      have hz : (fun j => φ (z i j)) ≠ 0 := by
        intro h0; apply (ne_zero_of_linProd_ne_zero₂ (he ▸ htc)).2 i; funext j
        exact hφ (by simpa using congrFun h0 j)
      obtain ⟨-, hS'⟩ := (factor_smul_iff_hyperplane_and_supp hF hne' he' hz).mp ⟨i, 1, (one_smul _ _).symm⟩
      have e : (fun j => φ (y j)) = φ la • fun j => φ (z i j) := by
        funext j; simp [hla, map_mul]
      rw [e]; exact supp_smul_of_ne_zero ((map_ne_zero_iff φ hφ).mpr hla0) hS'
    · by_cases hy' : y' = 0
      · exact ⟨0, 0, by rw [hy', zero_smul]⟩
      obtain ⟨c, z, he, -⟩ := hF0.2.2.2 t ht
      obtain ⟨hne', he'⟩ := hmap t c z ht he
      obtain ⟨i, la, hla⟩ := (factor_smul_iff_hyperplane_and_supp hF hne' he' hy').mpr ⟨hperp, hS⟩
      exact ⟨la, z i, hla⟩
  refine ⟨hA Ω hF, fun t c y ht he y' hy' => factor_smul_iff_hyperplane_and_supp hF ht he hy', fun g w θ hθ hbp => ?_, hD⟩
  have : Infinite ℂ_[p] := inferInstance
  have hFc : SplitsOnHyperplanes p ℂ_[p] δ Ch := (hD ℂ_[p] (Algebra.ofId ℂ_[p] Ω)).1
  intro H
  have h1 : ∀ (s : Fin g → ℂ_[p]) (w' : Fin n → ℂ_[p]),
      MvPolynomial.aeval (Sum.elim (fun i => ∑ j, s j * w j i) w') Ch = 0 := by
    intro s w'
    have hP := hθ.eq_zero_of_aeval_eq_zero _ (by
      rw [aeval_subst_linear_family_hyperplanes Ch w w' θ, ← eval_chAt₂, H, map_zero])
    have := aeval_subst_linear_family_hyperplanes Ch w w' s
    rw [hP, map_zero] at this
    simpa using this.symm
  obtain ⟨c0, hc0, hsw⟩ := exists_aeval_swap_eq_mul (Ω := ℂ_[p]) hFc.2.2.1
  obtain ⟨t0, w0, h0⟩ := exists_aeval_bigraded_ne_zero (Ω := ℂ_[p]) hFc.1
  have ht0 : polynomialInSecondVariables p Ch t0 ≠ 0 := fun h => h0 (by rw [← eval_chAt₂, h, map_zero])
  obtain ⟨c, z, he, hi⟩ := hFc.2.2.2 t0 ht0
  obtain ⟨hc, hz⟩ := ne_zero_of_linProd_ne_zero₂ (he ▸ ht0)
  have h2 : ∀ s : Fin g → ℂ_[p], ∏ i, ∑ l, z i l * ∑ j, s j * w j l = 0 := by
    intro s
    have h3 := h1 s t0
    rw [hsw] at h3
    have h4 := (mul_eq_zero.mp h3).resolve_left (by simpa using hc0)
    rw [← eval_chAt₂, he, eval_linProd₂] at h4
    exact (mul_eq_zero.mp h4).resolve_left hc
  have hQ : (∏ i, ∑ j, MvPolynomial.C (∑ l, z i l * w j l) * MvPolynomial.X j : MvPolynomial (Fin g) ℂ_[p]) = 0 := by
    apply MvPolynomial.funext; intro s
    rw [map_zero, ← h2 s, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨i, -, hi0⟩ := Finset.prod_eq_zero_iff.mp hQ
  apply hz i
  apply hbp (z i) (hi i).2
  intro j
  have := congrArg (MvPolynomial.eval (Pi.single j 1)) hi0
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_zero] at this
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)] at this
  simp only [Pi.single_eq_same, mul_one] at this
  simp only [ap, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitForms
