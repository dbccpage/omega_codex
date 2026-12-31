import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.Hyperplanes

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gaussHyperplaneBound_of_hyperplanePoints : ChowFormHyperplanePoints p → ChowFormGaussHyperplaneBound p := by
  intro hpts n g δ Ch G w l C1 hF hbp hG y hy
  classical
  have : Infinite G.CC := Infinite.of_injective (Nat.cast : ℕ → G.CC) Nat.cast_injective
  by_cases hwy : (fun j => ap p (w j) y) = 0
  · have h0 := hbp y hy (fun j => congrFun hwy j)
    subst h0
    have : ap p l (0 : Fin n → ℂ_[p]) = 0 := by simp [ap]
    rw [this, norm_zero, hwy, norm_zero, mul_zero]
  set ι := algebraMap ℂ_[p] G.CC with hιdef
  have hιn : ∀ a, ‖ι a‖ = ‖a‖ := fun a => G.io_norm a
  set wy : Fin g → ℂ_[p] := fun j => ap p (w j) y with hwydef
  have hρ : 0 < ‖wy‖ := norm_pos_iff.mpr hwy
  set tθ : Fin n → G.CC := fun i => ∑ j, G.θ j * ι (w j i) with htθ
  have hch : polynomialInSecondVariables p Ch tθ ≠ 0 := (hpts G.CC n δ Ch hF).2.2.1 g w G.θ (algebraicIndependent_theta G) hbp
  obtain ⟨c, Y, hcy, hYon⟩ := hF.2.2.2 tθ hch
  obtain ⟨hc, hY0⟩ := ne_zero_of_linProd_ne_zero (hcy ▸ hch)
  obtain ⟨b, hb⟩ := exists_chAt_linear_combination_ne_zero G Ch w c Y hcy hc hY0
  have hbpY : ∀ i, (fun k => ap p (w k) (Y i)) ≠ 0 := fun i =>
    ap_ne_zero_of_supp hpts hF w hbp b hb (Y i) (hY0 i) (hYon i).2
  set ρ : Fin δ → ℝ := fun i => ‖fun k => ap p (w k) (Y i)‖ with hρdef
  have hρp : ∀ i, 0 < ρ i := fun i => norm_pos_iff.mpr (hbpY i)
  set L : Fin δ → G.CC := fun i => ap p l (Y i) with hLdef
  have hLY : ∀ i, ‖L i‖ ≤ C1 * ρ i := fun i => hG (Y i) (hYon i).2 (by
    rw [← sum_hyperplane_mul_eq_sum_ap w G.θ (Y i)]; exact (hYon i).1)
  obtain ⟨a, ha1, ha⟩ := exists_integral_point_norm_sum_eq_norm ι hιn (r := δ + 1)
    (Fin.cons (fun k => ι (wy k)) (fun i k => ap p (w k) (Y i)) : Fin (δ + 1) → Fin g → G.CC)
  set A : Fin δ → G.CC := fun i => ∑ k, ι (a k) * ap p (w k) (Y i) with hAdef
  have hA : ∀ i, ‖A i‖ = ρ i := fun i => by simpa using ha i.succ
  set D : G.CC := ∑ k, ι (a k) * ι (wy k) with hDdef
  have hD : ‖D‖ = ‖wy‖ := by
    have h0 := ha 0
    simp only [Fin.cons_zero] at h0
    rw [hDdef, h0, pi_norm_comp_of_norm_map ι hιn wy]
  have hD0 : D ≠ 0 := norm_pos_iff.mp (by rw [hD]; exact hρ)
  set Num : G.CC := ∑ k, G.θ k * ι (wy k) with hNumdef
  have hNum : ‖Num‖ ≤ ‖wy‖ := (norm_sum_theta_mul_le G _).trans (pi_norm_comp_of_norm_map ι hιn wy).le
  set T : G.CC := Num / D with hTdef
  have hT : ‖T‖ ≤ 1 := by
    rw [hTdef, norm_div, hD]; exact div_le_one_of_le₀ hNum (norm_nonneg _)
  set θ2 : Fin g → G.CC := fun k => G.θ k - T * ι (a k) with hθ2def
  have hθ2 : ∀ k, ‖θ2 k‖ ≤ 1 := fun k => (norm_sub_le_max_norm₄ _ _).trans (max_le (by rw [norm_theta_eq_one])
    (by rw [norm_mul, hιn]; exact mul_le_one₀ hT (norm_nonneg _) (ha1 k)))
  set U := plU Ch w a l with hU
  set PG := U.map (MvPolynomial.aeval G.θ).toRingHom with hPG
  set P2 := U.map (MvPolynomial.aeval θ2).toRingHom with hP2
  set ta : Fin n → G.CC := fun j => ι (∑ k, a k * w k j) with hta
  have hYta : ∀ i, ∑ j, Y i j * ta j = A i := fun i => by
    simp only [hta, map_sum, map_mul]; exact sum_mul_hyperplane_eq_sum_ap w (fun k => ι (a k)) (Y i)
  have hYl : ∀ i, ∑ j, Y i j * ι (l j) = L i := fun i => by
    simp only [hLdef, ap]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hPGe : PG = C c * ∏ i, (X * C (A i) - C (L i)) := by
    refine Polynomial.funext fun s => ?_
    rw [hPG, hU, pencilPolynomial_eval, ← eval_chAt]
    rw [show (fun i => ∑ k, G.θ k * algebraMap ℂ_[p] G.CC (w k i)) = tθ from rfl, hcy, eval_linProd]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hYta i, ← hYl i, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hta]; ring
  have hPGc : ∀ k, PG.coeff k = c * (∏ i, (X * C (A i) - C (L i))).coeff k := fun k => by
    rw [hPGe, coeff_C_mul]
  obtain ⟨htop, hhigh⟩ := coeff_prod_linear_card Finset.univ A L
  have hcard : (Finset.univ : Finset (Fin δ)).card = δ := Finset.card_fin δ
  rw [hcard] at htop
  set C' := max C1 0 with hC'
  have hlow := norm_coeff_prod_linear_le Finset.univ A L ρ C' (le_max_right _ _) (fun i _ => (hA i).le)
    (fun i _ => (hLY i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hρp i).le))
  rw [hcard] at hlow
  set M := ‖c‖ * ∏ i, ρ i with hMdef
  have hM : 0 < M := mul_pos (norm_pos_iff.mpr hc) (Finset.prod_pos fun i _ => hρp i)
  have hP2le : ∀ k, ‖P2.coeff k‖ ≤ ‖PG.coeff k‖ := fun k => by
    rw [hP2, hPG, coeff_map, coeff_map]; exact norm_aeval_le_norm_aeval_gaussPoint G _ θ2 hθ2
  have hP2high : ∀ k, δ < k → P2.coeff k = 0 := fun k hk => by
    have h1 := hP2le k
    rw [hPGc, hhigh k (by rw [hcard]; exact hk), mul_zero, norm_zero] at h1
    exact norm_le_zero_iff.mp h1
  have hP2low : ∀ k < δ, ‖P2.coeff k‖ ≤ M * C' ^ (δ - k) := fun k hk => by
    refine (hP2le k).trans ?_
    rw [hPGc, norm_mul]
    calc ‖c‖ * ‖(∏ i, (X * C (A i) - C (L i))).coeff k‖ ≤ ‖c‖ * ((∏ i, ρ i) * C' ^ (δ - k)) :=
          mul_le_mul_of_nonneg_left (hlow k hk.le) (norm_nonneg _)
      _ = M * C' ^ (δ - k) := by rw [hMdef]; ring
  set V : MvPolynomial (Fin g) ℂ_[p] :=
    MvPolynomial.bind₁ (Sum.elim (linearSystemPolynomials w) fun j => MvPolynomial.C (∑ k, a k * w k j)) Ch with hVdef
  have hVe : ∀ x : Fin g → G.CC, MvPolynomial.aeval x V =
      MvPolynomial.aeval (Sum.elim (fun i => ∑ k, x k * ι (w k i)) ta) Ch := by
    intro x
    rw [hVdef, MvPolynomial.aeval_bind₁]
    refine congrArg (fun f => MvPolynomial.aeval f Ch) (funext fun z => ?_)
    cases z with
    | inl i => exact aeval_linearSystemPolynomials w x i
    | inr j => simp [hta]; rfl
  have hVθ : MvPolynomial.aeval G.θ V = c * ∏ i, A i := by
    rw [hVe, ← eval_chAt, show (fun i => ∑ k, G.θ k * ι (w k i)) = tθ from rfl, hcy, eval_linProd]
    congr 1; exact Finset.prod_congr rfl fun i _ => hYta i
  have hUδ : MvPolynomial.aeval G.θ (U.coeff δ) = c * ∏ i, A i := by
    have h1 := hPGc δ
    rw [htop, hPG, coeff_map] at h1
    exact h1
  have hP2top : P2.coeff δ = c * ∏ i, A i := by
    have h1 : ‖MvPolynomial.aeval θ2 (U.coeff δ - V)‖ ≤ ‖MvPolynomial.aeval G.θ (U.coeff δ - V)‖ :=
      norm_aeval_le_norm_aeval_gaussPoint G _ θ2 hθ2
    rw [map_sub, map_sub, hUδ, hVθ, sub_self, norm_zero] at h1
    have h2 : MvPolynomial.aeval θ2 (U.coeff δ) = MvPolynomial.aeval θ2 V :=
      sub_eq_zero.mp (norm_le_zero_iff.mp h1)
    rw [hP2, coeff_map]
    change MvPolynomial.aeval θ2 (U.coeff δ) = _
    rw [h2, hVe]
    have ht2 : (fun i => ∑ k, θ2 k * ι (w k i)) = tθ - T • ta := by
      funext i
      simp only [hθ2def, htθ, hta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, map_sum, map_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [ht2, chowForm_aeval_sub_smul_left hF, ← hVθ, hVe]
  set r : G.CC := ι (ap p l y) / D with hrdef
  have hrD : r * D = ι (ap p l y) := div_mul_cancel₀ _ hD0
  have hTD : T * D = Num := div_mul_cancel₀ _ hD0
  have hroot : P2.eval r = 0 := by
    rw [hP2, hU, pencilPolynomial_eval]
    obtain ⟨-, hiff, -⟩ := (hpts G.CC n δ Ch hF).2.2.2 ℂ_[p] (Algebra.ofId ℂ_[p] G.CC)
    have hs : Supp p Ch (fun i => algebraMap ℂ_[p] G.CC (y i)) := (hiff y).mp hy
    have hwk : ∀ k, ap p (w k) (fun i => algebraMap ℂ_[p] G.CC (y i)) = ι (wy k) :=
      fun k => ap_algebraMap (w k) y
    refine hs _ _ ?_ ?_
    · rw [sum_hyperplane_mul_eq_sum_ap w θ2]
      simp only [hwk, hθ2def, sub_mul, Finset.sum_sub_distrib]
      rw [← hNumdef, ← hTD, hDdef, Finset.mul_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ => by ring
    · have e1 : ∑ j, algebraMap ℂ_[p] G.CC (∑ k, a k * w k j) * algebraMap ℂ_[p] G.CC (y j) = D := by
        simp only [algebraMap_sum_mul_apply]
        rw [sum_hyperplane_mul_eq_sum_ap w (fun k => algebraMap ℂ_[p] G.CC (a k))]
        simp only [hwk]; rfl
      have e2 : ∑ j, algebraMap ℂ_[p] G.CC (l j) * algebraMap ℂ_[p] G.CC (y j) = ι (ap p l y) :=
        ap_algebraMap l y
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [e1, e2, hrD, sub_self]
  have htopn : ‖P2.coeff δ‖ = M := by
    rw [hP2top, norm_mul, norm_prod, hMdef]
    simp only [hA]
  have hr := norm_root_le_of_leadingCoeff_dominates P2 δ hP2high M C' hM (le_max_right _ _) htopn hP2low r hroot
  by_cases hC : 0 ≤ C1
  · rw [← hιn, ← hrD, norm_mul, hD]
    rw [hC', max_eq_left hC] at hr
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  · exfalso
    push Not at hC
    rcases Nat.eq_zero_or_pos δ with hδ | hδ
    · have hnd : P2.natDegree ≤ 0 := natDegree_le_iff_coeff_eq_zero.mpr fun N hN => hP2high N (by omega)
      rw [eq_C_of_natDegree_le_zero hnd, eval_C] at hroot
      have h0 : P2.coeff δ = 0 := by rw [show P2.coeff δ = P2.coeff 0 from congrArg _ hδ, hroot]
      rw [h0, norm_zero] at htopn
      exact hM.ne htopn
    · have h1 := hLY ⟨0, hδ⟩
      have h2 := mul_neg_of_neg_of_pos hC (hρp ⟨0, hδ⟩)
      linarith [norm_nonneg (L ⟨0, hδ⟩)]

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
