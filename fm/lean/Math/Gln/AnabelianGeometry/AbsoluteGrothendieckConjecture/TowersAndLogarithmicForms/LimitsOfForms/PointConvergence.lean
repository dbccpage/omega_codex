import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LimitsOfForms.Symmetry

namespace AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
open AbsoluteGrothendieck.L0 Filter Topology MvPolynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [NontriviallyNormedField Ω] [Algebra ℂ_[p] Ω] {n δ : ℕ}
  {U : Ultrafilter ℕ} {Cht : ℕ → BigradedPolynomial p n} {Ch : BigradedPolynomial p n}

theorem lm_pts [IsAlgClosed Ω] (hiso : ∀ a, ‖algebraMap ℂ_[p] Ω a‖ = ‖a‖)
    (hF : ∀ᶠ t in (U : Filter ℕ), SplitsOnHyperplanes p Ω δ (Cht t))
    (hco : ∀ m, Tendsto (fun t => (Cht t).coeff m) (U : Filter ℕ) (𝓝 (Ch.coeff m)))
    {θt : ℕ → Fin n → Ω} {θ : Fin n → Ω} (hθ : Tendsto θt (U : Filter ℕ) (𝓝 θ)) (hne : polynomialInSecondVariables p Ch θ ≠ 0) :
    ∃ (ct : ℕ → Ω) (yt : ℕ → Fin δ → Fin n → Ω) (c : Ω) (y : Fin δ → Fin n → Ω),
      (∀ᶠ t in (U : Filter ℕ), SplitsOnHyperplanes p Ω δ (Cht t) ∧ polynomialInSecondVariables p (Cht t) (θt t) ≠ 0 ∧
        polynomialInSecondVariables p (Cht t) (θt t) = linProd (ct t) (yt t) ∧
        ∀ i, ∑ j, θt t j * yt t i j = 0 ∧ Supp p (Cht t) (yt t i)) ∧
      (∀ i, Tendsto (fun t => yt t i) (U : Filter ℕ) (𝓝 (y i))) ∧ (∀ i, y i ≠ 0) ∧
      polynomialInSecondVariables p Ch θ = linProd c y ∧ ∀ i, ∑ j, θ j * y i j = 0 := by
  classical
  have : Infinite Ω := Infinite.of_injective _ (algebraMap ℂ_[p] Ω).injective
  have : CharZero Ω := (RingHom.charZero_iff (algebraMap ℂ_[p] Ω).injective).mp inferInstance
  have hB : ∀ᶠ t in (U : Filter ℕ), IsBihomogeneous₂ p δ (Cht t) := hF.mono fun _ h => h.2.1
  obtain ⟨b, hb⟩ : ∃ b : Fin n → Ω, MvPolynomial.eval b (polynomialInSecondVariables p Ch θ) ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (MvPolynomial.funext fun x => by rw [hc x, map_zero])
  have hevc : ∀ (wt : ℕ → Fin n → Ω) (w : Fin n → Ω), Tendsto wt (U : Filter ℕ) (𝓝 w) →
      Tendsto (fun t => MvPolynomial.eval (wt t) (polynomialInSecondVariables p (Cht t) (θt t))) (U : Filter ℕ)
        (𝓝 (MvPolynomial.eval w (polynomialInSecondVariables p Ch θ))) := by
    intro wt w hw
    simp only [SplitForms.eval_chAt₂]
    exact tendsto_aeval_ultrafilter hiso hB hco (lm_elim_tend hθ hw)
  have hbt := hevc (fun _ => b) b tendsto_const_nhds
  have hgood : ∀ᶠ t in (U : Filter ℕ), SplitsOnHyperplanes p Ω δ (Cht t) ∧ MvPolynomial.eval b (polynomialInSecondVariables p (Cht t) (θt t)) ≠ 0 :=
    hF.and (hbt.eventually_ne hb)
  have hfac : ∀ t, ∃ (c : Ω) (y : Fin δ → Fin n → Ω),
      (SplitsOnHyperplanes p Ω δ (Cht t) ∧ MvPolynomial.eval b (polynomialInSecondVariables p (Cht t) (θt t)) ≠ 0) →
      polynomialInSecondVariables p (Cht t) (θt t) = linProd c y ∧
        ∀ i, ∑ j, y i j * b j = 1 ∧ ∑ j, θt t j * y i j = 0 ∧ Supp p (Cht t) (y i) := by
    intro t
    by_cases hc : SplitsOnHyperplanes p Ω δ (Cht t) ∧ MvPolynomial.eval b (polynomialInSecondVariables p (Cht t) (θt t)) ≠ 0
    swap
    · exact ⟨0, 0, fun h => absurd h hc⟩
    have hne' : polynomialInSecondVariables p (Cht t) (θt t) ≠ 0 := fun h => hc.2 (by rw [h, map_zero])
    obtain ⟨c, y, he, hi⟩ := hc.1.2.2.2 _ hne'
    set β : Fin δ → Ω := fun i => ∑ j, y i j * b j with hβd
    have hprod : c * ∏ i, β i = MvPolynomial.eval b (polynomialInSecondVariables p (Cht t) (θt t)) := by rw [he, SplitForms.eval_linProd₂]
    have hβ : ∀ i, β i ≠ 0 := fun i h0 =>
      hc.2 (by rw [← hprod, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero])
    refine ⟨c * ∏ i, β i, fun i j => (β i)⁻¹ * y i j, fun _ => ⟨by rw [he, SplitForms.linProd_rescale c y β hβ], fun i => ⟨?_, ?_, ?_⟩⟩⟩
    · simp only [mul_assoc, ← Finset.mul_sum]; exact inv_mul_cancel₀ (hβ i)
    · rw [show ∑ j, θt t j * ((β i)⁻¹ * y i j) = ∑ j, θt t j * ((β i)⁻¹ • y i) j from rfl, SplitForms.sum_mul_smul_apply₂,
        (hi i).1, mul_zero]
    · exact SplitForms.supp_smul_of_ne_zero (inv_ne_zero (hβ i)) (hi i).2
  choose ct yt hct using hfac
  have hall : ∀ᶠ t in (U : Filter ℕ), (SplitsOnHyperplanes p Ω δ (Cht t) ∧ MvPolynomial.eval b (polynomialInSecondVariables p (Cht t) (θt t)) ≠ 0) ∧
      (polynomialInSecondVariables p (Cht t) (θt t) = linProd (ct t) (yt t) ∧
        ∀ i, ∑ j, yt t i j * b j = 1 ∧ ∑ j, θt t j * yt t i j = 0 ∧ Supp p (Cht t) (yt t i)) :=
    hgood.mono fun t h => ⟨h, hct t h⟩
  have hc0 : Tendsto ct (U : Filter ℕ) (𝓝 (MvPolynomial.eval b (polynomialInSecondVariables p Ch θ))) := by
    refine hbt.congr' (hall.mono fun t ht => ?_)
    rw [ht.2.1, SplitForms.eval_linProd₂, Finset.prod_congr rfl fun i _ => (ht.2.2 i).1, Finset.prod_const_one, mul_one]
  have hcoord : ∀ i j, ∃ ρ, Tendsto (fun t => yt t i j) (U : Filter ℕ) (𝓝 ρ) := by
    intro i j
    refine lm_prod_conv ct (fun t i => yt t i j) hb hc0
      (fun s => MvPolynomial.eval (fun l => (Pi.single j (1 : Ω) : Fin n → Ω) l - s * b l) (polynomialInSecondVariables p Ch θ))
      (fun s => ?_) i
    refine (hevc _ _ tendsto_const_nhds).congr' (hall.mono fun t ht => ?_)
    rw [ht.2.1, SplitForms.eval_linProd₂]; congr 1
    refine Finset.prod_congr rfl fun i' _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h4 : ∑ l, yt t i' l * (s * b l) = s := by
      rw [Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _, ← Finset.mul_sum, (ht.2.2 i').1, mul_one]
    rw [h4]; congr 1
    simp [Pi.single_apply]
  choose y hy using hcoord
  have hyt : ∀ i, Tendsto (fun t => yt t i) (U : Filter ℕ) (𝓝 (y i)) := fun i => tendsto_pi_nhds.mpr (hy i)
  have hyb : ∀ i, ∑ j, y i j * b j = 1 := fun i =>
    tendsto_nhds_unique (lm_dot_tend (hyt i) tendsto_const_nhds)
      (tendsto_const_nhds.congr' (hall.mono fun t ht => (ht.2.2 i).1.symm))
  refine ⟨ct, yt, MvPolynomial.eval b (polynomialInSecondVariables p Ch θ), y, hall.mono fun t ht => ⟨ht.1.1, fun h => ht.1.2 (by rw [h, map_zero]), ht.2.1,
    fun i => (ht.2.2 i).2⟩, hyt, fun i h0 => ?_, ?_, fun i => ?_⟩
  · have := hyb i; rw [h0] at this; simp at this
  · apply MvPolynomial.funext; intro w
    refine tendsto_nhds_unique (hevc _ w tendsto_const_nhds) ?_
    rw [SplitForms.eval_linProd₂]
    refine (hc0.mul (tendsto_finsetProd _ fun i _ => lm_dot_tend (hyt i) tendsto_const_nhds)).congr'
      (hall.mono fun t ht => ?_)
    simp only [ht.2.1, SplitForms.eval_linProd₂]
  · exact tendsto_nhds_unique (lm_dot_tend hθ (hyt i))
      (tendsto_const_nhds.congr' (hall.mono fun t ht => (ht.2.2 i).2.1.symm))

end
end AbsoluteGrothendieck.CrossedProductTowers.LimitsOfForms
