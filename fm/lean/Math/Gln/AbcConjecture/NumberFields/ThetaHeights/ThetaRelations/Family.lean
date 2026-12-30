module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Degeneration.CuspLimits
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Degeneration.LowestComponent
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

open Matrix Complex MvPolynomial Filter Topology

variable {g M : ℕ}

private theorem card_siegelIndex_family (g : ℕ) : Fintype.card (SiegelIndex g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem card_family_vars (g : ℕ) :
    Fintype.card (Option (Option (SiegelIndex (g + 1)))) = Fintype.card (Option (SiegelIndex g) ⊕ Fin (g + 2)) := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, card_siegelIndex_family]
  have : (g + 1) * (g + 1 + 1) / 2 = g * (g + 1) / 2 + (g + 1) := by
    rw [show (g + 1) * (g + 1 + 1) = g * (g + 1) + 2 * (g + 1) by ring, Nat.add_mul_div_left _ _ two_pos]
  omega

private def liftFamily (f : Frame g M) (c : Fin (g + 2) → Characteristic g M) (e₀ e₁ : Fin M) :
    Option (SiegelIndex g) ⊕ Fin (g + 2) → Characteristic (g + 1) M :=
  Sum.elim (fun i => liftChar (f i) e₀ e₀) fun j => liftChar (c j) e₁ e₀

private theorem continuous_aeval_family {σ : Type} (p : MvPolynomial σ ℤ) {x : ℂ → σ → ℂ}
    (hx : ∀ k, Continuous fun μ => x μ k) : Continuous fun μ => aeval (x μ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hx i)

private theorem aeval_scale_of_isWeightedHomogeneous {σ : Type} {w : σ → ℕ} {n : ℕ} {Q : MvPolynomial σ ℤ}
    (hQ : IsWeightedHomogeneous w Q n) (r : ℂ) (x : σ → ℂ) :
    aeval (fun k => r ^ w k * x k) Q = r ^ n * aeval x Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hQ (mem_support_iff.mp hd), aeval_monomial, aeval_monomial, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul, mul_comm (w _)]
  ring

theorem related_family (hM : 0 < M) (h4 : 4 ∣ M) {s : ℕ}
    (h : ∀ a : Characteristic (g + 1) M, FormRelated (g := g + 1) s M 1 fun τ => thetaConstant M τ a)
    (f : Frame g M) (c : Fin (g + 2) → Characteristic g M) :
    Related s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | Siegel d.2.1}
      (Sum.elim (fun i d => d.1.1 * thetaConstant M d.2.1 (f i)) fun j d =>
        d.1.2 * thetaFunction M d.2.1 d.2.2 (c j)) := by
  classical
  have h3 : 3 ≤ M := by obtain ⟨k, rfl⟩ := h4; omega
  obtain ⟨E⟩ : Nonempty (Option (Option (SiegelIndex (g + 1))) ≃ Option (SiegelIndex g) ⊕ Fin (g + 2)) :=
    ⟨Fintype.equivOfCardEq (card_family_vars g)⟩
  set L := liftFamily f c ⟨0, hM⟩ ⟨1, by omega⟩ with hL
  obtain ⟨P, hP0, hPb, hPv⟩ := h (L (E none)) fun o => L (E (some o))
  set P₁ := rename E P with hP₁
  have hv1 : ∀ (μ : ℂ) (τ' : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ), Siegel τ' →
      aeval (fun k => μ * thetaConstant M τ' (L k)) P₁ = 0 := by
    intro μ τ' hτ'
    have := hPv (μ, τ') hτ'
    rw [hP₁, aeval_rename]
    convert this using 3
    funext o
    cases o <;> simp
  have hP₁0 : P₁ ≠ 0 := by
    intro h0
    apply hP0
    apply rename_injective _ E.injective
    rw [← hP₁, h0, map_zero]
  set w := sideWeight (Option (SiegelIndex g)) (Fin (g + 2)) with hw
  have hex : ∃ j, weightedHomogeneousComponent w j P₁ ≠ 0 := by
    obtain ⟨d, hd⟩ := ne_zero_iff.mp hP₁0
    refine ⟨Finsupp.weight w d, fun h0 => hd ?_⟩
    have := congrArg (fun p => p.coeff d) h0
    simpa [coeff_weightedHomogeneousComponent] using this
  set j₀ := Nat.find hex with hj₀
  have hlow : ∀ i < j₀, weightedHomogeneousComponent w i P₁ = 0 := fun i hi => not_not.mp (Nat.find_min hex hi)
  refine ⟨weightedHomogeneousComponent w j₀ P₁, Nat.find_spec hex,
    (hPb.rename_equiv E).weightedHomogeneousComponent _ _, ?_⟩
  rintro ⟨⟨μ₁, μ₂⟩, τ, z⟩ hτ
  change Siegel τ at hτ
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hz : (M : ℂ)⁻¹ • ((M : ℂ) • z) = z := by rw [smul_smul, inv_mul_cancel₀ hMC, one_smul]
  have step1 : ∀ μ : ℂ, aeval (Sum.elim (fun i => μ * thetaConstant M τ (f i))
      fun j => μ * thetaFunction M τ z (c j)) (weightedHomogeneousComponent w j₀ P₁) = 0 := by
    intro μ
    have hq : Tendsto (fun t : ℝ => cexp (-(Real.pi * t / (M : ℂ) ^ 2))) atTop (𝓝 0) := by
      rw [Complex.tendsto_exp_nhds_zero_iff]
      have hre : ∀ t : ℝ, (-(Real.pi * (t : ℂ) / (M : ℂ) ^ 2)).re = -(Real.pi / (M : ℝ) ^ 2) * t := by
        intro t
        rw [show -(Real.pi * (t : ℂ) / (M : ℂ) ^ 2) = ((-(Real.pi / (M : ℝ) ^ 2) * t : ℝ) : ℂ) by
          push_cast; ring, Complex.ofReal_re]
      simp only [hre]
      have hneg : -(Real.pi / (M : ℝ) ^ 2) < 0 := by
        have : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
        exact neg_neg_of_pos (div_pos Real.pi_pos this)
      exact tendsto_id.const_mul_atTop_of_neg hneg
    refine aeval_lowestComponent_eq_zero hlow
      (fun t i => μ * thetaConstant M (blockMatrix τ ((M : ℂ) • z) ((t : ℂ) * I)) (liftChar (f i) ⟨0, hM⟩ ⟨0, hM⟩))
      (fun t j => μ * thetaConstant M (blockMatrix τ ((M : ℂ) • z) ((t : ℂ) * I))
        (liftChar (c j) ⟨1, by omega⟩ ⟨0, hM⟩))
      (fun t : ℝ => cexp (-(Real.pi * t / (M : ℂ) ^ 2))) _ _ ?_ ?_ hq
      (Eventually.of_forall fun t => Complex.exp_ne_zero _) ?_
    · exact tendsto_pi_nhds.2 fun i => (tendsto_thetaConstant_blockMatrix_zero hM hτ _ (f i)).const_mul μ
    · refine tendsto_pi_nhds.2 fun j => ?_
      have := (tendsto_thetaConstant_blockMatrix_one h3 hτ ((M : ℂ) • z) (c j)).const_mul μ
      rw [hz] at this
      refine this.congr fun t => ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← Complex.exp_neg, neg_neg]
      ring
    · filter_upwards [eventually_siegel_blockMatrix hτ ((M : ℂ) • z)] with t ht
      have := hv1 μ _ ht
      convert this using 3
      funext k
      cases k <;> rfl
  set F : ℂ → ℂ := fun μ => aeval (Sum.elim (fun i => μ * thetaConstant M τ (f i))
      fun j => μ₂ * thetaFunction M τ z (c j)) (weightedHomogeneousComponent w j₀ P₁) with hF
  have key : ∀ μ : ℂ, μ ≠ 0 → F μ = 0 := by
    intro μ hμ
    have hpt : (Sum.elim (fun i => μ * thetaConstant M τ (f i)) fun j => μ₂ * thetaFunction M τ z (c j)) =
        fun k => (μ₂ / μ) ^ w k * Sum.elim (fun i => μ * thetaConstant M τ (f i))
          (fun j => μ * thetaFunction M τ z (c j)) k := by
      funext k
      cases k with
      | inl i => simp [hw, sideWeight]
      | inr j => simp only [hw, sideWeight, Sum.elim_inr, pow_one]; field_simp
    simp only [hF, hpt, aeval_scale_of_isWeightedHomogeneous (weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      step1, mul_zero]
  have hFc : Continuous F := continuous_aeval_family _ fun k => by
    cases k with
    | inl i => exact continuous_id.mul continuous_const
    | inr j => exact continuous_const
  have hval : F μ₁ = 0 := by
    by_cases hμ : μ₁ = 0
    · subst hμ
      have h1 : Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) := (hFc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto F (𝓝[≠] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun μ hμ => (key μ hμ).symm)
      exact tendsto_nhds_unique h1 h2
    · exact key μ₁ hμ
  convert hval using 3
  funext k
  cases k <;> rfl

end AbcNumberFields.ThetaHeights.Relations
