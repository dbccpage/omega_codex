import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.LatticeIndependence

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem const_smul_mem_submodule (y : Point CC μ0 r) (W : Submodule y.Ψ (Fin r → y.Ψ)) (c : CC)
    {w : Fin r → y.Ψ} (hw : w ∈ W) : c • w ∈ W := by
  rw [← algebraMap_smul y.Ψ c w]
  exact W.smul_mem _ hw

theorem T_of_sh (y : Point CC μ0 r) (x l : CC) (hl : l ≠ 0) {w u : Fin r → y.Ψ}
    (h : y.sh x w = l • u) : normalisedShiftedNabla y x l w = u := by
  simp only [normalisedShiftedNabla, LinearMap.smul_apply, h, smul_smul, inv_mul_cancel₀ hl, one_smul]

theorem polynomialExistsUnique_of_gradedSenMatrix (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ) (hGr : GradedOrGrowthStatement CC μ0 r) : PolynomialExistsApproxUnique CC μ0 r := by
  intro y x l lam hμ hl
  obtain ⟨h0, hsub, -, hna, -⟩ := hGr y
  have hlam : 0 ≤ lam := h0.trans hμ
  have hl0 : l ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hlam hl)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨W, hW⟩ := hsub x lam hμ
    refine exists_charPoly_of_stable_growth_space y x l lam hlam hl (hμ.trans hl.le) W hW fun w hw => ?_
    have h1 : y.na w ∈ W := by
      have : w ∈ y.GrowthSpace₂ x lam := by rw [← hW]; exact hw
      have h2 := hna x lam w this
      rw [← hW] at h2
      exact h2
    exact W.sub_mem h1 (const_smul_mem_submodule y W x hw)
  · rintro P ⟨m, b, U, hb, hsp, -, hU, rfl⟩
    have hdeg : U.charpoly.natDegree = m := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    refine ⟨U.charpoly_monic, ?_, AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.norm_charpoly_coeff_le_one U hU, ?_⟩
    · have := hb.fintype_card_le_finrank
      rw [hdeg]
      simpa using this
    · rw [hdeg, ← hsp]
      constructor
      · rintro rfl
        simp
      · intro h
        by_contra hm
        have hj : b ⟨0, Nat.pos_of_ne_zero hm⟩ ∈
            (Submodule.span y.Ψ (Set.range b) : Set (Fin r → y.Ψ)) := Submodule.subset_span ⟨_, rfl⟩
        rw [h] at hj
        exact hb.ne_zero _ hj
  · rintro P P' ⟨m, b, U, hb, hsp, hsh, hU, rfl⟩ ⟨m', b', U', hb', hsp', hsh', hU', rfl⟩
    have hs : Submodule.span y.Ψ (Set.range b') = Submodule.span y.Ψ (Set.range b) :=
      SetLike.coe_injective (hsp'.trans hsp.symm)
    have hm : m' = m := by
      have h1 := finrank_span_eq_card hb
      have h2 := finrank_span_eq_card hb'
      rw [hs, h1] at h2
      simpa using h2.symm
    subst hm
    refine ⟨by rw [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim], fun k => ?_⟩
    let δ : y.Ψ →+ y.Ψ :=
      { toFun := fun f => l⁻¹ • y.D f
        map_zero' := by simp
        map_add' := fun f g => by simp }
    refine norm_charpoly_coeff_sub_le_of_two_bases (μ0 / ‖l‖) (by positivity) δ (fun f g => ?_) (fun f => norm_inv_smul_derivation_le y l f)
      (normalisedShiftedNabla y x l).toAddMonoidHom (fun f v => normalisedShiftedNabla_smul y x l f v) b b' hb hb' hs U U' hU hU'
      (fun j => T_of_sh y x l hl0 (hsh j)) (fun j => T_of_sh y x l hl0 (hsh' j)) k
    change l⁻¹ • y.D (f * g) = (l⁻¹ • y.D f) * g + f * (l⁻¹ • y.D g)
    rw [Derivation.leibniz]
    simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    ring

end
end AbsoluteGrothendieck.DifferentialModuleFamily
