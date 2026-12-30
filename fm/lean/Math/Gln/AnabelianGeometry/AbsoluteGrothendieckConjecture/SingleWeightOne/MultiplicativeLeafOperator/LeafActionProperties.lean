import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeibnizIdentity

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  (Y : leafFunctionData S L) {a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]}

theorem act_mul_of_actsBySubstitution₂ (hY : ActsBySubstitution Y a) (σ : padicInertiaSubgroup p) (f f' : S.PS) :
    Y.act σ (f * f') = Y.act σ f * Y.act σ f' := by
  rw [hY σ, hY σ, hY σ]
  unfold semilinearSeriesAction
  rw [map_mul, subst_mul (hasSubst_of_constantCoeff_zero (PzC_const (rankOneBaseCp p).ι a σ))]

theorem act_mem_tateAlgebraEqualRadius₂ (hY : ActsBySubstitution Y a) {c : ℂ_[p]} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    (σ : padicInertiaSubgroup p) (f : S.PS) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) :
    Y.act σ f ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  set U1 : padicInertiaSubgroup p → Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g) := fun _ => 1 with hU1
  have hv := scaledCoeffFamily_c0 c hc (f := fun _ : Fin 1 => f) (fun _ => hf)
  have e := leafModuleAct_sequenceToTateSeries Y hY U1 c hc σ (scaledCoeffFamily c (fun _ : Fin 1 => f))
  rw [sequenceToTateSeries_scaledCoeffFamily c hc, hU1, leafModuleMatrix_one] at e
  have e2 : cocycleTwistedAction₂ Y (fun _ => (1 : Matrix (Fin 1) (Fin 1) S.PS)) σ (fun _ : Fin 1 => f) =
      fun _ => Y.act σ f := by
    unfold cocycleTwistedAction₂; rw [Matrix.one_mulVec]
  rw [e2] at e
  have := congrFun e 0
  rw [this]
  exact sequenceToTateSeries_mem c hc (rho_c0 one_pos a U1 c hc0 hc1 σ hv).1 0

theorem eig_memU (hY : ActsBySubstitution Y a) {c : ℂ_[p]} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)) (σ : padicInertiaSubgroup p)
    (v : Fin R → S.PS) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) (i : Fin R) :
    cocycleTwistedAction₂ Y (leafModuleMatrix U) σ v i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hu := scaledCoeffFamily_c0 c hc hv
  have e := leafModuleAct_sequenceToTateSeries Y hY U c hc σ (scaledCoeffFamily c v)
  rw [sequenceToTateSeries_scaledCoeffFamily c hc] at e
  rw [e]
  exact sequenceToTateSeries_mem c hc (rho_c0 hR a U c hc0 hc1 σ hu).1 i

theorem leaf_monomial_mul_monomial (a b : padicRationalSpace p S.h) (f f' : S.PS) :
    S.mono a f * S.mono b f' = S.mono (a + b) (f * f') := by
  unfold W4Base.mono
  rw [← map_mul, AddMonoidAlgebra.single_mul_single]

theorem inertia_smul_p_pow_inv (σ : padicInertiaSubgroup p) (m : ℕ) :
    σ • (((p : ℂ_[p]) ^ m)⁻¹) = ((p : ℂ_[p]) ^ m)⁻¹ := by
  show (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) ((p : ℂ_[p]) ^ m)⁻¹ = _
  rw [map_inv₀, map_pow, map_natCast]

theorem semilinearActPowerSeries_C_mul_X₂ (σ : padicInertiaSubgroup p) (m : ℕ) (k : Fin S.g) :
    S.semilinearActPowerSeries σ (C (((p : ℂ_[p]) ^ m)⁻¹) * X k) =
      C (S.ι (S.chi σ : ℤ_[p]) ^ (if k = 0 then 1 else 0)) * (C (((p : ℂ_[p]) ^ m)⁻¹) * X k) := by
  ext I
  show S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I (C (((p : ℂ_[p]) ^ m)⁻¹) * X k) = _
  rw [coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X]
  split_ifs with hI hk hk
  · subst hI; subst hk
    simp [inertia_smul_p_pow_inv]
  · subst hI
    simp [inertia_smul_p_pow_inv, hk]
  · simp only [mul_zero]
    show _ * (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) 0 = 0
    rw [(MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ).map_zero, mul_zero]
  · simp only [mul_zero]
    show _ * (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) 0 = 0
    rw [(MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ).map_zero, mul_zero]

theorem act_leaf_coordinates_eigen {e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e))}
    {c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]} {up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])}
    (hB : isBaseBuiltFromLattice p e act c0 up S) (hY : ActsBySubstitution Y a) (σ : padicInertiaSubgroup p) :
    Y.act σ Y.sF = C (S.ι (inertiaCyclotomicCharVal p σ)) * Y.sF ∧ ∀ l, Y.act σ (Y.uF l) = Y.uF l := by
  obtain ⟨-, -, hchi, -, -⟩ := hB
  set m := L.n0 with hm
  have hmn : L.n0 ≤ m := le_rfl
  obtain ⟨hr1, hr2, b, hb⟩ := Y.rho_mem m
  have hb0 : 0 < ‖b‖ := by
    rw [hb]
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr1
  have hb1 : ‖b‖ < 1 := by rw [hb]; exact hr2
  have hrad : Y.rho m ∈ admissibleNormRadii ℂ_[p] p := Y.rho_mem m
  have hχ : S.ι (S.chi σ : ℤ_[p]) = S.ι (inertiaCyclotomicCharVal p σ) := by rw [hchi σ]
  have hact0 : S.act σ 0 = 0 := map_zero _
  have key : ∀ (k : Fin S.g) (F : S.PS), F ∈ tateAlgebraEqualRadius ℂ_[p] S.g (Y.rho m) →
      Y.jt m F = S.mono 0 (C (((p : ℂ_[p]) ^ m)⁻¹) * X k) →
      Y.act σ F = C (S.ι (S.chi σ : ℤ_[p]) ^ (if k = 0 then 1 else 0)) * F := by
    intro k F hF hjt
    have hσF : Y.act σ F ∈ tateAlgebraEqualRadius ℂ_[p] S.g (Y.rho m) := by
      rw [← hb]; exact act_mem_tateAlgebraEqualRadius₂ Y hY hb0 hb1 σ F (by rw [hb]; exact hF)
    have hCF : C (S.ι (S.chi σ : ℤ_[p]) ^ (if k = 0 then 1 else 0)) * F ∈
        tateAlgebraEqualRadius ℂ_[p] S.g (Y.rho m) := Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₄ _) hF
    rw [← Y.k_levelRestriction m hmn _ hσF, ← Y.k_levelRestriction m hmn _ hCF, ← Y.jt_act m hmn σ F hF, hjt, L.actA_mono,
      hact0, semilinearActPowerSeries_C_mul_X₂, Y.jt_mul m hmn _ (C_mem_tateAlgebraEqualRadius₄ _) _ hF, Y.jt_C m hmn, hjt,
      leaf_monomial_mul_monomial, zero_add]
  refine ⟨?_, fun l => ?_⟩
  · have := key 0 Y.sF (Y.leafCoord_mem _ hrad) (Y.levelRestriction_leafCoord m hmn)
    rw [this, if_pos rfl, pow_one, hχ]
  · have := key (Fin.succ l) (Y.uF l) (Y.leafFunctionMem _ hrad l) (Y.levelRestriction_transverseCoord m hmn l)
    rw [this, if_neg (Fin.succ_ne_zero l), pow_zero, map_one, one_mul]

theorem eig_chi {e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e))}
    {c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]} {up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])}
    (hB : isBaseBuiltFromLattice p e act c0 up S) :
    Tendsto (fun σ : padicInertiaSubgroup p => ‖S.ι (inertiaCyclotomicCharVal p σ - 1)‖) (𝓝 1) (𝓝 0) ∧
      ∀ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ ≠ 1 → S.ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0 := by
  obtain ⟨-, -, hchi, hι, -⟩ := hB
  have hn : ∀ x : ℤ_[p], ‖S.ι x‖ = ‖x‖ := fun x => by
    rw [hι]; exact AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm x
  refine ⟨?_, fun σ hσ h0 => ?_⟩
  · simp only [hn]
    have hc : Continuous fun σ : padicInertiaSubgroup p => inertiaCyclotomicCharVal p σ := by
      have := S.chi_cont
      simp only [hchi] at this
      exact this
    have ht := ((hc.sub (continuous_const (y := (1 : ℤ_[p])))).norm).tendsto 1
    simpa [inertiaCyclotomicCharVal] using ht
  · have := hn (inertiaCyclotomicCharVal p σ - 1)
    rw [h0, norm_zero] at this
    exact hσ (sub_eq_zero.1 (norm_eq_zero.1 this.symm))

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
