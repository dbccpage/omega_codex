import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.JetEigenvectors.TaylorPullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.JetsCore
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Pullback


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.J AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}
    {O : openImageBaseOver d' e' act' c' up' S} {Y : leafFunctionData S L}
    {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]} {mz : ℕ}

theorem torsionCosetPullback_mem_and_gaussNorm_le (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ mz) = 1) {n m : ℕ}
    (hm : Y.rho n ≤ torsionPointRadius p m) (hzm : ∀ i, ‖ze i - 1‖ ≤ torsionPointRadius p m) {f : padicComplexPowerSeries p h}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p m)) :
    torsionCosetPullback O Y q ze f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => Y.rho n) (torsionCosetPullback O Y q ze f) ≤
        polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p m) f := by
  obtain ⟨_, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) m)
  have hρ0 : 0 < Y.rho n := (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (Y.rho_mem n)).1
  exact gaussNorm_torsionCosetPullback_le hq hze hρ0 hm hr1 hzm hf

theorem powerSeriesRingMapHyp_taylorJetComp_pullback (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ mz) = 1)
    (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ} (hn : L.n0 ≤ n) {m : ℕ}
    (hm : Y.rho n ≤ torsionPointRadius p m) (hzm : ∀ i, ‖ze i - 1‖ ≤ torsionPointRadius p m) (z : Fin h → ℂ_[p])
    (hz : ∀ i, constantCoeff (taylorJetComp Y (torsionCosetPullback O Y q ze) χ n (X i)) = O.io (z i)) :
    powerSeriesRingMapHyp (torsionPointRadius p m) O.io z (taylorJetComp Y (torsionCosetPullback O Y q ze) χ n) := by
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) m)
  have hconst : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p m),
      ‖constantCoeff (taylorJetComp Y (torsionCosetPullback O Y q ze) χ n f)‖ ≤
        polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p m) f :=
    fun f hf => (leafTaylorMap_const Y χ hχ hn (torsionCosetPullback_mem_and_gaussNorm_le hq hze hm hzm hf).1).trans
      (torsionCosetPullback_mem_and_gaussNorm_le hq hze hm hzm hf).2
  refine ⟨hr0, hr1, O.io_norm, ?_, ?_, ?_, hconst, hz, ?_⟩
  · intro f hf f' hf'
    simp only [taylorJetComp]
    rw [torsionCosetPullback_add hq hr0 hzm hf hf', leafTaylorMap_add Y χ hχ hn (torsionCosetPullback_mem_and_gaussNorm_le hq hze hm hzm hf).1
      (torsionCosetPullback_mem_and_gaussNorm_le hq hze hm hzm hf').1]
  · intro f hf f' hf'
    simp only [taylorJetComp]
    rw [torsionCosetPullback_mul hq hr0 hzm hf hf', leafTaylorMap_mul Y χ hχ hn (torsionCosetPullback_mem_and_gaussNorm_le hq hze hm hzm hf).1
      (torsionCosetPullback_mem_and_gaussNorm_le hq hze hm hzm hf').1]
  · intro a
    simp only [taylorJetComp]
    rw [P_C hq, leafTaylorMap_C Y χ hχ hn]
  · intro i
    rw [← O.io_norm, ← hz i]
    have h := hconst (X i) (X_mem_tateAlgebraEqualRadius₃ _ i)
    rwa [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X (fun _ => hr0) i] at h

theorem exists_torsionPoint_taylorJetComp_pullback (hq : preservesLattice q) (hze : ∀ i, ze i ^ (p ^ mz) = 1)
    (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ} (hn : L.n0 ≤ n) {m : ℕ}
    (hzm : ∀ i, ‖ze i - 1‖ ≤ torsionPointRadius p m) :
    ∃ (z : Fin h → ℂ_[p]) (N : ℕ),
      (∀ i, constantCoeff (taylorJetComp Y (torsionCosetPullback O Y q ze) χ n (X i)) = O.io (z i)) ∧
      ∀ i, (1 + z i) ^ (p ^ N) = 1 := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨hr0, -⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) m)
  obtain ⟨hρ0, hρ1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (Y.rho_mem n)
  have key : ∀ i : Fin h, ∃ (zi : ℂ_[p]) (M : ℕ),
      constantCoeff (taylorJetComp Y (torsionCosetPullback O Y q ze) χ n (X i)) = O.io zi ∧
        (1 + zi) ^ (p ^ M) = 1 := by
    intro i
    set a : padicRationalSpace p S.h := cg_b O q i with ha
    have ha0 : a ∈ S.lat 0 := b_lat O hq i
    have hua : Y.ua a ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₄ hρ0 hρ1 (Y.unit_integral a ha0)
    have hCz : (C (O.io (ze i)) : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      MvPowerSeries.isRestricted_C _ _
    have hC : (C (-1 : Cp) : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := MvPowerSeries.isRestricted_C _ _
    have hm1 : C (O.io (ze i)) * Y.ua a ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := Subring.mul_mem _ hCz hua
    set ζ : Cp := χ (((p : ℚ_[p]) ^ n)⁻¹ • a) with hζ
    have e2 : constantCoeff (leafTaylorMap Y χ n (Y.ua a)) = ζ := by
      unfold leafTaylorMap
      rw [AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ, Y.levelRestriction_unit n hn a ha0, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom_mono, map_mul,
        map_mul, constantCoeff_C, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_expLin, map_one, mul_one, mul_one]
    have hconst : constantCoeff (taylorJetComp Y (torsionCosetPullback O Y q ze) χ n (X i)) =
        O.io (ze i) * ζ - 1 := by
      have e1 : taylorJetComp Y (torsionCosetPullback O Y q ze) χ n (X i) =
          leafTaylorMap Y χ n (C (O.io (ze i)) * Y.ua a + C (-1)) := by
        unfold taylorJetComp
        rw [P_X hq hr0 hzm i, map_neg, map_one, ← sub_eq_add_neg]
      rw [e1, leafTaylorMap_add Y χ hχ hn hm1 hC, leafTaylorMap_mul Y χ hχ hn hCz hua, map_add, map_mul,
        leafTaylorMap_C Y χ hχ hn, leafTaylorMap_C Y χ hχ hn, constantCoeff_C, constantCoeff_C, e2,
        ← sub_eq_add_neg]
    obtain ⟨M, hM⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.T_exists S (((p : ℚ_[p]) ^ n)⁻¹ • a)
    have hζM : ζ ^ (p ^ M) = 1 := by
      rw [hζ, ← AddChar.map_nsmul_eq_pow]
      apply hχ
      rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]
      exact hM
    have hζC : ζ ∈ S.C := by
      apply S.C_alg
      refine ⟨Polynomial.X ^ (p ^ M) - Polynomial.C 1,
        Polynomial.X_pow_sub_C_ne_zero (pow_pos hp.pos M) 1, ?_⟩
      simp [hζM]
    have hzeC : O.io (ze i) ∈ S.C := (O.memIffMemRangeEmbedding _).2 ⟨ze i, rfl⟩
    obtain ⟨zi, hzi⟩ := (O.memIffMemRangeEmbedding (O.io (ze i) * ζ - 1)).1
      (S.C.sub_mem (S.C.mul_mem hzeC hζC) S.C.one_mem)
    refine ⟨zi, M + mz, by rw [hconst, hzi], ?_⟩
    apply O.io.injective
    have hzeM : O.io (ze i) ^ (p ^ mz) = 1 := by rw [← map_pow, hze i, map_one]
    have e3 : O.io (ze i) ^ (p ^ (M + mz)) = 1 := by
      rw [pow_add, mul_comm (p ^ M), pow_mul, hzeM, one_pow]
    have e4 : ζ ^ (p ^ (M + mz)) = 1 := by rw [pow_add, pow_mul, hζM, one_pow]
    rw [map_pow, map_add, map_one, hzi, add_sub_cancel, mul_pow, e3, e4, one_mul]
  choose zf Mf hzf using key
  refine ⟨zf, ∑ i, Mf i, fun i => (hzf i).1, fun i => ?_⟩
  have hle : Mf i ≤ ∑ j, Mf j := Finset.single_le_sum (f := Mf) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  rw [← Nat.add_sub_cancel' hle, pow_add, pow_mul, (hzf i).2, one_pow]

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
