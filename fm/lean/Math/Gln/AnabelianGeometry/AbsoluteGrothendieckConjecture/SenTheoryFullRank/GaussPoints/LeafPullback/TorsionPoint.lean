import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.TaylorPullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.OpenImageStatement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)

theorem mem_tateAlgebraEqualRadius_of_coeff_le_one {g : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : MvPowerSeries (Fin g) Cp}
    (hf : ∀ I, ‖coeff I f‖ ≤ 1) : f ∈ tateAlgebraEqualRadius Cp g r := by
  show MvPowerSeries.IsRestricted _ _
  have ht := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.radPow_tendsto (g := g) (rh := fun _ => r) (fun _ => ⟨hr0, hr1⟩)
  refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂
    (fun _ => hr0) t).le) (fun t => ?_) ht
  calc ‖coeff t f‖ * t.prod (fun i e => (fun _ : Fin g => r) i ^ e)
      ≤ 1 * t.prod (fun i e => (fun _ : Fin g => r) i ^ e) :=
        mul_le_mul_of_nonneg_right (hf t) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (fun _ => hr0) t).le
    _ = _ := one_mul _

theorem exists_torsion_point_openImageTaylorOfPullback {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} (hP : openImagePullbackDerivationFacts O Y th)
    (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ} (hn : L.n0 ≤ n) :
    ∃ (z : Fin (d + 1 + e) → ℂ_[p]) (N : ℕ),
      (∀ i, constantCoeff (openImageTaylorOfPullback O Y χ n (X i)) = O.io (z i)) ∧
      ∀ i, (1 + z i) ^ (p ^ N) = 1 := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨hρ0, hρ1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (Y.rho_mem n)
  have key : ∀ i : Fin (d + 1 + e), ∃ (zi : ℂ_[p]) (M : ℕ),
      constantCoeff (openImageTaylorOfPullback O Y χ n (X i)) = O.io zi ∧ (1 + zi) ^ (p ^ M) = 1 := by
    intro i
    set a : padicRationalSpace p S.h := Pi.single (Fin.cast O.hh.symm i) 1 with ha
    have ha0 : a ∈ S.lat 0 := by
      intro l
      rw [pow_zero]
      rcases eq_or_ne l (Fin.cast O.hh.symm i) with hl | hl
      · rw [ha, hl, Pi.single_eq_same, norm_one]
      · rw [ha, Pi.single_eq_of_ne hl, norm_zero]; exact zero_le_one
    have hua : Y.ua a ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := mem_tateAlgebraEqualRadius_of_coeff_le_one hρ0 hρ1 (Y.unit_integral a ha0)
    have hC : (C (-1 : Cp) : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := MvPowerSeries.isRestricted_C _ _
    set ζ : Cp := χ (((p : ℚ_[p]) ^ n)⁻¹ • a) with hζ
    have hconst : constantCoeff (openImageTaylorOfPullback O Y χ n (X i)) = ζ - 1 := by
      have e1 : openImageTaylorOfPullback O Y χ n (X i) = leafTaylorMap Y χ n (Y.ua a + C (-1)) := by
        unfold openImageTaylorOfPullback
        rw [hP.map_X, map_neg, map_one, ← sub_eq_add_neg]
      rw [e1, leafTaylorMap_add Y χ hχ hn hua hC, map_add, leafTaylorMap_C Y χ hχ hn, constantCoeff_C]
      have e2 : constantCoeff (leafTaylorMap Y χ n (Y.ua a)) = ζ := by
        unfold leafTaylorMap
        rw [AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ, Y.levelRestriction_unit n hn a ha0, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom_mono, map_mul,
          map_mul, constantCoeff_C, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.cc_expLin, map_one, mul_one, mul_one]
      rw [e2, ← sub_eq_add_neg]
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
    obtain ⟨zi, hzi⟩ := (O.memIffMemRangeEmbedding (ζ - 1)).1 (S.C.sub_mem hζC S.C.one_mem)
    refine ⟨zi, M, by rw [hconst, hzi], ?_⟩
    apply O.io.injective
    rw [map_pow, map_add, map_one, hzi, add_sub_cancel, hζM]
  choose zf Mf hzf using key
  refine ⟨zf, ∑ i, Mf i, fun i => (hzf i).1, fun i => ?_⟩
  have hle : Mf i ≤ ∑ j, Mf j := Finset.single_le_sum (f := Mf) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  rw [← Nat.add_sub_cancel' hle, pow_add, pow_mul, (hzf i).2, one_pow]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
