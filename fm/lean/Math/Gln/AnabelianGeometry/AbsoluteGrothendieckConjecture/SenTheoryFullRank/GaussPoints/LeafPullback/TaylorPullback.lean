import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.LeafTaylorMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.EigenvectorStatement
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

structure openImagePullbackDerivationFacts (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) : Prop where
  add : ∀ f f', openImagePadicComplexPullback O Y (f + f') = openImagePadicComplexPullback O Y f + openImagePadicComplexPullback O Y f'
  mul : ∀ f f', openImagePadicComplexPullback O Y (f * f') = openImagePadicComplexPullback O Y f * openImagePadicComplexPullback O Y f'
  map_C : ∀ a, openImagePadicComplexPullback O Y (C a) = C (O.io a)
  map_X : ∀ i, openImagePadicComplexPullback O Y (X i) = Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1
  gauss : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ {f : padicComplexPowerSeries p (d + 1 + e)},
    f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r →
    openImagePadicComplexPullback O Y f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (openImagePadicComplexPullback O Y f) ≤ polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => r) f
  E : ∀ f, openImagePadicComplexPullback O Y (senDerivation₂ p d e c th f) = Y.sF * Y.ds (openImagePadicComplexPullback O Y f)
  E_mem : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r,
    senDerivation₂ p d e c th f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) r

def openImageTaylorOfPullback (χ : AddChar (padicRationalSpace p S.h) Cp) (n : ℕ) (f : padicComplexPowerSeries p (d + 1 + e)) : S.PS :=
  leafTaylorMap Y χ n (openImagePadicComplexPullback O Y f)

theorem openImagePullback_mem_and_gaussNorm_le_rho {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} (hP : openImagePullbackDerivationFacts O Y th) {n m : ℕ} (hm : Y.rho n ≤ torsionPointRadius p m) {f : padicComplexPowerSeries p (d + 1 + e)}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)) :
    openImagePadicComplexPullback O Y f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => Y.rho n) (openImagePadicComplexPullback O Y f) ≤
        polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => torsionPointRadius p m) f := by
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) m)
  have hρ0 : 0 < Y.rho n := (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (Y.rho_mem n)).1
  obtain ⟨h1, h2⟩ := hP.gauss hr0 hr1 hf
  obtain ⟨h3, h4⟩ := tateAlgebraEqualRadius_mono_and_gaussNorm_le hρ0 hm h1
  exact ⟨h3, h4.trans h2⟩

theorem PhiHyp_of {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} (hP : openImagePullbackDerivationFacts O Y th) (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ}
    (hn : L.n0 ≤ n) {m : ℕ} (hm : Y.rho n ≤ torsionPointRadius p m) (z : Fin (d + 1 + e) → ℂ_[p])
    (hz : ∀ i, constantCoeff (openImageTaylorOfPullback O Y χ n (X i)) = O.io (z i)) :
    powerSeriesRingMapHyp (torsionPointRadius p m) O.io z (openImageTaylorOfPullback O Y χ n) := by
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) m)
  have hconst : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m),
      ‖constantCoeff (openImageTaylorOfPullback O Y χ n f)‖ ≤ polyradiusGaussNorm (fun _ : Fin (d + 1 + e) => torsionPointRadius p m) f :=
    fun f hf => (leafTaylorMap_const Y χ hχ hn (openImagePullback_mem_and_gaussNorm_le_rho O Y hP hm hf).1).trans
      (openImagePullback_mem_and_gaussNorm_le_rho O Y hP hm hf).2
  refine ⟨hr0, hr1, O.io_norm, ?_, ?_, ?_, hconst, hz, ?_⟩
  · intro f hf f' hf'
    simp only [openImageTaylorOfPullback]
    rw [hP.add, leafTaylorMap_add Y χ hχ hn (openImagePullback_mem_and_gaussNorm_le_rho O Y hP hm hf).1
      (openImagePullback_mem_and_gaussNorm_le_rho O Y hP hm hf').1]
  · intro f hf f' hf'
    simp only [openImageTaylorOfPullback]
    rw [hP.mul, leafTaylorMap_mul Y χ hχ hn (openImagePullback_mem_and_gaussNorm_le_rho O Y hP hm hf).1
      (openImagePullback_mem_and_gaussNorm_le_rho O Y hP hm hf').1]
  · intro a
    simp only [openImageTaylorOfPullback]
    rw [hP.map_C, leafTaylorMap_C Y χ hχ hn]
  · intro i
    rw [← O.io_norm, ← hz i]
    have h := hconst (X i) (X_mem_tateAlgebraEqualRadius₃ _ i)
    rwa [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X (fun _ => hr0) i] at h

theorem openImageTaylorOfPullback_E {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} (hP : openImagePullbackDerivationFacts O Y th)
    (χ : AddChar (padicRationalSpace p S.h) Cp) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ}
    (hn : L.n0 ≤ n) {m : ℕ} (hm : Y.rho n ≤ torsionPointRadius p m) {f : padicComplexPowerSeries p (d + 1 + e)}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p m)) :
    openImageTaylorOfPullback O Y χ n (senDerivation₂ p d e c th f) = X 0 * pderiv (R := Cp) 0 (openImageTaylorOfPullback O Y χ n f) := by
  simp only [openImageTaylorOfPullback]
  rw [hP.E, leafTaylorMap_sF_mul_ds Y χ hχ hn (openImagePullback_mem_and_gaussNorm_le_rho O Y hP hm hf).1]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
