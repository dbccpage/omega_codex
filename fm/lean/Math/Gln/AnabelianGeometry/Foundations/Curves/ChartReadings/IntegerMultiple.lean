import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DualBasesStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.FinitePointsStatement
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.Existence
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.Reduction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXRG
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}
  (X : ModelInDiscsAtInfinity M τ S.C) (a' : Pic Ω F →+ Pic Ω F)
def CompHasMultipleInModule (J : CoverHom E S) : Prop := ∃ j' ∈ InducedHomLattice X E, ∃ N ≠ (0 : ℤ), ∀ y z z', X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (a' ∘ y) z' → j' z = N • J z'
theorem compHasMultipleInModule_zero : CompHasMultipleInModule E X a' 0 :=
  ⟨0, zero_mem _, 1, one_ne_zero, fun y z z' _ _ => by simp⟩
theorem zsmul_add_zsmul_hom_apply (j₁ j₂ : CoverHom E S) (N₁ N₂ : ℤ) (z : S.Z) : (N₂ • j₁ + N₁ • j₂) z = N₂ • j₁ z + N₁ • j₂ z := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
theorem zsmul_zsmul_add_eq_mul_zsmul_add (x y : E.toSv.Z) (N₁ N₂ : ℤ) : N₂ • N₁ • x + N₁ • N₂ • y = (N₁ * N₂) • (x + y) := by
  rw [smul_add, smul_smul, smul_smul, mul_comm N₂ N₁]
theorem compHasMultipleInModule_add {J₁ J₂ : CoverHom E S} (h₁ : CompHasMultipleInModule E X a' J₁) (h₂ : CompHasMultipleInModule E X a' J₂) : CompHasMultipleInModule E X a' (J₁ + J₂) := by
  obtain ⟨j₁, hj₁, N₁, hN₁, e₁⟩ := h₁
  obtain ⟨j₂, hj₂, N₂, hN₂, e₂⟩ := h₂
  have m1 : N₂ • j₁ ∈ InducedHomLattice X E := zsmul_mem hj₁ N₂
  have m2 : N₁ • j₂ ∈ InducedHomLattice X E := zsmul_mem hj₂ N₁
  have m3 : N₁ * N₂ ≠ 0 := mul_ne_zero hN₁ hN₂
  refine ⟨N₂ • j₁ + N₁ • j₂, add_mem m1 m2, N₁ * N₂, m3, fun y z z' hy hy' => ?_⟩
  rw [zsmul_add_zsmul_hom_apply, e₁ y z z' hy hy', e₂ y z z' hy hy', LinearMap.add_apply, zsmul_zsmul_add_eq_mul_zsmul_add]
theorem compHasMultipleInModule_zsmul (c : ℤ) {J : CoverHom E S} (h : CompHasMultipleInModule E X a' J) : CompHasMultipleInModule E X a' (c • J) := by
  obtain ⟨j, hj, N, hN, e⟩ := h
  refine ⟨c • j, zsmul_mem hj _, N, hN, fun y z z' hy hy' => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.smul_apply, e y z z' hy hy', smul_comm]
theorem compHasMultipleInModule_comp (G : Module.End ℚ_[l] E.toSv.Z) (hG : ∀ j ∈ InducedHomLattice X E, G ∘ₗ j ∈ InducedHomLattice X E) {J : CoverHom E S} (h : CompHasMultipleInModule E X a' J) :
    CompHasMultipleInModule E X a' (G ∘ₗ J) := by
  obtain ⟨j, hj, N, hN, e⟩ := h
  refine ⟨G ∘ₗ j, hG j hj, N, hN, fun y z z' hy hy' => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e y z z' hy hy', map_zsmul]
theorem compHasMultipleInModule_of_zsmul {N' : ℤ} (hN' : N' ≠ 0) {J : CoverHom E S} (h : CompHasMultipleInModule E X a' (N' • J)) : CompHasMultipleInModule E X a' J := by
  obtain ⟨j, hj, N, hN, e⟩ := h
  refine ⟨j, hj, N * N', mul_ne_zero hN hN', fun y z z' hy hy' => ?_⟩
  rw [e y z z' hy hy', LinearMap.smul_apply, smul_smul]
theorem compHasMultipleInModule_sum {ι : Type} (s : Finset ι) (g : ι → CoverHom E S) (h : ∀ i ∈ s, CompHasMultipleInModule E X a' (g i)) : CompHasMultipleInModule E X a' (∑ i ∈ s, g i) :=
  Finset.sum_induction g (CompHasMultipleInModule E X a') (fun _ _ => compHasMultipleInModule_add E X a') (compHasMultipleInModule_zero E X a') h
end PXRG
theorem everyReadingPreservesModule_of (hb : PartsHaveDualBases) (hg : ReadingQuaternionReduction) (hI : StableUnderQuaternions) (hc : ReadingForFinitelyManyPoints) (h3 : G3) (hy : Y0) : EveryReadingPreservesModule := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε a' M k₁ hA hS hCo hk hs
  have hbi : ∀ i, ∃ (n : ℕ) (u u' : Fin n → PtL a (M.Fb i)) (N : ℕ), IsDualBasisOfMaps a Set.univ Set.univ u u' N :=
    fun i => hb l Ω κ F b a ε M i hS
  choose n u u' N hD using hbi
  obtain ⟨T, hTf, hT⟩ := hc l Ω κ F b k τ a ε a' M k₁ hA hS hCo hk hs n u'
  refine ⟨T, hTf, fun t h hav hsame => ?_⟩
  obtain ⟨k₀, hk0, hk⟩ := hT t h hav hsame
  refine ⟨k₀, hk0, fun k' ρ f R _ P E hk' r S X i v J hJ => ?_⟩
  obtain ⟨_, hG⟩ := h3 l Ω κ b a ε E.ok.1 E.ok.2.1
  obtain ⟨B, iB, aB, ⟨Y⟩⟩ := (hG k' ρ f R P).2 E
  obtain ⟨U⟩ := hy l f r k' ρ R Ω κ F B P b a ε E Y {M with t := t, ff := h} τ S X
  obtain ⟨N', c, Js, hN', hJs, heq⟩ := hg l f r k' ρ R Ω κ F B P b a ε E Y {M with t := t, ff := h} τ S X U i (n i) (u i) (u' i) (N i) (hD i) v J hJ
  have hs' : ∀ s, CompHasMultipleInModule E X a' (Js s) := fun s => hk k' ρ f R P E hk' r S X i s (Js s) (hJs s)
  have hI0 := hI l f r k' ρ R Ω κ F B P b a ε E Y {M with t := t, ff := h} τ S X U 0
  have hI1 := hI l f r k' ρ R Ω κ F B P b a ε E Y {M with t := t, ff := h} τ S X U 1
  have hI01 : ∀ j ∈ InducedHomLattice X E, (Y.I 0 * Y.I 1) ∘ₗ j ∈ InducedHomLattice X E := fun j hj => by
    have e : (Y.I 0 * Y.I 1) ∘ₗ j = Y.I 0 ∘ₗ (Y.I 1 ∘ₗ j) := by ext x; rfl
    rw [e]
    exact hI0 _ (hI1 j hj)
  show CompHasMultipleInModule E X a' J
  apply compHasMultipleInModule_of_zsmul E X a' hN'
  rw [heq]
  apply compHasMultipleInModule_sum
  intro s _
  refine compHasMultipleInModule_add E X a' (compHasMultipleInModule_add E X a' (compHasMultipleInModule_add E X a' (compHasMultipleInModule_zsmul E X a' _ (hs' s)) ?_) ?_) ?_
  · exact compHasMultipleInModule_zsmul E X a' _ (compHasMultipleInModule_comp E X a' _ hI0 (hs' s))
  · exact compHasMultipleInModule_zsmul E X a' _ (compHasMultipleInModule_comp E X a' _ hI1 (hs' s))
  · exact compHasMultipleInModule_zsmul E X a' _ (compHasMultipleInModule_comp E X a' _ hI01 (hs' s))
theorem chartsReadGeneratorsInto_of₂ (hM3 : M3) (hD1 : D1) (hC1 : C1) (h3 : G3) (hy : Y0) (hb : PartsHaveDualBases) (hg : ReadingQuaternionReduction) (hI : StableUnderQuaternions) (hc : ReadingForFinitelyManyPoints) : ChartsReadGeneratorsInto :=
  chartsReadGeneratorsInto_of hM3 (chartHasReading_of hD1 hC1) (everyReadingPreservesModule_of hb hg hI hc h3 hy)
end PadicSections.G.LocalCurveModels
