import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.SphericalHeckePolynomial
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

set_option linter.unusedVariables false
noncomputable section
namespace DerivedPatching.U
namespace UnramifiedLiftingTheorem
theorem lifting_theorem_unramified (hS : PGLTwoSystemExists) (hi : A2i) (h2 : WeightZeroLiftingTheorem) (hO : B.OccurrenceTorsionToComplex₂) (hE : B.ClassEigenvaluesIntegral) (hSu : A.WeightZeroSetupExists) (hC : A.Core) :
    ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ) (U : Set (Ideal Zb))
      (π' : AutomorphicRepresentationsGL.Cusp F (Fin 2)) (R : Rep 2 (Ol l)) Tp, ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.LargeUnramifiedSplitPrime C l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → ModularityOverCMFields.IsLiftingTarget F U R → ModularityOverCMFields.Lev U π' →
      ModularityOverCMFields.HeckeCongruentResidual ι B U π' (red R) → BoundPlaceInput ι B U π' R Tp →
      ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin 2), ModularityOverCMFields.Lev U π ∧ ∀ P hP, ModularityOverCMFields.Cmp l F B U P → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι F P R (TotallyRealModularity.hp2 π P hP) := by
  obtain ⟨C₁, h2⟩ := h2
  obtain ⟨C₂, hC⟩ := hC
  refine ⟨C₁ + C₂ + 11, ?_⟩
  intro l _ F _ ι B U π' R Tp bs lrg lv tg lev cg hq
  have l1 := largeUnramifiedSplitPrime_mono (by omega : C₁ ≤ _) lrg
  have l2 := largeUnramifiedSplitPrime_mono (by omega : C₂ ≤ _) lrg
  have l11 := largeUnramifiedSplitPrime_mono (by omega : 11 ≤ _) lrg
  have l5 := largeUnramifiedSplitPrime_mono (by omega : 5 ≤ _) lrg
  refine core bs lv tg lev cg hS hi Tp hq (fun D und => ?_)
    (fun E D ϖ Y Y' a u j f c => hO l E ι F D _ ϖ Y Y' a u j f bs l5 c)
    (fun D ϖ Y' u j hϖ e => hE l ι F D _ ϖ Y' u j bs l5 hϖ e) (fun D ϖ E₁ und hϖ fs => ?_)
  · obtain ⟨δ, E₀, f₀, t₀⟩ := h2 l F B U D R bs l1 lv und tg
    exact ⟨δ, E₀, f₀, fun E h f o q N m Q cU c ϖ a Y ok tm ch pr => t₀ E q N m Q cU c ϖ a Y h f o ok tm ch pr⟩
  · obtain ⟨E, T, τ, ζ, cU, a₀, hle, su⟩ := hSu l F B U D R E₁ ϖ bs l11 lv und tg hϖ fs
    exact ⟨E, T, a₀, hle, su.residualCondition, su.trc, fun δ Y₀ u₀ u t => hC l E F B U D T R τ ζ cU ϖ a₀ δ Y₀ u₀ u l2 su t⟩
theorem lifting_input_trivial {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {B : Finset ℕ} {U : Set (Ideal Zb)}
    {π' : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {R : Rep 2 (Ol l)} (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (tg : ModularityOverCMFields.IsLiftingTarget F U R) :
    BoundPlaceInput ι B U π' R fun _ _ => True :=
  ⟨fun D ϖ Y u j und hϖ a b c hr _ e => ho l F ι B U D ϖ Y (red R) u j bs lv und hϖ a b c
    (fun g hg => ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (tg.det g hg)) hr e, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
end UnramifiedLiftingTheorem
open UnramifiedLiftingTheorem

theorem A.lift1M (hS : PGLTwoSystemExists) (hi : A2i) (ho : A2o) (h2 : WeightZeroLiftingTheorem) (hO : B.OccurrenceTorsionToComplex₂) (hE : B.ClassEigenvaluesIntegral) (hSu : A.WeightZeroSetupExists) (hC : A.Core) :
    ModularityOverCMFields.Lift1U := by
  obtain ⟨C, h⟩ := lifting_theorem_unramified hS hi h2 hO hE hSu hC
  refine ⟨C, fun l _ F _ ι B U π' R bs lrg lv tg lev cg tmp has => h l F ι B U π' R
    (fun D u => IsTemperedAtSomePlace D fun w => ι (u w : Ql l)) bs lrg lv tg lev cg ⟨fun D ϖ Y u j und hϖ a b c hr tp e =>
      ho l F ι B U D ϖ Y (red R) u j bs lv und hϖ a b c (fun g hg => ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (tg.det g hg)) hr tp e, ?_, ?_⟩⟩
  · intro D u₀ und hu₀
    obtain ⟨w, hw, -⟩ := PrimesOverSamePlace.ex_place bs lv B ∅
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w
    obtain ⟨t, ht, hq⟩ := tmp P o.1 (lev.2.1 P o.1 (hw P o).2.1)
    refine ⟨⟨w, hw⟩, PrimesOverSamePlace.not_D und hw, t, by show ι (u₀ ⟨w, hw⟩ : Ql l) = _; rw [hu₀ ⟨w, hw⟩ P o, ht, neg_neg], ?_⟩
    rwa [TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ o] at hq
  · intro D u und hu
    obtain ⟨P, hP, cP, hb⟩ := has
    have o : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt F P hP).v P := ⟨hP, rfl⟩
    have hw := PrimesOverSamePlace.mem_heckePolynomialComparisonPlaces bs lv o cP
    obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
    obtain ⟨a, ha, hq⟩ := hb φ f
    refine ⟨⟨_, hw⟩, PrimesOverSamePlace.not_D und hw, a, ?_, ?_⟩
    · show ι (u ⟨_, hw⟩ : Ql l) = (a : ℂ)
      rw [hu ⟨_, hw⟩ P φ o f, ha]
    · exact hq.trans_eq (congrArg (fun n : ℕ => 4 * (n : ℝ)) (TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ o))

theorem A.lift0M (hS : PGLTwoSystemExists) (hi : A2i) (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (h2 : WeightZeroLiftingTheorem) (hO : B.OccurrenceTorsionToComplex₂) (hE : B.ClassEigenvaluesIntegral) (hSu : A.WeightZeroSetupExists) (hC : A.Core) :
    ModularityOverCMFields.Lift0U := by
  obtain ⟨C, h⟩ := lifting_theorem_unramified hS hi h2 hO hE hSu hC
  exact ⟨C, fun l _ F _ ι B U π' R bs lrg lv tg lev cg =>
    h l F ι B U π' R _ bs lrg lv tg lev cg (lifting_input_trivial ho bs lv tg)⟩
end DerivedPatching.U

namespace DerivedPatching
theorem A.lift0M (hS : PGLTwoSystemExists) (hi : A2i) (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (h2 : LocalGlobalTorsionTheorem) (hO : B.OccurrenceTorsionToComplex) (hE : B.EigenvaluesAreAlgebraicIntegers) (hSu : A.LiftingSetupExists) (hC : A.Core) :
    ModularityOverCMFields.Lift := by
  obtain ⟨C₁, h2⟩ := h2
  obtain ⟨C₂, hC⟩ := hC
  refine ⟨C₁ + C₂ + 11, ?_⟩
  intro l _ F _ ι B U π' R bs lrg lv tg lev cg
  have l1 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₁ ≤ _) lrg
  have l2 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₂ ≤ _) lrg
  have l11 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 11 ≤ _) lrg
  have l5 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 5 ≤ _) lrg
  refine DerivedPatching.U.UnramifiedLiftingTheorem.core bs lv tg lev cg hS hi _ (DerivedPatching.U.UnramifiedLiftingTheorem.lifting_input_trivial ho bs lv tg) (fun D und => ?_)
    (fun E D ϖ Y Y' a u j f c => hO l E ι F D _ ϖ Y Y' a u j f bs l5 c)
    (fun D ϖ Y' u j hϖ e => hE l ι F D _ ϖ Y' u j bs l5 hϖ e) (fun D ϖ E₁ und hϖ fs => ?_)
  · obtain ⟨δ, E₀, f₀, t₀⟩ := h2 l F B U D R bs l1 lv und tg
    exact ⟨δ, E₀, f₀, fun E h f o q N m Q cU c ϖ a Y ok tm ch pr => t₀ E q N m Q cU c ϖ a Y h f o ok tm ch pr⟩
  · obtain ⟨E, T, τ, ζ, cU, a₀, hle, su⟩ := hSu l F B U D R E₁ ϖ bs l11 lv und tg hϖ fs
    exact ⟨E, T, a₀, hle, su.residualCondition, su.trc, fun δ Y₀ u₀ u t => hC l E F B U D T R τ ζ cU ϖ a₀ δ Y₀ u₀ u l2 su t⟩
end DerivedPatching
