import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.PrincipalSeriesExponent
open NumberField
namespace FunctorialityAllFields
open GT
def Two (k : CharactersWithLocalConditions.Fld) [NumberField k] : Prop := ∀ π : AutomorphicRepresentationsGL.UC k, π.1.1 = 2 → TotallyRealAndCMFunctoriality.Tempered π
theorem allRankTwoTempered_of_two (s : TotallyRealFunctoriality.SmallExponentRigidity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (H : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], Two k) (K : Type) [Field K] [NumberField K] :
    AllRankTwoTempered K := by
  let f : K →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let σ : K ≃+* f.fieldRange := (AlgEquiv.ofInjectiveField f).toRingEquiv
  have : NumberField f.fieldRange := NumberField.of_ringEquiv K _ σ
  exact Tr.allRankTwoTempered_transfer σ.symm (allRankTwoTempered_of_rank_two_tempered s S _ (H _))
theorem allRankTwoTempered_of_two₂ (H : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], Two k) (K : Type) [Field K] [NumberField K] : AllRankTwoTempered K :=
  have co := AutomorphicTensorProduct.hasCoh AutomorphicTensorProduct.etCoh
  allRankTwoTempered_of_two (smfCoh co) (schCoh co) H K
theorem eight {K : Type} [Field K] [NumberField K] (h : AllRankTwoTempered K) :
    (Ramanujan K ∧ RamanujanAll K ∧ SelbergReal K ∧ SelbergComplex K) ∧
      RamanujanMod K ∧ RamanujanAllMod K ∧ SelbergRealMod K ∧ SelbergComplexMod K :=
  have e := endM decM convM bump smoothingInheritsProperties_holds isoM K
  ⟨ramanujan_and_selberg_of_tempered h, (e.1 (ramA h)).1, (e.1 (ramA h)).2, e.2.1 (selbergRealAdelic_of_tempered h), e.2.2 (selbergComplexAdelic_of_tempered h)⟩
theorem gl2 (H : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], Two k) (K : Type) [Field K] [NumberField K] :
    (Ramanujan K ∧ RamanujanAll K ∧ SelbergReal K ∧ SelbergComplex K) ∧
      RamanujanMod K ∧ RamanujanAllMod K ∧ SelbergRealMod K ∧ SelbergComplexMod K := eight (allRankTwoTempered_of_two₂ H K)
end FunctorialityAllFields
