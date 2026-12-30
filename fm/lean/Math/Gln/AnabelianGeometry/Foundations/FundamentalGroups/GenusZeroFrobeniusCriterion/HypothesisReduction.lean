import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.IfStatement
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.OffFinitePlaces

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

def KernelHasGenusZeroType : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n), ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] (π' : E' →* HE.GK K)
    (c' : Fin n → π'.ker) (ze : ℕ → HE.Cl K) (u : ValuationSubring (HE.Cl K))
    (b' : Fin n → Option (GenusZeroSpecialisation.ClosureResidueField u)), u ≠ ⊤ → ((l : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0) → GenusZeroFrobeniusCriterion.FrO l hn π' c' ze u b' →
    GenusZeroNumberField.IsMarkedKernelTypeZero l π'.ker c'

def GenusZeroDataMatchAtPlace : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (hn : 3 ≤ n), ∀ (K : Type) [Field K] [NumberField K],
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (E' : Type) [Group E']
    [TopologicalSpace E'] [IsTopologicalGroup E'] (π : E →* HE.GK K) (π' : E' →* HE.GK K)
    (c : Fin n → π.ker) (c' : Fin n → π'.ker) (ze : ℕ → HE.Cl K), Function.Surjective π' → GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze →
  ∀ S : Set (ValuationSubring K), HR.InertiaInnerOutside π' S →
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ((l : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0) →
  ∀ (b b' : Fin n → Option (GenusZeroSpecialisation.ClosureResidueField u)), GenusZeroFrobeniusCriterion.FrO l hn π c ze u b → GenusZeroFrobeniusCriterion.FrO l hn π' c' ze u b' →
  ∀ σ : GenusZeroSpecialisation.ClosureResidueField u ≃+* GenusZeroSpecialisation.ClosureResidueField u, (∀ m, σ (GenusZeroSpecialisation.resOr u (ze m)) = GenusZeroSpecialisation.resOr u (ze m)) →
    (∀ i, b' i = Option.map σ (b i)) →
    ∃ (g : HE.GK K) (be : π.ker ≃ₜ* π'.ker), HE.FrobAt g u ∧ GenusZeroNumberField.IsMatchWithExponent π π' c c' g be (GenusZeroNumberField.nrm u)

theorem fr0HypL_of (hT : KernelHasGenusZeroType) (hM : GenusZeroDataMatchAtPlace) : Fr0HypL := by
  intro l n hl hn K _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' hπ hπs hπ' hπ's c c' hk hk' ze hze S hS
    hI hI' hF
  obtain ⟨u, hu, huS⟩ := offFinitePlaces_holds K S hS
  obtain ⟨hl0, b, b', hb, hb', -⟩ := hF u hu huS
  refine ⟨hπ, hπs, hπ', hπ's, hk, hk', hT l n hl hn K E' π' c' ze u b' hu hl0 hb', hS, ?_⟩
  intro w hw hwS
  obtain ⟨hl1, b, b', hb, hb', σ, hσ, hbb⟩ := hF w hw hwS
  exact hM l n hl hn K E E' π π' c c' ze hπ's hze S hI' w hw hwS hl1 b b' hb hb' σ hσ hbb

end G
end PadicSections
