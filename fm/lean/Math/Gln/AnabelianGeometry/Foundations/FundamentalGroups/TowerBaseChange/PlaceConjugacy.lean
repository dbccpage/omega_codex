import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.Stabilisers

noncomputable section

namespace PadicSections.G
namespace GenBCResConj

open B GenBCGlue TowerBaseChangeRestriction GenBCResStab

def TransferStatement₂ : Prop :=
  ∀ (M K : Type) [Field M] [Field K] [Algebra M K], IsGalois M K →
    ∀ W₁ W₂ : ValuationSubring K, W₁.comap (algebraMap M K) = W₂.comap (algebraMap M K) →
      ∃ ρ : K ≃ₐ[M] K, ∀ b, ρ b ∈ W₁ ↔ b ∈ W₂

def TowerPlacesSameTraceOnCompositum : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∀ (L' A'' : Type) [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL →
    ∀ j : twT ka Lb Ab l (Set.range Sb) →+* twT A' L' A'' l (Set.range S'),
      (∀ x : Lb, j (algebraMap Lb _ x) = algebraMap L' _ (jL x)) →
    ∀ i (W₁ W₂ : ValuationSubring (twT A' L' A'' l (Set.range S'))),
      twOverSet A' L' {S' i} _ W₁ → twOverSet A' L' {S' i} _ W₂ → W₁.comap j = W₂.comap j →
      ∀ x ∈ IntermediateField.adjoin L' (Set.range j), x ∈ W₁ ↔ x ∈ W₂

theorem isGalois_proEllTower (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) : IsGalois L (twT k L A l S) := by
  have hn := normal_proEllTower k L A l S
  have hs : Algebra.IsSeparable L (twT k L A l S) := by
    unfold twT
    have : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
        (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E},
        Algebra.IsSeparable L E.1 := fun E => E.2.2.1.to_isSeparable
    exact IntermediateField.isSeparable_iSup L A
  exact ⟨⟩

theorem resConj_of (hT : TransferStatement₂) (hU : TowerPlacesSameTraceOnCompositum) : TowerPlacesConjugateOverBase := by
  intro p l n g ka Lb Ab A' _ _ _ _ _ _ _ Sb hH L' A'' _ _ _ _ S' jL hC j hj i W₁ W₂ h₁ h₂ hc
  set M := IntermediateField.adjoin L' (Set.range j)
  have hg := isGalois_proEllTower A' L' A'' l (Set.range S')
  have hgM : IsGalois M (twT A' L' A'' l (Set.range S')) := IsGalois.tower_top_of_isGalois L' M _
  have hU' := hU p l n g ka Lb Ab A' Sb hH L' A'' S' jL hC j hj i W₁ W₂ h₁ h₂ hc
  have htr : W₁.comap (algebraMap M _) = W₂.comap (algebraMap M _) := by
    ext x
    exact hU' x.1 x.2
  obtain ⟨ρ', hρ'⟩ := hT M _ hgM W₁ W₂ htr
  refine ⟨ρ'.restrictScalars L', fun a => ?_, hρ'⟩
  have hm : j a ∈ M := IntermediateField.subset_adjoin L' _ ⟨a, rfl⟩
  change ρ' (algebraMap M _ ⟨j a, hm⟩) = algebraMap M _ ⟨j a, hm⟩
  exact ρ'.commutes _

theorem genBCStepRes_of_parts (hO : TowerAutExtendsAlongBaseChange) (hT : TransferStatement₂) (hU : TowerPlacesSameTraceOnCompositum) : StepRes :=
  genBCStepRes_of_conj hO (resConj_of hT hU)

end GenBCResConj
end PadicSections.G
