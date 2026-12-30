import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.LargeOrderClasses

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LargeOrderClassesOneModel : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk], B.IsFunField k Fk → (∃ g' ≥ 2, B.IsGenus k Fk g') → IsNonIsotrivial k Fk →
  ∃ (M : CurveModelData k Ω Fk) (Δ : CoordinateDerivation₂ M.C), M.ok ∧ ∃ i₀ : ℕ, ∀ i ≥ i₀, ∃ x : B.Pic k Fk, addOrderOf x = l ^ (2 * i) ∧
    ∀ (a : ℕ) (D : B.HDiv k Fk), ¬ l ∣ a →
      (QuotientAddGroup.mk D : B.Pic k Fk) = a • x → Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D) : Set M.C.F)

def InjOnDependsOnlyOnClass : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ (Fk : Type) [Field Fk] [Algebra k Fk], B.IsFunField k Fk → (∃ g' ≥ 2, B.IsGenus k Fk g') → IsNonIsotrivial k Fk →
  ∀ (M M' : CurveModelData k Ω Fk) (Δ : CoordinateDerivation₂ M.C) (Δ' : CoordinateDerivation₂ M'.C) (D D' : B.HDiv k Fk), M.ok → M'.ok →
    (QuotientAddGroup.mk D : B.Pic k Fk) = QuotientAddGroup.mk D' →
    Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D) : Set M.C.F) → Set.InjOn (Δ'.CartierOperator p) (Δ'.FormsWithBoundedPoles (p • M'.md D') : Set M'.C.F)

theorem largeOrderClassesInjOn_of_oneModel (h1 : LargeOrderClassesOneModel) (h2 : InjOnDependsOnlyOnClass) : LargeOrderClassesInjOn := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg Ω _ _ _ _ hU hU' Fk _ _ hF hg hMo
  obtain ⟨M, Δ, hM, i₀, hi⟩ := h1 p l K k hlp hfg Ω hU hU' Fk hF hg hMo
  refine ⟨i₀, fun i hi' => ?_⟩
  obtain ⟨x, hx, hI⟩ := hi i hi'
  refine ⟨x, hx, fun a M' Δ' D hla hM' hD => ?_⟩
  obtain ⟨D₀, hD₀⟩ := QuotientAddGroup.mk_surjective (a • x)
  exact h2 p l K k hlp hfg Ω hU hU' Fk hF hg hMo M M' Δ Δ' D₀ D hM hM' (hD₀.trans hD.symm)
    (hI a D₀ hla hD₀)

end PadicSections.G.Mv
