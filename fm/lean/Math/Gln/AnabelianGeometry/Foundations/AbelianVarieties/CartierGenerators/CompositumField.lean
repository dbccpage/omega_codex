import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.SpecialGenerator

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def MultiplePointsCompositum {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (T : ThetaVarietyData K Ω) (p n : ℕ) (a : T.M) (B' : Fin n → T.M) : IntermediateField K Ω :=
  k0 K k Ω ⊔ T.fl a ⊔ ⨆ j, T.fl (p • B' j)

def IsGenericDivisionData {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (p h n : ℕ) (a a' : T.M)
    (B' : Fin n → T.M) (N : Fin n → ℕ) (r : ∀ j, Fin (N j) → Ω) : Prop :=
  p • a' = a ∧ S.m • a' + ∑ j, B' j = n • S.b₀ ∧
    (∀ j, ∃ Lj : IntermediateField K Ω, IsAlgClosedFiniteTrdeg Lj ∧ (∀ i, i ≠ j → T.IsFixedOverSubfield Lj (B' i)) ∧ T.Gen h Lj (B' j)) ∧
    (∀ j i, r j i ∈ k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl (B' j), x = c ^ p}) ∧
    ∀ j, LinearIndependent (↥(k0 K k Ω ⊔ T.fl (p • B' j))) (r j)

def ProductsFreeOverCompositum : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → T8 T p h (k0 K k Ω) →
  ∀ (n : ℕ) (a a' : T.M) (B' : Fin n → T.M) (N : Fin n → ℕ) (r : ∀ j, Fin (N j) → Ω),
    IsGenericDivisionData (k := k) S p h n a a' B' N r →
    LinearIndependent (↥(MultiplePointsCompositum (k := k) T p n a B')) (fun I : (∀ j, Fin (N j)) => ∏ j, r j (I j))

def GeneratorProductDecomposition : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U (p * n) L Ψ →
    ∃ (L' : IntermediateField K Ω) (a a' : T.M) (B' : Fin n → T.M) (N : Fin n → ℕ) (r : ∀ j, Fin (N j) → Ω)
      (Φ : (∀ j, Fin (N j)) → S.X → Ω) (Ψ' : S.X → Ω) (l : Ω),
      L ≤ L' ∧ IsGenericDivisionData (k := k) S p h n a a' B' N r ∧ MultiplePointsCompositum (k := k) T p n a B' ≤ L' ∧
      l ∈ L' ∧ l ≠ 0 ∧ (∀ j i, r j i ∈ L') ∧
      (∀ I x, Φ I x ∈ MultiplePointsCompositum (k := k) T p n a B' ⊔ S.E (k0 K k Ω) x) ∧
      IsSpecialGenerator S p h (k0 K k Ω) U n L' Ψ' ∧
      (∀ x, Ψ' x = ∑ I, l * (∏ j, r j (I j)) * Φ I x) ∧ Ψ ∈ Submodule.span L' (Set.range Φ) ∧
      ∀ x, Ψ x ∈ L ⊔ S.E (k0 K k Ω) x

theorem generatorCombinationOfSpecial_of_free (hCD : GeneratorProductDecomposition) (hE : ProductsFreeOverCompositum) : GeneratorCombinationOfSpecial := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨L', a, a', B', N, r, Φ, Ψ', l, hLL', hH, hML', hl, hl0, hr, hΦ, hSp, hΨ', hspan, hval⟩ :=
    hCD p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  have hli := hE p K k Ω hp hum h T hT C₁ C₂ S hS h8 n a a' B' N r hH
  set M := MultiplePointsCompositum (k := k) T p n a B'
  let e := Fintype.equivFin (∀ j, Fin (N j))
  let f : Ω →ₗ[M] Ω := LinearMap.mulLeft M l
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u v huv
    exact mul_left_cancel₀ hl0 huv
  have hli2 := (hli.map' f hf).comp e.symm e.symm.injective
  refine ⟨L', M, Fintype.card (∀ j, Fin (N j)), fun i => l * ∏ j, r j (e.symm i j), fun i => Φ (e.symm i), Ψ',
    hLL', le_sup_left.trans le_sup_left, hML', ?_, fun i => L'.mul_mem hl (L'.prod_mem fun j _ => hr j _),
    fun i x => hΦ _ x, hSp, fun x => ?_, ?_, hval⟩
  · have hfe : (fun i => l * ∏ j, r j (e.symm i j)) = ((f ∘ fun I => ∏ j, r j (I j)) ∘ e.symm) := by
      funext i; rfl
    rw [hfe]; exact hli2
  · rw [hΨ' x]
    exact (e.symm.sum_comp (fun I => l * (∏ j, r j (I j)) * Φ I x)).symm
  · have : Set.range (fun i => Φ (e.symm i)) = Set.range Φ := e.symm.surjective.range_comp Φ
    rw [this]
    exact hspan

end PadicSections.G.Mv
