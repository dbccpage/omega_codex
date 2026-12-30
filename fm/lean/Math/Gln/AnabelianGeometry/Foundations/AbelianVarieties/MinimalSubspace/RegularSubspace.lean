import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.RegularSubspaceStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.SpanIntersection
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.AlgebraicValuesStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace RegularComponents

variable {K Ω X : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem decomp (L0 L : IntermediateField K Ω) (hle : L0 ≤ L) (A : Submodule L0 (X → Ω)) (Ψ : X → Ω)
    (h₁ : Ψ ∈ Submodule.span L (A : Set (X → Ω))) :
    ∃ (r : ℕ) (b : Fin r → Ω) (ψ : Fin r → X → Ω), (∀ l, b l ∈ L) ∧ LinearIndependent L0 b ∧
      (∀ l, ψ l ∈ A) ∧ Ψ = fun x => ∑ l, b l * ψ l x := by
  obtain ⟨n, c, g, hcg⟩ := Submodule.mem_span_set'.1 h₁
  let W : Submodule L0 Ω := Submodule.span L0 (Set.range (fun i => (c i : Ω)))
  have : FiniteDimensional L0 W := FiniteDimensional.span_of_finite L0 (Set.finite_range _)
  have : Module.Free L0 W := Module.Free.of_divisionRing L0 W
  let b := Module.finBasis L0 W
  have hπ : ∀ l, ∃ π : Ω →ₗ[L0] L0, π.comp W.subtype = b.coord l := fun l =>
    LinearMap.exists_extend (b.coord l)
  choose π hπe using hπ
  have hcW : ∀ i, (c i : Ω) ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hπW : ∀ l (w : W), (π l (w : Ω)) = b.coord l w := fun l w => by
    rw [← hπe l]; rfl
  have hWL : ∀ w ∈ W, w ∈ L := fun w hw =>
    SpanFieldIntersection.span_le_field L0 L hle _ (by rintro _ ⟨i, rfl⟩; exact (c i).2) w hw
  have hrep : ∀ i, (c i : Ω) = ∑ l, (π l (c i) : Ω) * (b l : Ω) := by
    intro i
    have e := congrArg Subtype.val (b.sum_repr ⟨c i, hcW i⟩)
    rw [Submodule.coe_sum] at e
    simp only [Submodule.coe_smul] at e
    have hv : ∀ l, π l (c i) = b.repr ⟨c i, hcW i⟩ l := fun l => by
      have := hπW l ⟨c i, hcW i⟩
      rw [Module.Basis.coord_apply] at this
      exact this
    calc (c i : Ω) = ∑ l, (b.repr ⟨c i, hcW i⟩ l) • (b l : Ω) := e.symm
      _ = ∑ l, (π l (c i) : Ω) * (b l : Ω) := Finset.sum_congr rfl fun l _ => by rw [hv l]; rfl
  refine ⟨Module.finrank L0 W, fun l => (b l : Ω), fun l => ∑ i, π l (c i) • (g i : X → Ω),
    fun l => hWL _ (b l).2, b.linearIndependent.map' W.subtype (Submodule.ker_subtype W),
    fun l => A.sum_mem fun i _ => A.smul_mem _ (g i).2, ?_⟩
  funext x
  rw [← hcg]
  simp only [Finset.sum_apply, SpanFieldIntersection.smul_fun_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr := hrep i
  calc _ = (∑ l, (π l (c i) : Ω) * (b l : Ω)) * (g i : X → Ω) x := by rw [← hr]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring

end RegularComponents

section RS

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def RegularComponents.RgS {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (L0 : IntermediateField K Ω) :
    Submodule L0 (S.X → Ω) where
  carrier := {γ | S.IsRegularSection L0 γ}
  add_mem' := by
    intro γ γ' hγ hγ' x s V₁ V₂ τ₁ τ₂ h1 h2 h3 h4 h5 h6
    have e := add_mem (hγ x s V₁ V₂ τ₁ τ₂ h1 h2 h3 h4 h5 h6) (hγ' x s V₁ V₂ τ₁ τ₂ h1 h2 h3 h4 h5 h6)
    simpa [add_div] using e
  zero_mem' := by
    intro x s V₁ V₂ τ₁ τ₂ _ _ _ _ _ _
    simp
  smul_mem' := by
    intro a γ hγ x s V₁ V₂ τ₁ τ₂ h1 h2 h3 h4 h5 h6
    have ha : (a : Ω) ∈ s.w := (h1 a a.2).1
    have e := mul_mem ha (hγ x s V₁ V₂ τ₁ τ₂ h1 h2 h3 h4 h5 h6)
    rw [SpanFieldIntersection.smul_fun_apply, mul_div_assoc]
    exact e

end RS

namespace RegularComponents

def ComponentsAreRegular : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
    ∀ (r : ℕ) (b : Fin r → Ω) (ψ : Fin r → S.X → Ω), (∀ l, b l ∈ L) → LinearIndependent (k0 K k Ω) b →
      (∀ l, ψ l ∈ S.NN h (k0 K k Ω) U n) → Ψ = (fun x => ∑ l, b l * ψ l x) → ∀ l, S.IsRegularSection (k0 K k Ω) (ψ l)

theorem regularExistence_of_componentsAreRegular (hN0a : N0a) (hC : ComponentsAreRegular) : RegularExistence.ExR := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hOK hGd n hn
  have hN := hN0a p K k Ω hp hU h T hT C₁ C₂ S U hOK hGd n hn
  refine ⟨S.NN h (k0 K k Ω) U n ⊓ RgS S (k0 K k Ω), ⟨fun γ hγ => hN.1.1 γ hγ.1, fun L Ψ hΨ => ?_⟩,
    fun γ hγ => hγ.2⟩
  have hkL := MinimalSubspaceStatements.k0_le hU L hΨ.1
  obtain ⟨r, b, ψ, hbL, hbi, hψ, hΨe⟩ := decomp (k0 K k Ω) L hkL _ Ψ (hN.1.2 L Ψ hΨ)
  have hR := hC p K k Ω hp hU h T hT C₁ C₂ S U hOK hGd n hn L Ψ hΨ r b ψ hbL hbi hψ hΨe
  rw [hΨe]
  have : (fun x => ∑ l, b l * ψ l x) = ∑ l, (⟨b l, hbL l⟩ : L) • ψ l := by
    funext x; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun l _ => rfl
  rw [this]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hψ l, hR l⟩)

end RegularComponents

end PadicSections.G.Mv
