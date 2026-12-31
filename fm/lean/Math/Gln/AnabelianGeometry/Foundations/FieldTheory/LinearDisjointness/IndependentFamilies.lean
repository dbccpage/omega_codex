import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.AlgebraicallyIndependent

noncomputable section

open Classical

namespace PadicSections.G.DualOfLinearIndependent

open TensorProduct MvPolynomial

theorem exists_dual_of_linearIndependent₂ {F V : Type} [Field F] [AddCommGroup V] [Module F V] {n : ℕ} (b : Fin n → V)
    (hb : LinearIndependent F b) (i0 : Fin n) :
    ∃ φ : V →ₗ[F] F, ∀ j, φ (b j) = if j = i0 then 1 else 0 := by
  let W := Submodule.span F (Set.range b)
  let bW := Module.Basis.span hb
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (bW.coord i0)
  refine ⟨φ, fun j => ?_⟩
  have e : b j = W.subtype (bW j) := by rw [Module.Basis.span_apply]; rfl
  rw [e, ← LinearMap.comp_apply, hφ, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

variable {L0 Ω : Type} [Field L0] [Field Ω] [Algebra L0 Ω] [IsAlgClosed L0]

def Fr (E1 E2 : IntermediateField L0 Ω) : Prop :=
  ∃ (ι ι' : Type) (t : ι → E1) (s : ι' → E2),
    AlgebraicIndependent L0 (Sum.elim (fun j => (t j : Ω)) (fun j => (s j : Ω))) ∧
    (∀ y ∈ E1, IsAlgebraic (Algebra.adjoin L0 (Set.range fun j => (t j : Ω))) y) ∧
    (∀ y ∈ E2, IsAlgebraic (Algebra.adjoin L0 (Set.range fun j => (s j : Ω))) y)

theorem zero_of (E1 E2 : IntermediateField L0 Ω) (hF : Fr E1 E2) {n : ℕ} (a b : Fin n → Ω)
    (ha : ∀ i, a i ∈ E1) (hb : ∀ i, b i ∈ E2) (hab : ∑ i, a i * b i = 0) :
    (∑ i, (⟨a i, ha i⟩ : E1) ⊗ₜ[L0] (⟨b i, hb i⟩ : E2)) = 0 := by
  obtain ⟨ι, ι', t, s, hts, h1, h2⟩ := hF
  apply PadicSections.G.AlgebraicPolynomialInjective.inj E1 E2 t s hts h1 h2
  rw [map_zero, map_sum]
  simpa [Algebra.TensorProduct.productMap_apply_tmul] using hab

theorem proj_right (E1 E2 : IntermediateField L0 Ω) (hF : Fr E1 E2) {n : ℕ} (a b : Fin n → Ω)
    (ha : ∀ i, a i ∈ E1) (hb : ∀ i, b i ∈ E2) (hab : ∑ i, a i * b i = 0) (μ : E2 →ₗ[L0] Ω) :
    ∑ i, a i * μ ⟨b i, hb i⟩ = 0 := by
  have hz := zero_of E1 E2 hF a b ha hb hab
  let Ψ : E1 ⊗[L0] E2 →ₗ[L0] Ω :=
    TensorProduct.lift (((LinearMap.mul L0 Ω).comp (E1.val.toLinearMap)).compl₂ μ)
  have := congrArg Ψ hz
  rw [map_zero, map_sum] at this
  simpa [Ψ] using this

theorem proj_left (E1 E2 : IntermediateField L0 Ω) (hF : Fr E1 E2) {n : ℕ} (a b : Fin n → Ω)
    (ha : ∀ i, a i ∈ E1) (hb : ∀ i, b i ∈ E2) (hab : ∑ i, a i * b i = 0) (ν : E1 →ₗ[L0] Ω) :
    ∑ i, ν ⟨a i, ha i⟩ * b i = 0 := by
  have hz := zero_of E1 E2 hF a b ha hb hab
  let Ψ : E1 ⊗[L0] E2 →ₗ[L0] Ω :=
    TensorProduct.lift (((LinearMap.mul L0 Ω).comp ν).compl₂ (E2.val.toLinearMap))
  have := congrArg Ψ hz
  rw [map_zero, map_sum] at this
  simpa [Ψ] using this

theorem li (E1 E2 : IntermediateField L0 Ω) (hF : Fr E1 E2) {n : ℕ} (a b : Fin n → Ω)
    (ha : ∀ i, a i ∈ E1) (hb : ∀ i, b i ∈ E2) (hli : LinearIndependent L0 b)
    (hab : ∑ i, a i * b i = 0) : ∀ i, a i = 0 := by
  intro i0
  let b' : Fin n → E2 := fun i => ⟨b i, hb i⟩
  have hli' : LinearIndependent L0 b' :=
    LinearIndependent.of_comp (E2.val.toLinearMap) (by exact hli)
  obtain ⟨φ, hφ⟩ := exists_dual_of_linearIndependent₂ b' hli' i0
  have := proj_right E1 E2 hF a b ha hb hab ((Algebra.linearMap L0 Ω).comp φ)
  simp only [LinearMap.comp_apply] at this
  have e : ∀ i, φ ⟨b i, hb i⟩ = if i = i0 then 1 else 0 := fun i => hφ i
  simp only [e] at this
  simpa using this

end PadicSections.G.DualOfLinearIndependent
