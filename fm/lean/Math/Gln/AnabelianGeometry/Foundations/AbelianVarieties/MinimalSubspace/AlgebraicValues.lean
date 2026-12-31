import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.AlgebraicValuesStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.ImagePointsFixed
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Saturation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

namespace FieldValuesAlgebraic

theorem alg_holds : MinimalSubspaceStatements.Alg := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S hS x a ha
  obtain ⟨_, _, hM1, hM2, hpm, -⟩ := hS
  let E₀ := S.E₀ (k0 K k Ω)
  let y₁ : T.M := Quotient.out (S.π₁ S.P₁)
  let y₂ : T.M := Quotient.out (S.π₂ S.P₂)
  have hy₁ : S.π₁ S.P₁ = cl T y₁ := (Quotient.out_eq' _).symm
  have hy₂ : S.π₂ S.P₂ = cl T y₂ := (Quotient.out_eq' _).symm
  have h1 : T.fl y₁ ≤ E₀ := (hM1 S.P₁ y₁ hy₁).1.trans le_sup_left
  have h2 : T.fl y₂ ≤ E₀ := (hM2 S.P₂ y₂ hy₂).1.trans le_sup_right
  have hrep : cl T (S.rep x) = x.1 := Quotient.out_eq' _
  have hcl : cl T (S.m • S.rep x) = cl T (y₁ + y₂) := by
    rw [PadicSections.G.HomSaturation.cl_nsmul, hrep, x.2, hy₁, hy₂]
    rfl
  have hm : T.fl (S.m • S.rep x) ≤ E₀ :=
    (PadicSections.G.PointFieldHomFixed.fieldOfDefinition_le_of_sub_mem_lattice hT ((PadicSections.G.PointFieldHomFixed.cl_eq_iff _ _).1 hcl)).trans
      ((PadicSections.G.PointFieldHomFixed.fieldOfDefinition_add_le₂ hT _ _).trans (sup_le h1 h2))
  have hfl : ∀ b ∈ T.fl (S.rep x), IsAlgebraic E₀ b := fun b hb =>
    (PadicSections.G.HomSaturation.sep_up hm (hT.o12 S.m hpm (S.rep x) b hb)).isIntegral.isAlgebraic
  let A : IntermediateField K Ω := (algebraicClosure E₀ Ω).restrictScalars K
  have hA : S.E (k0 K k Ω) x ≤ A := by
    refine sup_le ?_ ?_
    · intro b hb
      show b ∈ algebraicClosure E₀ Ω
      rw [mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨b, hb⟩ : E₀)
    · intro b hb
      show b ∈ algebraicClosure E₀ Ω
      rw [mem_algebraicClosure_iff]
      exact hfl b hb
  have := hA ha
  change a ∈ algebraicClosure E₀ Ω at this
  exact mem_algebraicClosure_iff.1 this

end FieldValuesAlgebraic

end PadicSections.G.Mv
