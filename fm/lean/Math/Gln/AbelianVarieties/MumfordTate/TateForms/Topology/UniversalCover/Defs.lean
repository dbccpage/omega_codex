import Gln.AbelianVarieties.MumfordTate.TateForms.FundamentalGroups.PointedCurves.Statement

open Matrix Topology Filter Metric PowerSeries
open scoped Pointwise ContDiff

noncomputable section
namespace MumfordTateTateForms.V

variable {Z : Type} [TopologicalSpace Z] {x : Z}

def UniversalCover₂ (x : Z) : Type := Σ p : Z, Path.Homotopic.Quotient x p
def sheet (U : Set Z) (y : UniversalCover₂ x) : Set (UniversalCover₂ x) :=
  {y' | ∃ δ : Path y.1 y'.1, (∀ t, δ t ∈ U) ∧ y'.2 = y.2.trans (Path.Homotopic.Quotient.mk δ)}
instance : TopologicalSpace (UniversalCover₂ x) := .generateFrom {s | ∃ U y, IsOpen U ∧ s = sheet U y}
instance : MulAction (FundamentalGroup Z x) (UniversalCover₂ x) where
  smul g y := ⟨y.1, Path.Homotopic.Quotient.trans (FundamentalGroup.toPath g⁻¹) y.2⟩
  one_smul y := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    show Path.Homotopic.Quotient.trans (FundamentalGroup.toPath 1⁻¹) y.2 = y.2
    rw [inv_one]
    exact Path.Homotopic.Quotient.refl_trans _
  mul_smul g h y := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    show Path.Homotopic.Quotient.trans (FundamentalGroup.toPath (g * h)⁻¹) y.2 =
      Path.Homotopic.Quotient.trans (FundamentalGroup.toPath g⁻¹)
        (Path.Homotopic.Quotient.trans (FundamentalGroup.toPath h⁻¹) y.2)
    rw [_root_.mul_inv_rev]
    exact Path.Homotopic.Quotient.trans_assoc _ _ _
theorem smul_def (g : FundamentalGroup Z x) (y : UniversalCover₂ x) :
    g • y = ⟨y.1, Path.Homotopic.Quotient.trans (FundamentalGroup.toPath g⁻¹) y.2⟩ := rfl
def Good (U : Set Z) : Prop := IsOpen U ∧ IsPathConnected U ∧
  ∀ p q (δ δ' : Path p q), (∀ t, δ t ∈ U) → (∀ t, δ' t ∈ U) → δ.Homotopic δ'

end MumfordTateTateForms.V
