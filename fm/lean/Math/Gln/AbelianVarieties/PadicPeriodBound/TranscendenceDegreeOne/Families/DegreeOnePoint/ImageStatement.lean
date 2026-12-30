import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.GradedSumOfCopies

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
def Cx.Pt.Loc.row (Λ : π.Loc) (ι : ExponentialSizeIndexSets c.b) (e : BoxSides c.b c.V) (a : ℂ_[p]) (j : ℕ) : Matrix ((Λ.I ι).ι j) (((ι.mul c.β).mul e.ix).ι j) ℂ_[p] := fun z x =>
  if z.1.1 = x.1.1 then a * Λ.ψ j (c.cov.fr j x.1.2 * c.cov.y j (.monomial (mon x.2) 1)) (z.1.2, z.2) (fun i => ⟨0, Λ.o.pos j i⟩, z.2) else 0
def WholeJetsAreImages : Prop := AllP fun {_ _ _ _ _ _ _ _ _ _ _ _ _ c p _} π e => Le' (c := c) 4 1 (π.r ·) → ∀ (Λ : π.Loc) ι (a : ℕ → ℂ_[p]) (η : ℕ → ℕ) t, Λ.SidesAgreeExceptOrderOne e (fun _ => False) →
  Lil c.b (η ·) (π.r ·) → (∀ᶠ j in c.UU, a j ∈ PadicFieldIntegerSubring (π.o.k j) ∧ ((p : ℝ) ^ η j)⁻¹ ≤ ‖a j‖ ∧ π.Red (Λ.row ι e (a j) j) (t j)) →
  ∀ u, Fam (ι := ι) e u → Img π.w.S t (π.w.D.red u) (Λ.bar u)

end TranscendenceDegreeOne.E
