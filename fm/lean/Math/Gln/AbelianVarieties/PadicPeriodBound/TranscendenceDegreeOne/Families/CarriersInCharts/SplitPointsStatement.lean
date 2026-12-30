import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part11

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Cx
variable (v : Win c.F) (a : BoxSides c.b c.V)
def sgn (s : ∀ j, (c.LevelEntryIndex j → ℤ) → ℤˣ) (R : Type) [CommRing R] : Mat (fun _ => R) (P v) (P v) := fun j => diagonal fun y => ((s j (node v j y) : ℤ) : R)
abbrev oP (t : Mat (fun _ => K) (P v) (P v)) : c.S.X (c.SideAuxiliaryType (P v) a) → c.S.X (c.SideAuxiliaryType (P v) a) :=
  o₂ c.S a (ι := FrameProductIndex v) (κ := FrameProductIndex v) fun j => (1 : Matrix (c.Fx.ι j) (c.Fx.ι j) K) ⊗ₖ t j
def Sp (x : c.S.X (c.SideAuxiliaryType (P v) a)) : Prop := c.S.Mod a x ∧ Spl c.S a x ∧ (∀ r, c.KeepsNames (Base (c := c)) r → c.S.ren r x = x) ∧
  ∀ s, oP v a (fun j => sgn v s K j * jet v j K) x = oP v a (fun j => jet v j K) x
def SplitPointsProperty : Prop := ∀ x, Sp v a x → (∀ (τ : Type) [Fintype τ] (d : τ → ℕ) W, HullContext.DepthCondition k d → New v (Base (c := c)) W → 0 ≤ ip (c.red v x) (wid (NodeModuleSystem v) a (nb v a d W))) ∧
  ∀ (σ : Type) [Fintype σ] (d : σ → ℕ) (ρ : ∀ j, σ → c.LevelRowIndex j), HullContext.DepthCondition k d → (∀ᶠ j in c.UU, Function.Injective (ρ j)) → 0 ≤ ip (c.red v x) (cn (NodeModuleSystem v) a (nz v d (c.sg ρ) 0))
end Cx
def SplitPointsStatement : Prop := All fun c => c.Regs → ∀ᶠ v in c.most, Deg v → ∀ a a₀ q, IsPowerMultipleOfSide v a a₀ q → Cx.SplitPointsProperty v a

end TranscendenceDegreeOne.E
