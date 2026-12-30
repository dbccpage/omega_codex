import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ValuesAtPoint

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
def Cx.HasPt (c : Cx A Φ K l k δ Ax) (C : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) (r : ℕ → ℕ) (φ₀ : RegK Φ K →+* ℂ_[p])
  (k₀ : IntermediateField ℚ_[p] ℂ_[p]) (x : Fin n → ℂ_[p]), (∀ j, 0 < r j) → FiniteDimensional ℚ_[p] k₀ → (∀ y, io y ∈ k₀) → (∀ i, x i ∈ k₀) →
  (∀ f, ‖φ₀ f‖ ≤ 1 ∧ (∀ y : K, f.1 = (fun _ => (y : ℂ)) → φ₀ f = io y) ∧ ∀ i, f.1 = yy Φ i → φ₀ f = x i) →
  (∀ᶠ j in c.UU, ∀ φ : (c.X j).S →+* ℂ_[p], (∀ f, ‖φ f‖ ≤ 1) → (fun i => φ ((c.X j).y i)) = x → (c.fr j).Tame _ φ) →
  (∀ j, ∃ φ : (c.X j).S →+* ℂ_[p], φ.comp (Subring.inclusion (c.X j).le) = φ₀) ∧
  ∀ φ : ∀ j, (c.X j).S →+* ℂ_[p], (∀ᶠ j in c.UU, (φ j).comp (Subring.inclusion (c.X j).le) = φ₀) →
    ∃ π : c.Pt p, π.io = io ∧ π.r = r ∧ π.φ₀ = φ₀ ∧ π.φ = φ ∧ π.w.Gen C ∧ ∀ j, k₀ ≤ π.o.k j
def PtStmt : Prop := ∃ C, All fun c => c.HasPt C
def Cx.Pt.HasLoc (π : c.Pt p) : Prop := ∀ (Sh : ExponentialSizeIndexSets c.b) (sh : ∀ j, Sh.ι j ↪ (c.X j).G) (o : BoxSides c.b (Fin n)) (a : BoxSides c.b Ax) (w : ℕ → Ax → MvPowerSeries (Fin n) ℂ_[p])
  (N : ℕ → ℕ) h h', (∀ᶠ j in c.UU, ∀ u β, (p : ℂ_[p]) ^ N j * MvPowerSeries.coeff β (w j u) ∈ PadicFieldIntegerSubring (π.o.k j)) →
  ∃ ψ e, ∃ Λ : π.Loc, Λ = ⟨Sh, sh, o, a, w, ψ, N, h, h', e⟩
def LocalDataExist₂ : Prop := AllP fun π _ => π.HasLoc

end TranscendenceDegreeOne.E
