import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Lattices.LengthsOfValues.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)

variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {W : BoundedHeightWordSystem dg b (cF K)} {m : LevelwiseModuleStructure W.L}
structure Fine {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem b R CoverAuxTypeFamily) (ρ : ∀ j, 𝓞 K →+* R j) (v : ∀ ι j, LengthPreservingMonotoneMap (W.L.T ι j) (S.T ι j)) (H n : ℕ → ℝ) : Prop where
  sup : ∀ ι C C', ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ (W.g H ι).Low C j, ∀ y ∈ (W.g H ι).Low C' j,
    n j * ValLat.rel ((v ι j).f (x ⊔ y)) ((v ι j).f x ⊔ (v ι j).f y) ≤ ε
  map : ∀ ι κ (θ : Mat (fun _ => 𝓞 K) κ ι) (C₀ C : ℝ), ι.Sim κ → (∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C₀ * H j) (θ j)) → ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ),
    ∀ x ∈ (W.g H ι).Low C j, n j * ValLat.rel ((v κ j).f (W.L.mp (up (θ j)) x)) (S.mp ((θ j).map (ρ j)) ((v ι j).f x)) ≤ ε
  gr : ∀ ι d (s : RenamingFamily ι) C, Fib d s → ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ (W.g H ι).Low C j,
    n j * ValLat.rel ((v ι j).f ((W.L.grV ι j (d j) (s j)).f x)) ((S.grV ι j (d j) (s j)).f ((v ι j).f x)) ≤ ε
def SmallIndexReductionStatement : Prop := AllC fun {_ _ b K _ _ _} m => ∀ (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) r (o : Pw io r) (w : FixedPlaceWindow m o), WindowLaws₂ w →
  (∀ j, Idx (m.mo j) (o.ρ₀ j) (w.D.r j) ∧ Nat.card (o.O j) = p ^ (r j * Module.finrank ℚ_[p] (o.k j))) ∧
  ∀ H n : ℕ → ℝ, Bud b H → (∀ j, 0 ≤ n j) → Lil b (fun j => H j ^ 2 * n j) (r ·) → Fine w.S o.ρ₀ w.D.v H n

end TranscendenceDegreeOne.E
