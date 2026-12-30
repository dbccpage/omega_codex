import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Statement
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ} (e : SimpleTraceFormula.LocalCyclicExtension u w d)

def IsNorm (x : Fv F u) : Prop := ∃ y, ∏ i ∈ Finset.range d, (e.s ^ i) y = e.ι x

structure Matches (φ : GLv (Fin n) w → ℂ) (f : GLv (Fin n) u → ℂ) : Prop where
  up : IsLocallyConstantCompactSupport₂ φ
  down : IsLocallyConstantCompactSupport₂ f
  om : SimpleTraceFormula.OrbitalIntegralsMatch (e.j n) (e.θ n) d (SimpleTraceFormula.SpectralComparison.mv n u) (SimpleTraceFormula.SpectralComparison.mv n w) SimpleTraceFormula.Sep 1 φ f

structure IsTw (P : Rp (GLv (Fin n) w)) (Λ : (GLv (Fin n) w → ℂ) → ℂ) : Prop where
  add : ∀ φ ψ, IsLocallyConstantCompactSupport₂ φ → IsLocallyConstantCompactSupport₂ ψ → Λ (φ + ψ) = Λ φ + Λ ψ
  smul : ∀ (c : ℂ) φ, IsLocallyConstantCompactSupport₂ φ → Λ (c • φ) = c * Λ φ
  zero : ∀ φ, IsLocallyConstantCompactSupport₂ φ → opR (SimpleTraceFormula.SpectralComparison.mv n w) P φ = 0 → Λ φ = 0
  inv : ∀ φ x, IsLocallyConstantCompactSupport₂ φ → (Λ fun y => φ ((e.θ n x)⁻¹ * y * x)) = Λ φ

def ShintaniIdentity (π : Rp (GLv (Fin n) u)) (P : Rp (GLv (Fin n) w)) : Prop :=
  ∃ Λ, IsTw e P Λ ∧ ∀ φ f, Matches e φ f → (∀ g, f g ≠ 0 → IsNorm e g.val.det) → Λ φ = trR (SimpleTraceFormula.SpectralComparison.mv n u) π f

variable {k k' : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] [NumberField k'] {d n : ℕ} {s σ η} (C : AutomorphicRepresentationsGL.CycExt k k' d s σ η) {v : Pl k} {w : Pl k'}

structure Over (e : SimpleTraceFormula.LocalCyclicExtension v w d) : Prop where
  ov : BaseChangeAndInduction.ov C.le v = {w}
  cont : Continuous e.ι
  ext : ∀ a : k, e.ι (algebraMap k _ a) = algebraMap k' _ ⟨a, C.le a.2⟩

structure Marked (hn : 0 < n) (τ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (T : AutomorphicRepresentationsGL.Cusp k' (Fin n)) : Prop where
  down : τ.Unitary
  up : T.Unitary
  ssc : ∃ (v : Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (l : ℂ), AutomorphicTensorProduct.SplitIn C.le v ∧ t.In (τ.loc v) l
  bc : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf τ hn} {AutomorphicTensorProduct.cf T hn}

end ArtinSoluble.X.CyclicBaseChange₂
