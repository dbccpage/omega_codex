import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory _root_.CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ}

def ψd (a : Lˣ) (w : Pl L) : AddChar (Fv L w) Circle := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w).mulShift (algebraMap L (Fv L w) a)

def rs (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) (v : Pl K) (g : GLv (Fin n) v) : ℂ :=
  ∏ w : placesOver₃ L v, W w.1 (GeneralLinearGroup.map (CMBaseChange.lcm w) g)

def zeta {v : Pl K} (F : GLv (Fin (n + 1)) v → ℂ) : ℂ → ℂ := LocalHarmonicAnalysis.MirabolicRankinSelberg.QuotientZetaIntegral 1 fun h => F (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ h)

def Sharp {v : Pl K} (W : GLv (Fin (n + 1)) v → ℂ) : Prop := ∃ ε C : ℝ, 0 < ε ∧ ∀ μ : Fin n → ℤ, ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n),
  ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ (SymplecticTransfer.tμ n v μ * κ))‖ ≤ C * SymplecticTransfer.δnh v μ * ‖(SymplecticTransfer.tμ n v μ).val.det‖ ^ ε

def asai (α : Pl L → Fin n → ℂ) (s : ℂ) (v : Pl K) : ℂ := ((asaiEulerPolynomial (placesOver₃ L v) fun w => ms (α w)).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹

structure Pure (a : Lˣ) (φ : G L n → ℂ) (f : ArchimedeanGL₃ L n → ℂ) (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) : Prop where
  cb : RamanujanSelberg.Cb φ
  wk : PartialWhittakerCoefficient (χa a) 1 φ = pW f W
  ae : AeS W
  smooth : ∀ w, IsOpen {x | ∀ y, W w (y * x) = W w y}

end ArtinSoluble.X.A12.Per
