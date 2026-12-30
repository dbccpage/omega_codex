import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingCompactSupport
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def IntNAbs {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (f : x.G m → ℂ) : Prop :=
  Summable fun a : Fin m → ℤ => ‖∏ i, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)‖ *
    ∫ k, ‖LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val)‖ ∂D.dk m

def GaugeA {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (W : x.G n → ℂ) (A : ℝ) : Prop :=
  ∃ (c : ℕ) (C : ℝ), ∀ (μ : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n),
    (LocalCorrespondence.ev W (diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val) ≠ 0 →
      ∀ i j : Fin n, j.val = i.val + 1 → μ j - c ≤ μ i) ∧
    ‖LocalCorrespondence.ev W (diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val)‖ ≤ C * A ^ ∑ i, (μ i).natAbs

def WGaugeUSt : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle), Continuous ψ →
  ψ ≠ 1 → σ.Generic → HasExponentsBelowHalf σ → ∀ W ∈ σ.Wh ψ, GaugeA D W (((x.q : ℝ)) ^ (2 * n))

def OrbitalFamilyEquivariance : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
  ∀ (h : Q.y.G (r' + 1)) (a : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) (xr : Fin (r' + 1) → Q.y.K),
    Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ (Q.up h.val * a) xr = Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ a (xr ᵥ* h.val)

def OrbitalFamilyLocallyConstant : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ a : Q.x.G (r' + 1),
    IsLocallyConstant (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ a.val) ∧ HasCompactSupport (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ a.val)

def OrbitalFamilySmoothSupport : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
  ∃ C V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), IsCompact C ∧ (∀ c ∈ C, c.det ≠ 0) ∧ V ∈ 𝓝 1 ∧
    (∀ a p : Q.x.G (r' + 1), p.val ∈ V → Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ (a * p).val = Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ a.val) ∧
    ∀ a : Q.x.G (r' + 1), Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ a.val ≠ 0 → ∃ h : Q.y.G (r' + 1), ∃ c ∈ C, a.val = Q.up h.val * c

abbrev upG {G : Glob F k} (Q : QL G) {r : ℕ} (h : Q.y.G r) : Q.x.G r := Matrix.GeneralLinearGroup.map Q.e.f h
def IsUpperUnitriangularBase {G : Glob F k} (Q : QL G) {r : ℕ} (u : Q.y.G r) : Prop := u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1

def FoldSt : Prop := ∀ (G : Glob F k) (r' : ℕ) (Q : QL G), IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy →
  ∀ C V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), IsCompact C → (∀ c ∈ C, c.det ≠ 0) → V ∈ 𝓝 1 →
  ∃ (A : Finset (Q.x.G (r' + 1))) (w : Q.x.G (r' + 1) → ℂ), ∀ φ : Q.x.G (r' + 1) → ℂ,
    (∀ (u : Q.y.G (r' + 1)) (g : Q.x.G (r' + 1)), IsUpperUnitriangularBase Q u → φ (upG Q u * g) = φ g) →
    (∀ a p : Q.x.G (r' + 1), p.val ∈ V → φ (a * p) = φ a) →
    (∀ a : Q.x.G (r' + 1), φ a ≠ 0 → ∃ h : Q.y.G (r' + 1), ∃ c ∈ C, a.val = Q.up h.val * c) →
    (∀ g : Q.x.G (r' + 1), IntNAbs Q.Dy fun h : Q.y.G (r' + 1) => φ (upG Q h * g)) →
    LocalCorrespondence.iwasawaIntegral₂ Q.Dx (fun a : Q.x.G (r' + 1) =>
        ∫ b : Tri (r' + 1) → Q.y.K, LocalCorrespondence.ev φ (Q.unipotentQuotientRepresentative b * a.val) ∂Measure.pi fun _ => Q.Dy.dx) =
      ∑ g ∈ A, w g * LocalCorrespondence.iwasawaIntegral₂ Q.Dy fun h : Q.y.G (r' + 1) => φ (upG Q h * g)

def ConvSt : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G), IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy →
  ∀ A : ℝ, 1 ≤ A → ∃ C₀ : ℝ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
  ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)), ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, GaugeA Q.Dx W' A → ∀ (s : ℂ) (g : Q.x.G (r' + 1)),
    (C₀ < s.re → IntNAbs Q.Dy fun h : Q.y.G (r' + 1) =>
      Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ (upG Q h * g).val (Q.eLast (r' + 1)) * W' (upG Q h * g) * Q.absDetPow (upG Q h * g) s) ∧
    (s.re < -C₀ → IntNAbs Q.Dy fun h : Q.y.G (r' + 1) =>
      LocalCorrespondence.hat Q.Dy (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ (upG Q h * g).val) (Q.eFirst (r' + 1)) * W' (upG Q h * g) *
        Q.absDetPow (upG Q h * g) s)

def DualSt : Prop := ∀ (G : Glob F k) (r' : ℕ) (Q : QL G), IsCompactMeasureNormalized Q.Dy →
  ∀ Fs : (Fin (r' + 1) → Q.y.K) → ℂ, IsLocallyConstant Fs → HasCompactSupport Fs →
  ∀ W'' : Q.x.G (r' + 1) → ℂ,
    (∃ V ∈ 𝓝 (1 : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), ∀ g p : Q.x.G (r' + 1), p.val ∈ V → W'' (g * p) = W'' g) →
    (∀ (u : Q.y.G (r' + 1)) (g : Q.x.G (r' + 1)), IsUpperUnitriangularBase Q u → W'' (upG Q u * g) = W'' g) → ∀ s : ℂ,
    IntNAbs Q.Dy (fun h : Q.y.G (r' + 1) => LocalCorrespondence.hat Q.Dy (fun xr => Fs (xr ᵥ* h.val)) (Q.eFirst (r' + 1)) *
      W'' (upG Q h) * ((‖Q.e.f h.val.det‖ : ℝ) : ℂ) ^ s) →
    LocalCorrespondence.iwasawaIntegral₂ Q.Dy (fun h : Q.y.G (r' + 1) => LocalCorrespondence.hat Q.Dy (fun xr => Fs (xr ᵥ* h.val)) (Q.eFirst (r' + 1)) *
      W'' (upG Q h) * ((‖Q.e.f h.val.det‖ : ℝ) : ℂ) ^ s) = Q.dualFlickerIntegral W'' Fs (1 - 2 * s)

def X3contUSt : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  WGaugeUSt → WGauge1St → OrbitalFamilyEquivariance (F := F) (k := k) → OrbitalFamilyLocallyConstant (F := F) (k := k) → OrbitalFamilySmoothSupport (F := F) (k := k) →
  FoldSt (F := F) (k := k) → ConvSt (F := F) (k := k) → X3contSt (F := F) (k := k)

def OrbitalFamilyEquivarianceAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], OrbitalFamilyEquivariance (F := F) (k := k)
def OrbitalFamilyLocConstAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], OrbitalFamilyLocallyConstant (F := F) (k := k)
def OrbitalFamilySupportAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], OrbitalFamilySmoothSupport (F := F) (k := k)
def InertFoldingAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], FoldSt (F := F) (k := k)
def YConv : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], ConvSt (F := F) (k := k)
def InertDualStepAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], DualSt (F := F) (k := k)
def FoldingContinuityUniform : Prop := X3contUSt
def InertFoldingOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertWhittakerPointwiseFormula (F := F) (k := k) → WGauge1St → OrbitalFamilyEquivariance (F := F) (k := k) → OrbitalFamilyLocallyConstant (F := F) (k := k) →
  OrbitalFamilySmoothSupport (F := F) (k := k) → FoldSt (F := F) (k := k) → ConvSt (F := F) (k := k) → DualSt (F := F) (k := k) →
  X3foldSt' (F := F) (k := k)

end ArtinGalois.EllipticWhittakerLocal
