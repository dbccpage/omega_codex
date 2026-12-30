import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.QuadraticConjugation
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

structure Glob (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] where
  c : ArtinGalois.KA.Conj F k
  δ : k
  δσ : c.σ δ = -δ
  δne : δ ≠ 0

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

structure QL (G : Glob F k) where
  v : RamanujanSelberg.Pl F
  w : RamanujanSelberg.Pl k
  e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w)
  hover : e.Over
  deg2 : e.deg = 2
  inert : (LocalCorrespondence.lf w).q = (LocalCorrespondence.lf v).q ^ 2
  σ : (LocalCorrespondence.lf w).K ≃+* (LocalCorrespondence.lf w).K
  cont : Continuous σ
  ext : ∀ a : k, σ (algebraMap k (LocalCorrespondence.lf w).K a) = algebraMap k (LocalCorrespondence.lf w).K (G.c.σ a)
  fix : ∀ z, σ z = z ↔ z ∈ Set.range e.f
  Dx : LocalCorrespondence.Ms (LocalCorrespondence.lf w)
  Dy : LocalCorrespondence.Ms (LocalCorrespondence.lf v)
  triv : ∀ a, Dx.ψ (e.f a) = 1
  psiF : ∀ a, Dy.ψ a = Dx.ψ (algebraMap k (LocalCorrespondence.lf w).K G.δ * e.f a)

def IsCompactMeasureNormalized {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) : Prop := ∀ m : ℕ, D.dk m Set.univ = ENNReal.ofReal
  ((D.dx {a | ‖a‖ ≤ 1}).toReal ^ (m * (m + 1) / 2) * ∏ i ∈ Finset.range m, (1 - (x.q : ℝ) ^ (-((i : ℤ) + 1))))

namespace QL
variable {G : Glob F k} (Q : QL G) {n m : ℕ}
abbrev y : LocalCorrespondence.LF := LocalCorrespondence.lf Q.v
abbrev x : LocalCorrespondence.LF := LocalCorrespondence.lf Q.w
def δv : Q.x.K := algebraMap k Q.x.K G.δ
def entrywiseConjugate {a b : Type} (M : Matrix a b Q.x.K) : Matrix a b Q.x.K := M.map Q.σ
def up {a b : Type} (M : Matrix a b Q.y.K) : Matrix a b Q.x.K := M.map Q.e.f
def InLocalSymmetricSpace (s : Matrix (Fin n) (Fin n) Q.x.K) : Prop := s * Q.entrywiseConjugate s = 1
def act (s g : Matrix (Fin n) (Fin n) Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := g⁻¹ * s * Q.entrywiseConjugate g

def Test (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Prop :=
  (∀ s, ¬ Q.InLocalSymmetricSpace s → Φ s = 0) ∧ (∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K), ∀ s g, g ∈ V → Φ (Q.act s g) = Φ s) ∧
    HasCompactSupport Φ ∧ ∀ (z : Q.x.Kˣ) s, Φ (Q.act s ((z : Q.x.K) • 1)) = (ω z : ℂ) * Φ s

abbrev Tri (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}
def unipotentQuotientRepresentative (b : Tri n → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if i = j then 1 else if h : i < j then Q.δv * Q.e.f (b ⟨(i, j), h⟩) else 0
def inertBaseUnipotentCharacter (b : Tri n → Q.y.K) : ℂ :=
  (Q.Dy.ψ (∑ p : Tri n, if p.1.1.val + 1 = p.1.2.val then b p else 0) : ℂ)
def InertWhittakerOfTestFunction (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (g : Q.x.G n) : ℂ :=
  ∫ b : Tri n → Q.y.K, Φ (Q.act 1 (Q.unipotentQuotientRepresentative b * g.val)) * conj (Q.inertBaseUnipotentCharacter b) ∂Measure.pi fun _ => Q.Dy.dx

def d1 {K : Type} [Field K] (h : Matrix (Fin m) (Fin m) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K := of fun i j =>
  if hi : i.val < m then (if hj : j.val < m then h ⟨i, hi⟩ ⟨j, hj⟩ else 0) else if i = j then 1 else 0
def per (W : Q.x.G (m + 1) → ℂ) : ℂ := LocalCorrespondence.iwasawaIntegral₂ Q.Dy fun h : Q.y.G m => LocalCorrespondence.ev W (d1 (Q.up h.val))
def kirillovProduct₂ (W W₁ : Q.x.G (m + 1) → ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.Dx fun h : Q.x.G m => LocalCorrespondence.ev W (d1 h.val) * conj (LocalCorrespondence.ev W₁ (d1 h.val))
def tr {n : ℕ} (g : Q.x.G n) (W : Q.x.G n → ℂ) : Q.x.G n → ℂ := fun a => W (a * g)
def Dist (σ : LocalCorrespondence.Irr Q.x (m + 1)) : Prop := ∀ W ∈ σ.Wh Q.Dx.ψ, ∀ h : Q.y.G (m + 1),
  Q.per (Q.tr (Matrix.GeneralLinearGroup.map Q.e.f h) W) = Q.per W
def InertTestFunctionOfWhittaker (W : Q.x.G (m + 1) → ℂ) (s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) : ℂ :=
  if h : ∃ g : Q.x.G (m + 1), Q.act 1 g.val = s then Q.per (Q.tr h.choose W) else 0
abbrev BorelMatrixSpace (n : ℕ) : Type := Matrix (Fin n) (Fin n) Q.x.K
instance : MeasurableSpace (Q.BorelMatrixSpace n) := borel _
def SMeas (μ : Measure (Q.BorelMatrixSpace n)) : Prop :=
  μ ≠ 0 ∧ IsFiniteMeasureOnCompacts μ ∧ μ {s | ¬ Q.InLocalSymmetricSpace s} = 0 ∧ ∀ g : Q.x.G n, μ.map (fun s : Q.BorelMatrixSpace n => (Q.act s g.val : Q.BorelMatrixSpace n)) = μ
def IsInertWhittakerValue (μ : Measure (Q.BorelMatrixSpace (m + 1))) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (σ : LocalCorrespondence.Irr Q.x (m + 1)) (b : ℂ) : Prop :=
  ∃ Wb ∈ σ.Wh Q.Dx.ψ, (∀ W ∈ σ.Wh Q.Dx.ψ, Q.kirillovProduct₂ Wb W = ∫ s : Q.BorelMatrixSpace (m + 1), Φ s * conj (Q.InertTestFunctionOfWhittaker W s) ∂μ) ∧ Wb 1 = b
end QL

open QL

def absMinor {G : Glob F k} (Q : QL G) {n : ℕ} (s : Matrix (Fin n) (Fin n) Q.x.K) (r : ℕ) (hr : r ≤ n) : ℝ :=
  ‖ArtinGalois.KA.lowMinor s r hr‖

end ArtinGalois.EllipticWhittakerLocal
