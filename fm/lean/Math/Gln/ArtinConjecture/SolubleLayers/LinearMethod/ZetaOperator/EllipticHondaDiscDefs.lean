import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EisensteinKroneckerDefs
import Gln.ForMathlib.Compatibility.Statements
noncomputable section
open Filter Topology PowerSeries
open scoped ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime]

def ev (g : ℂ_[p]⟦X⟧) (x : ℂ_[p]) : ℂ_[p] := ∑' n, coeff n g * x ^ n

def Conv (g : ℂ_[p]⟦X⟧) : Prop := ∀ r : ℝ, 0 ≤ r → r < 1 → Tendsto (fun n => ‖coeff n g‖ * r ^ n) atTop (𝓝 0)

def SeriesBoundedBy (g : ℂ_[p]⟦X⟧) (C : ℝ) : Prop := ∀ n, ‖coeff n g‖ ≤ C

def Bdd (g : ℂ_[p]⟦X⟧) : Prop := ∃ C, SeriesBoundedBy g C

def IsDefinedOverWitt (g : ℂ_[p]⟦X⟧) : Prop := g ∈ Submodule.span ℂ_[p] {h : ℂ_[p]⟦X⟧ | ∀ n, coeff n h ∈ Witt p}

open Classical in
variable (p) in
def HondaQuasiLog₂ (m : ℕ) : ℂ_[p]⟦X⟧ := .mk fun n => if h : ∃ i : ℕ, n = p ^ (m + 2 * i) then ((p : ℂ_[p]) ^ h.choose)⁻¹ else 0

def ball {A : Type} [Zero A] [One A] (n : ℕ) (a x : Q2 p) : A := if ‖x - a‖ ≤ (p : ℝ)⁻¹ ^ n then 1 else 0

variable (𝔈 : Curve p) (s : Bool)

def lev (x : 𝔈.X) : ℂ_[p] :=
  Classical.epsilon fun t => ‖t - 𝔈.D.T x () (ppow p (rot s))‖ ≤ (p : ℝ)⁻¹ ∧ ev (HondaQuasiLog₂ p 0) t = 𝔈.q s x

def tor (a : Q2 p) : ℂ_[p] := lev 𝔈 s (a • 𝔈.ξ s)

def der (g : ℂ_[p]⟦X⟧) : ℂ_[p]⟦X⟧ := (𝔈.per s s)⁻¹ • (CompatibilityTheory.PowerSeries.derivative ℂ_[p] g * (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0))⁻¹)

def jet (g : ℂ_[p]⟦X⟧) (r : ℕ) (a : Q2 p) : ℂ_[p] := ev ((der 𝔈 s)^[r] g) (tor 𝔈 s a)

def Lam : ℂ_[p]⟦X⟧ := (𝔈.per s (!s) / (p : ℂ_[p]) ^ rot s) • HondaQuasiLog₂ p 1

structure IsFrob (ς : ℂ_[p] ≃+* ℂ_[p]) : Prop where
  norm : ∀ x, ‖ς x‖ = ‖x‖
  pow : ∀ x, ‖x‖ ≤ 1 → ‖ς x - x ^ p‖ < 1

variable {𝔈} {k : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈) (s : Bool)

structure Poles (m : ℕ) (f : ℂ → ℂ) : Prop where
  coprime : ¬ p ∣ m
  mero : ∀ z, MeromorphicAt f z
  an : ∀ z, ¬ AnalyticAt ℂ f z → ∃ x : k, z = m * Q.emb s x ∧ ∀ n : ℕ, ¬ IsIntegral ℤ ((p : k) ^ n * x)

structure IsQuasi (m : ℕ) (c : ℂ) (f : ℂ → ℂ) : Prop extends Poles Q s m f where
  per : ∀ x : k, IsIntegral ℤ x → ∀ z, ∀ᶠ w in 𝓝[≠] z, f (w + m * Q.emb s x) = f w + c * conj (m * Q.emb s x)

structure Rep (Ω : ℂ_[p]) (f : ℂ → ℂ → ℂ) (g : ℂ_[p]⟦X⟧) : Prop where
  conv : Conv g
  jets : ∃ L : AddSubgroup k, IsLattice L ∧ ∀ a ∈ away p L, AnalyticAt ℂ (f (conj (Q.emb s a))) (Q.emb s a) ∧
    ∀ r, Q.ι (iteratedDeriv r (f (conj (Q.emb s a))) (Q.emb s a)) = (-Ω) ^ r * jet 𝔈 s g r (Q.e a)

structure IsParam (Ω : ℂ_[p]) : Prop where
  ne : Ω ≠ 0
  rep : ∀ m f, IsQuasi Q s m 0 f → ∃ g, IsDefinedOverWitt g ∧ Rep Q s Ω (fun _ => f) g

end ArtinSoluble.L.Op.EllipticFunctions
