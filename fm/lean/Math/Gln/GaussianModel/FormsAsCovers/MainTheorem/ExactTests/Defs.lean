import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.LatticeTubes
import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.Defs
import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.LocalPolynomialNorm
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.ThickComplexes.Main

noncomputable section
namespace FormsAsCovers.Summit.Exact
open FormsAsCovers.Tests Filter
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Near (Rules NormOn Shallow)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X rename)
variable {P Q : Type}

structure Term (P : Type) where
  (f e : P → ℝ)
  Θ : Tests.Poly P

namespace Term
variable (t : Term P)

def first (D : P → ℝ) : P → ℝ := t.f * (D ⊓ t.e)

def poly (D : P → ℝ) : Tests.Poly P := X (t.first D) * t.Θ

def pull (ρ : Q → P) : Term Q := ⟨t.f ∘ ρ, t.e ∘ ρ, rename (· ∘ ρ) t.Θ⟩

instance instMul : Mul (Term P) := ⟨fun s t => ⟨s.f * t.f, s.e ⊓ t.e, s.Θ * t.Θ⟩⟩

instance : SMul ℝ (Term P) := ⟨fun c t => ⟨t.f, t.e, c • t.Θ⟩⟩

structure IsValid [Divisors P] (m : ℕ) : Prop where
  nonneg : 0 ≤ t.e
  bounded : ∃ c, ∀ p, |t.f p| ≤ c
  div : t.e ∈ (whole P).Div ∧ t.f * t.e ∈ (whole P).Div
  mem : t.Θ ∈ MvPolynomial.supported ℝ (whole P).Div
  homogeneous : t.Θ.IsHomogeneous m

end Term

structure Class (P : Type) where
  terms : ℕ → Multiset (Term P)

structure TheoryConstantsCost where
  C : ℕ
  K : ℝ
  layers : ℕ → ℝ
  one_le : 1 ≤ K
  pos (n) : 0 < layers n

def HasBoundedSlopeImage (T : Sheaves P) (K : ℝ) : Prop := ∀ ⦃G Z : P → ℝ⦄ ⦃t M⦄ ⦃a b : ℝ⦄ ⦃k n : ℕ⦄, -G ∈ T.Nef ∧ -G ⊔ 0 ∈ T.Nef → 0 ≤ Z → T.Dom 1 Z → 0 < k → 0 < n → 0 ≤ b →
  T.IsTest (fun _ => True) a t → (∀ N, T.LiesOn G N → |t N| ≤ b * (T.mass N + n * T.mass (T.cone (((n * k : ℕ) : ℝ)⁻¹ • Z) N))) → T.LiesOn G M →
    |t M| ≤ K * (b * T.mass M + a * (T.mass (T.cone ((k : ℝ)⁻¹ • Z) M) + T.mass M / k))

def HasBoundedSlopeImageOn (T : Sheaves P) (K : ℝ) (S : T.Ob → Prop) : Prop := ∀ ⦃Z : P → ℝ⦄ ⦃t M⦄ ⦃a b : ℝ⦄ ⦃k n : ℕ⦄, 0 ≤ Z → T.Dom 1 Z → 0 < k → 0 < n → 0 ≤ b →
  T.IsTest (fun _ => True) a t → (∀ N, S N → |t N| ≤ b * (T.mass N + n * T.mass (T.cone (((n * k : ℕ) : ℝ)⁻¹ • Z) N))) → S M →
    |t M| ≤ K * (b * T.mass M + a * (T.mass (T.cone ((k : ℝ)⁻¹ • Z) M) + T.mass M / k))

structure Fit (κ : TheoryConstantsCost) (T : Sheaves P) : Prop where
  rules : Rules T κ.C κ.K
  thick {E} : T.Eff E → Infinity.Norm.ThickAlong E T ∧ Shallow T E κ.K
  layered : Infinity.True.Layered T κ.K κ.layers
  quiet : HasBoundedSlopeImage T κ.K
  sub {C k} : -C ∈ T.Nef ∧ -C ⊔ 0 ∈ T.Nef → 0 ≤ k → k ∈ T.Nef → T.H - k ∈ T.Nef → Infinity.Thickness.Subtheory T fun M => T.LiesOn C M ∧ T.mass (T.cone k M) = 0
  calm : HasBoundedSlopeImageOn T κ.K fun _ => True

def Pulls [Divisors P] [Divisors Q] (ρ : Q → P) : Prop := ∀ ⦃u : P → ℝ⦄, IsConvex u → IsConvex (u ∘ ρ)

def point (V υ : P → ℝ) : P → ℝ := (υ ⊓ V) ⊔ 0

namespace Class
variable (ζ : Class P)

def poly (D : P → ℝ) (j : ℕ) : Tests.Poly P := ((ζ.terms j).map (·.poly D)).sum

def pull (ρ : Q → P) : Class Q := ⟨fun j => (ζ.terms j).map (·.pull ρ)⟩

instance instAdd : Add (Class P) := ⟨fun ζ ξ => ⟨ζ.terms + ξ.terms⟩⟩

instance : SMul ℝ (Class P) := ⟨fun c ζ => ⟨fun j => (ζ.terms j).map (c • ·)⟩⟩

instance instMul : Mul (Class P) := ⟨fun ζ ξ => ⟨fun j => (ζ.terms j).bind fun t => (ξ.terms j).map (t * ·)⟩⟩

def test (T : Sheaves P) (D : P → ℝ) (χ : T.Ob → ℝ) (M : T.Ob) : ℝ := limUnder (hyperfilter ℕ) fun j => T.op (ζ.poly D j) χ M

def HasNorm (T : Sheaves P) (D : P → ℝ) (a : ℝ) : Prop := ∀ᶠ j in atTop, NormOn T (fun _ => True) (ζ.poly D j) a

variable [Divisors P] (V : P → ℝ) (H Z : P × ℝ → ℝ) (κ : TheoryConstantsCost) (m : ℕ) (B : ℝ)

def IsValid : Prop := ∀ j, ∀ t ∈ ζ.terms j, t.IsValid m

def IsExact : Prop := ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ᶠ T in (whole Y).rich, Fit κ T →
  ∀ R ≥ (1 : ℝ), R • T.H - H ∘ σ ∈ T.Nef → ∀ N ≥ (1 : ℝ), T.H - N • Z ∘ σ ∈ T.Nef →
    (ζ.pull (σ · |>.1)).HasNorm T (point (V ∘ Prod.fst) Prod.snd ∘ σ) (B * R ^ (m + 1) / N)

def _root_.FormsAsCovers.Summit.Exact.thin (δ : ℝ) (x : P × ℝ) : P × ℝ := (x.1, δ⁻¹ * x.2)

def IsThin : Prop := ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∃ A > (0 : ℝ), ∃ B N₀ : ℝ, ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ᶠ T in (whole Y).rich,
  Fit κ T → ∀ N ≥ N₀, (∀ θ ∈ ({1, δ} : Set ℝ), R • T.H - H ∘ thin θ ∘ σ ∈ T.Nef ∧ T.H - (θ * N) • Z ∘ thin θ ∘ σ ∈ T.Nef) → T.Dom N⁻¹ (Near.Line.pt ∘ σ) →
    letI t (θ : ℝ) (j : ℕ) := (θ * N) • (ζ.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ thin θ ∘ σ) j
    ∀ᶠ j in atTop, ∀ χ, T.IsTest (fun _ => True) 1 χ → ∀ M, T.LiesOn ((δ • V ∘ Prod.fst - Near.Line.pt) ∘ σ) M →
      |T.op (t 1 j - t δ j) χ M| ≤ ε * T.mass M + B * T.mass (T.cone (A • Near.Line.pt ∘ σ) M)

end Class
end FormsAsCovers.Summit.Exact
