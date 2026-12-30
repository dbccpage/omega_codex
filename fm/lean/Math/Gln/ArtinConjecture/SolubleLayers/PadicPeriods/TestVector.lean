import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryField
import Gln.ForMathlib.Compatibility.Statements
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Defs

open Filter Topology
open scoped Matrix

namespace ArtinSoluble.P
open Phase
noncomputable section
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]

def Boundary.tm (B : Boundary p C) (n : ℕ) : B.T →*₀ C :=
  B.sharp.comp (B.fr⁻¹ ^ n : B.T ≃+* B.T).toRingHom.toMonoidWithZeroHom

def Boundary.Log (B : Boundary p C) (f n j : ℕ) (x : B.T) : C :=
  ∑' i : ℤ, (p : C) ^ (-i) * B.tm n (frobeniusZPow p (j + f * i) x)

def Boundary.type (B : Boundary p C) {κ : Type} [Field κ] [CharP κ p] (τ₀ : κ →+* B.k) (j : ℕ) :
    WittVector p κ →+* C := B.j.comp (WittVector.map (τ₀.comp (iterateFrobenius κ p j)))

structure Cover (B : Boundary p C) (f : ℕ) (κ : Type) [Field κ] [Fintype κ] [CharP κ p]
    extends Phase.LT p B.T f κ where
  τ₀ : κ →+* B.k
  emb_eq : emb = B.jT.comp τ₀
  Log_linear : ∀ (n j : ℕ) (a : WittVector p κ) (x y : X),
    B.Log f n j (c (a • x + y)) = B.type τ₀ j a * B.Log f n j (c x) + B.Log f n j (c y)
  Log_ξ : ∀ n, B.Log f n n (c ξ) = 0
  norm_ξ : ‖ξ‖ ^ (p ^ f - 1) = (p : ℝ)⁻¹ ^ p ^ f
  weil : ∀ (a : WittVector p κ) (x : ℚ_[p]) (n : ℕ),
    ∑ j ∈ Finset.range f, B.type τ₀ j a = algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] _ x) →
      B.tm n (E (a • ξ)) = algebraMap (PadicAlgCl p) C (B.e (.ofAdd (x / (p : ℚ_[p]) ^ n)))

variable {d : Type} [Fintype d] [DecidableEq d] {κ : Type} [Field κ] [Fintype κ] [CharP κ p]

abbrev Mon (d : Type) [Fintype d] [DecidableEq d] (D : ℕ) : Type := (Finset.univ : Finset d).finsuppAntidiag D

def sym (D : ℕ) (g : Matrix d d C) : Matrix (Mon d D) (Mon d D) C := .of fun k k' =>
  g.det * MvPolynomial.coeff k'.1 (∏ i, (∑ j, MvPolynomial.C (g i j) * MvPolynomial.X j) ^ k.1 i)

namespace Cover
variable {B : Boundary p C} {f : ℕ} (L : Cover B f κ) (n : ℕ)

def IsTaylor (Φ : (d → WittVector p κ) → C) (A : (d → WittVector p κ) → MvPowerSeries (d × Fin (f - 1)) C) : Prop :=
  ∃ h : ℕ, ∀ b, ConvOn ((p : ℝ)⁻¹ ^ h) (A b) ∧ ∀ a : d → WittVector p κ, (∀ i, (p : WittVector p κ) ^ h ∣ a i) →
    Φ (b + a) = sumAt (A b) fun s => B.type L.τ₀ (n + 1 + s.2) (a s.1)

def IsAnalytic (Φ : (d → WittVector p κ) → C) : Prop := ∃ A, L.IsTaylor n Φ A

def log (v : d → L.X) (s : d × Fin (f - 1)) : C :=
  B.Log f n (n + 1 + s.2) (L.c (v s.1)) / B.Log f n (n + 1 + s.2) (L.c L.ξ)

def testVectorSum (A : (d → WittVector p κ) → MvPowerSeries (d × Fin (f - 1)) C) (k : d →₀ ℕ) (α : Idx p d) (h : ℕ) : C :=
  ∑ b : d → TruncatedWittVector p h κ, L.res (B.tm n) h (fun i => (b i).out)
    (fun v => sumAt (A fun i => (b i).out) (L.log n v) / ∏ i, B.Log f n n (L.c (v i)) ^ (k i + 1)) α

def tv (Φ : (d → WittVector p κ) → C) (k : d →₀ ℕ) (α : Idx p d) : C :=
  limUnder atTop (L.testVectorSum n (Classical.epsilon (L.IsTaylor n Φ)) k α)

end Cover

variable (p κ d) in
structure Order (𝔅 : Type) [Ring 𝔅] [Algebra (WittVector p κ) 𝔅] where
  tr : 𝔅 →ₗ[WittVector p κ] WittVector p κ
  b : Module.Basis d (WittVector p κ) 𝔅
  orth : ∀ i j, tr (b i * b j) = 0 ↔ i ≠ j
  lg : 𝔅ˣ → WittVector p κ
  lg_eq : ∀ᶠ h in atTop, ∀ (g : 𝔅ˣ) (y : 𝔅), g.val = 1 + (p : WittVector p κ) ^ h • y →
    ∃ u v : WittVector p κ, lg g = p ^ h * tr y + p ^ (2 * h) * tr (y * y) * u + p ^ (3 * h) * v

variable {𝔅 : Type} [Ring 𝔅] [Algebra (WittVector p κ) 𝔅] {ν : Type} [Fintype ν] [DecidableEq ν]

def Order.mat (O : Order p d κ 𝔅) (g g' : 𝔅ˣ) : Matrix d d (WittVector p κ) :=
  LinearMap.toMatrix O.b O.b (LinearMap.mulLeftRight _ (g.val, g'⁻¹.val))

structure IsSymbol {B : Boundary p C} {f : ℕ} (L : Cover B f κ) (O : Order p d κ 𝔅) (n D : ℕ)
    (U : 𝔅ˣ → Matrix ν ν C) (Φ : Mon d D → 𝔅 → Matrix ν ν C) : Prop where
  analytic : ∀ k i j, L.IsAnalytic n fun b => Φ k (O.b.equivFun.symm b) i j
  support : ∀ k x, ¬ IsUnit x → Φ k x = 0
  equivariant : ∀ (g g' : 𝔅ˣ) k x, Φ k (g * x * ↑g'⁻¹) =
    ∑ k', sym D ((O.mat g g').map (B.type L.τ₀ n)) k k' • (U g * Φ k' x * U g'⁻¹)

def testVector {B : Boundary p C} {f : ℕ} (L : Cover B f κ) (O : Order p d κ 𝔅) (n : ℕ) {D : ℕ}
    (Φ : Mon d D → 𝔅 → Matrix ν ν C) (α : Idx p d) : Matrix ν ν C :=
  .of fun i j => ∑ k, L.tv n (fun b => Φ k (O.b.equivFun.symm b) i j) k.1 α

variable (p) in
def P2_3 : Prop :=
  7 ≤ p → ∀ (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (B : Boundary p C) (f : ℕ)
    (κ : Type) [Field κ] [Fintype κ] [CharP κ p] (L : Cover B f κ) (d : Type) [Fintype d] [DecidableEq d]
    (𝔅 : Type) [Ring 𝔅] [Algebra (WittVector p κ) 𝔅] (O : Order p d κ 𝔅)
    (ν : Type) [Fintype ν] [DecidableEq ν] (V : 𝔅ˣ →* Matrix ν ν C) (s : Finset C)
    (σ : Type) [Fintype σ] (π : 𝔅ˣ →* Multiplicative (σ → ℤ_[p])) (ℓ : σ → ℚ_[p]),
    (∀ c ∈ s, B.j.IsIntegralElem c) → (∀ g i j, V g i j ∈ Subring.closure (Set.range B.j ∪ s)) →
    (∀ δ > 0, ∃ h : ℕ, ∀ g : 𝔅ˣ, (p : 𝔅) ^ h ∣ g - 1 → ∀ i j, ‖(V g - 1) i j‖ ≤ δ) →
    (∀ X, (∀ g g', Commute X (V (g * g' * g⁻¹ * g'⁻¹))) → ∃ c : C, X = c • 1) →
    (∀ g, ∑ j ∈ Finset.range f, B.type L.τ₀ j (O.lg g) =
      algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] _ (∑ i, ℓ i * (π g).toAdd i))) →
    ∃ a : Idx p d → ν → ν → MvPowerSeries σ B.F,
      (∀ α i j μ, (a α i j).coeff μ ∈ B.O s) ∧ (∀ i j μ, ∃ m, B.Null m fun α => (a α i j).coeff μ) ∧
      ∀ χ : Chars p σ, (∃ m, ∀ i j, B.Null m fun α => ev (a α i j) χ) ∧
        ∀ᶠ n in atTop, ∀ (D : ℕ) (Φ : Mon d D → 𝔅 → Matrix ν ν C), Φ ≠ 0 →
          IsSymbol L O n D (fun g => algebraMap (PadicAlgCl p) C ((B.θ ℓ n * χ) (π g)) • V g) Φ →
            ∃ c : C, c ≠ 0 ∧ ∀ α i j, testVector L O n Φ α i j = c * B.ι n (ev (a α i j) χ)

end
end ArtinSoluble.P
