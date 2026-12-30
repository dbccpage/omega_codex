import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.Defs
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
variable {p : ℕ} [Fact p.Prime] (K : PField p) [FiniteDimensional ℚ_[p] K] (N : ℕ) [NeZero N]

def NormalClosureIntegers : Subring (PadicAlgCl p) :=
  (IntermediateField.normalClosure ℚ_[p] K (PadicAlgCl p)).toSubring ⊓ (C.Rec.padicComplexIntegers₄ p).comap (algebraMap _ ℂ_[p])

def pw (w u : ℂ_[p]) : ℂ_[p] := NormedSpace.exp (w * P.padicLogarithm (u * (p : ℂ_[p]) ^ Int.log p ‖u‖))

def small : Submodule (C.Rec.padicComplexIntegers₄ p) (Emb p K → ℂ_[p]) := .span _ {c | ∃ z : K, ‖z‖ < 1 ∧ c = fun σ => embIn ℂ_[p] σ z}

abbrev Mats : Type := Emb p K → Matrix (Fin N) (Fin N) ℂ_[p]

@[ext] structure AffinoidPoint where
  w : ℂ_[p]
  y : Mats K N
  le : ‖w‖ ≤ 1
  mem : ∃ z : Kˣ, ‖(z : K)‖ ≤ 1 ∧ (∀ σ i j, ‖y σ i j‖ ≤ ‖(z : K)‖) ∧
    ∀ i, (fun σ => y σ i 0 / embIn ℂ_[p] σ z - if i = 0 then 1 else 0) ∈ small K

def Fn : Type := AffinoidPoint K N → ℂ_[p]
instance : CommRing (Fn K N) := inferInstanceAs (CommRing (AffinoidPoint K N → ℂ_[p]))
instance : Algebra (NormalClosureIntegers K)[X] (Fn K N) :=
  RingHom.toAlgebra (S := Fn K N) (Pi.ringHom fun ω : AffinoidPoint K N => (Polynomial.aeval (R := NormalClosureIntegers K) ω.w).toRingHom)

variable {K N}

def mats (x : Matrix (Fin N) (Fin N) K) : Mats K N := fun σ => x.map (embIn ℂ_[p] σ)

def AffinoidPoint.mul (ω : AffinoidPoint K N) (x : GL (Fin N) K) : AffinoidPoint K N := if h : ∃ ω' : AffinoidPoint K N, ω'.w = ω.w ∧ ω'.y = mats x.val * ω.y then h.choose else ω

variable (s : Bool) (𝒱 : Weight N)

def gen (u : Emb p K → 𝒱.d) (m : Emb p K → Fin N → ℕ) (w : ℂ_[p]) (y : Mats K N) : ℂ_[p] :=
  pw w (∏ σ ∈ cmType K !s, y σ 0 0) * ∏ σ, (𝒱.ρ (y σ)).mulVec (𝒱.vec ·) (u σ) * ∏ i, (y σ i 0 / y σ 0 0) ^ m σ i

def top (w : ℂ_[p]) (y : Mats K N) : ℂ_[p] := pw w (∏ σ ∈ cmType K !s, y σ 0 0) *
  ∏ σ, ∏ i : Fin N, ((y σ).submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det ^ (𝒱.hw i - if h : i.1 + 1 < N then 𝒱.hw ⟨_, h⟩ else 0)

def polys (S : Finset (Emb p K)) : Submodule (NormalClosureIntegers K)[X] (Fn K N) :=
  .span _ {f | ∃ (k : ℕ) (u m : _), (∀ σ ∉ S, m σ = 0) ∧ ∀ ω, f ω = gen s 𝒱 u m ω.w ω.y / (p : ℂ_[p]) ^ k}

variable (K) in
def crit : Submodule (NormalClosureIntegers K)[X] (Fn K N) :=
  .span _ {f | (∀ ω, ‖f ω‖ ≤ 1) ∧ ∀ ε > (0 : ℝ), ∃ g ∈ polys s 𝒱 (cmType K !s), ∀ ω, ‖f ω - g ω‖ ≤ ε}

variable (K) in
def Crit : Type := crit K s 𝒱
instance : AddCommGroup (Crit K s 𝒱) := inferInstanceAs (AddCommGroup (crit K s 𝒱))
instance : Module (NormalClosureIntegers K)[X] (Crit K s 𝒱) := inferInstanceAs (Module (NormalClosureIntegers K)[X] (crit K s 𝒱))

namespace Crit
variable {s 𝒱} in
@[coe] def fn (f : Crit K s 𝒱) : AffinoidPoint K N → ℂ_[p] := Subtype.val (p := (· ∈ crit K s 𝒱)) f
instance : CoeFun (Crit K s 𝒱) fun _ => AffinoidPoint K N → ℂ_[p] := ⟨fn⟩

def of (φ : ℂ_[p] → Mats K N → ℂ_[p]) : Crit K s 𝒱 := Classical.epsilon fun f : Crit K s 𝒱 => ∀ ω, f ω = φ ω.w ω.y

def act (x : GL (Fin N) K) : Module.End (NormalClosureIntegers K)[X] (Crit K s 𝒱) :=
  Classical.epsilon fun A : Module.End (NormalClosureIntegers K)[X] (Crit K s 𝒱) => ∀ (f : Crit K s 𝒱) ω, A f ω = f (ω.mul x)

def fil (S : Finset (Emb p K)) : Submodule (NormalClosureIntegers K)[X] (Crit K s 𝒱) :=
  .span _ {f | ∀ ε > (0 : ℝ), ∃ g ∈ polys s 𝒱 S, ∀ ω : AffinoidPoint K N, ω.w = 0 → ‖f ω - g ω‖ ≤ ε}

def ofRow (r : (Emb p K → 𝒱.d) → NormalClosureIntegers K) : Crit K s 𝒱 := ∑ u, Polynomial.C (r u) • of s 𝒱 (gen s 𝒱 u 0)
end Crit

def integralEmbedding (σ : Emb p K) (z : K) : NormalClosureIntegers K := if h : σ z ∈ NormalClosureIntegers K then ⟨_, h⟩ else 0

def rho (x : GL (Fin N) K) : 𝒱.End K (NormalClosureIntegers K) := 𝒱.tens fun σ => 𝒱.ρ (x.val.map (integralEmbedding σ))

variable (K) (R : Type) [CommRing R] [Algebra (NormalClosureIntegers K)[X] R]

def Near (e : ℕ) (φ : ℂ_[p] → ℂ_[p]) (Q : (NormalClosureIntegers K)[X]) : Prop := ∀ w : ℂ_[p], ‖w‖ ≤ 1 → ‖φ w - Q.aeval w‖ ≤ (p : ℝ)⁻¹ ^ e

def atW (φ : ℂ_[p] → ℂ_[p]) : R := Classical.epsilon fun a => ∀ e Q, Near K e φ Q → (p : R) ^ e ∣ a - algebraMap _ R Q

variable {K}

def characterPow (z : K) : R := atW K R fun w => pw w (∏ σ ∈ cmType K !s, embIn ℂ_[p] σ z)

end ArtinAllFields.EF.An
