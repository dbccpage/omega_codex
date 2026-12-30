import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Defs
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {X V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]

def Under (𝔅 : Set (X → ℂ_[p])) (c : ℝ) (f : X → V) : Prop := ∀ (d : X →₀ ℂ_[p]) (r : ℝ), 0 ≤ r →
  (∀ g ∈ 𝔅, ‖Finsupp.linearCombination ℂ_[p] g d‖ ≤ r) → ‖Finsupp.linearCombination ℂ_[p] f d‖ ≤ c * r

section
variable (K N) (s : Bool) (h : ℕ)

def movingMonomials : Set (GL (Fin N) K → ℂ_[p]) := {f | ∃ (a : Matrix (Fin N) (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ), (∀ i j, ‖a i j‖ ≤ (p : ℝ) ^ h) ∧
  ∀ x, f x = if ∀ i j, ‖x i j - a i j‖ ≤ (p : ℝ)⁻¹ ^ h then ∏ σ ∈ cmType K !s, ∏ i, ∏ j, (embIn ℂ_[p] σ (x i j - a i j) * p / p ^ h) ^ m σ i j else 0}

def rigidMonomials : Set (GL (Fin N) K → ℂ_[p]) := {f | ∃ m : Emb p K → Fin N → Fin N → ℕ, (∀ σ i j, m σ i j ≤ h) ∧
  ∀ x, f x = ∏ σ ∈ cmType K s, (∏ i, ∏ j, embIn ℂ_[p] σ (x⁻¹ i j) ^ m σ i j) / embIn ℂ_[p] σ x.det ^ N}

def doms : Set (GL (Fin N) K → ℂ_[p]) := .image2 (· * ·) (movingMonomials N K s h) (rigidMonomials N K s h)
end

section
variable (F : Model 𝔈 K) (s : Bool) (Ψ : Matrix (Fin N) (Fin N) K → ℂ_[p]) (g Q : MvPolynomial (F.Idx N) ℂ_[p])

def cfn (x : GL (Fin N) K) : ℂ_[p] := Ψ x * g.eval (fun i => embIn ℂ_[p] (F.emb (!s, i.1)) (x i.2.1 i.2.2)) *
  Q.eval (fun i => embIn ℂ_[p] (F.emb (s, i.1)) (x⁻¹ i.2.2 i.2.1)) / ∏ σ ∈ cmType K s, embIn ℂ_[p] σ x.det ^ N

def polynomialClassVector : C.Rec.M p (F.Idx N) := F.cls s Ψ (fun x => g.eval fun i => F.coord s (F.emb (!s, i.1)) x i.2.1 i.2.2) Q

structure IsDirac (d : ℕ → GL (Fin N) K →₀ C.Rec.M p (F.Idx N)) : Prop where
  cauchy : ∀ h, UniformCauchySeqOn (fun n (f : GL (Fin N) K → ℂ_[p]) => (d n).sum fun x v => f x • v) atTop (doms N K s h)
  lim : ∀ Ψ g Q, IsCc Ψ → Tendsto (fun n => (d n).sum fun x v => cfn F s Ψ g Q x • v) atTop (𝓝 (polynomialClassVector F s Ψ g Q))

variable (N) in
def dirac : ℕ → GL (Fin N) K →₀ C.Rec.M p (F.Idx N) := Classical.epsilon (IsDirac F s)

def tt (f : GL (Fin N) K → V) (α : C.Rec.Pole p (F.Idx N)) : V := limUnder atTop fun n => (dirac N F s n).sum fun x v => v α • f x
end

def idOrInverseTranspose {R : Type} [CommRing R] : Bool → GL (Fin N) R →* GL (Fin N) R
  | true => .id _
  | false => .mk' (fun x => ⟨x⁻¹.val.transpose, x.val.transpose, by rw [← Matrix.transpose_mul, x.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, x.inv_mul, Matrix.transpose_one]⟩) fun x y =>
      Units.ext (by simp only [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

variable (N) in
structure Par where
  s : Bool
  𝒱 : Weight N
  o : Bool
  k : ℤ

namespace Par
variable [NeZero N] (P : Par N)

def big : ℤ := N + |P.k| + ∑ i, P.𝒱.hw i

def cut (x : GL (Fin N) K) : ℂ_[p] := if idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N then algHom (fun _ => P.k) x.det else 0

def coef (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N) (x : GL (Fin N) K) : ℂ_[p] := P.cut x * f (ω.mul (idOrInverseTranspose P.o x))

variable (K) in
def coefs : Set (GL (Fin N) K → ℂ_[p]) := {φ | ∃ f ω, φ = P.coef f ω}

def hi (w : ℂ_[p]) (x : GL (Fin N) K) : ℂ_[p] := P.cut x * top P.s P.𝒱 w (mats (idOrInverseTranspose P.o x).val)

variable (R : Type) [CommRing R] [Algebra (NormalClosureIntegers K)[X] R]

def hiIn (x : GL (Fin N) K) : R := atW K R (P.hi · x)

variable {R}

def IsCoef (φ : GL (Fin N) K → R) : Prop := ∀ (d : GL (Fin N) K →₀ (NormalClosureIntegers K)[X]) (e : ℕ),
  (∀ f ω, ‖d.sum fun x Q => Q.aeval ω.w * P.coef f ω x‖ ≤ (p : ℝ)⁻¹ ^ e) → (p : R) ^ e ∣ d.sum fun x Q => Q • φ x

end Par
end ArtinAllFields.EF.An
