import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Defs
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
open scoped Classical
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K) {B T κ : Type} [Ring B] [Monoid T]

variable (p) in
def psum (x : κ → B) : B := Classical.epsilon fun y => ∀ e : ℕ, ∀ᶠ s in atTop, (p : B) ^ e ∣ y - ∑ i ∈ s, x i

variable (p) in
def padicIntegral [TopologicalSpace κ] (m : Set κ → B) (f : κ → B) : B :=
  Classical.epsilon fun y => ∀ (e : ℕ) g, IsCc g → (∀ x, (p : B) ^ e ∣ f x - g x) → (p : B) ^ e ∣ y - ∑ᶠ r, m (g ⁻¹' {r}) * r

section
variable (j : Z2 p →+* B) (ψ : Kˣ → T) (J : Subgroup (GL (Fin N) K)) (σ H : GL (Fin N) K → B) (t : T → Pole p (F.Idx N) → B)

def mv (g h : GL (Fin N) K) (c : T) (β : Pole p (F.Idx N)) : B :=
  psum p fun α => j (𝔈.mat (F.mulMat g⁻¹.1 h⁻¹.1) α β) * t (c * ψ (g * h).det⁻¹) α

structure IsVec : Prop where
  null : ∀ c (e : ℕ), ∀ᶠ α in cofinite, (p : B) ^ e ∣ t c α
  act : ∀ g ∈ J, ∀ h ∈ J, ∀ c β, σ h * mv F j ψ t g h c β * σ g = t c β

structure IsHecke : Prop where
  compact : HasCompactSupport H
  act : ∀ g ∈ J, ∀ h ∈ J, ∀ x, H (g * x * h) = σ h * H x * σ g

def conv (c : T) (β : Pole p (F.Idx N)) : B := ∑ᶠ q : GL (Fin N) K ⧸ J, H q.out⁻¹ * mv F j ψ t 1 q.out⁻¹ c β
end

variable [HasQuad K] [Algebra (NormalClosureIntegers K)[X] B] (P : Par N) (ρ : GL (Fin N) K → B)

variable (K B) in
def integersToAlgebraHom : Z2 p →+* B := (algebraMap (NormalClosureIntegers K)[X] B).comp (Polynomial.C.comp (algebraMap (Z2 p) (NormalClosureIntegers K)))

namespace Par

structure IsSub : Prop where
  complete : IsAdicComplete (Ideal.span {(p : (NormalClosureIntegers K)[X])}) B
  free : IsAddTorsionFree B
  one : ρ 1 = 1
  mul : ∀ x ∈ mon K N, ∀ y ∈ mon K N, ρ (x * y) = ρ y * ρ x
  le : ∃ c : ℕ, ∀ (d : GL (Fin N) K →₀ (NormalClosureIntegers K)[X]) (e : ℕ), (∀ x ∈ d.support, x ∈ mon K N) →
    (∀ (f : Crit K P.s P.𝒱) (ω : AffinoidPoint K N), ‖d.sum fun x Q => Q.aeval ω.w * f (ω.mul x)‖ ≤ (p : ℝ)⁻¹ ^ (e + c)) → (p : B) ^ e ∣ d.sum fun x Q => Q • ρ x

variable (K) in
def J : Subgroup (GL (Fin N) K) := (iwahoriSubgroup₈ K N).comap (idOrInverseTranspose P.o)

def hk (y x : GL (Fin N) K) : B := if ∃ g ∈ iwahoriSubgroup₈ K N, ∃ h ∈ iwahoriSubgroup₈ K N, idOrInverseTranspose P.o x = g * y * h then integersToAlgebraHom K B (cycPow P.k x.val.det) * ρ (idOrInverseTranspose P.o x) else 0

end Par

variable [Fact (7 ≤ p)] {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Vec.Site K E)
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [Algebra (NormalClosureIntegers K)[X] Λ]

def IsCts (ℓ : E.𝔸 Λ →ₗ[Λ] Λ) : Prop := ∀ e : ℕ, (∃ k : ℕ, ∀ x ∈ E.𝕀 Λ ^ k, ℓ x ∈ IsLocalRing.maximalIdeal Λ ^ e) ∧
  ∀ x, ∃ U : OpenSubgroup G, ∀ a ∈ Iwasawa.augIdeal Λ (U : Set G), ℓ (algebraMap _ _ a * x) ∈ IsLocalRing.maximalIdeal Λ ^ e

structure IsTest (t : G → Pole p (F.Idx N) → B) : Prop extends IsVec F (integersToAlgebraHom K B) S.π (P.J K) (P.hk ρ 1) t where
  cts : ∀ e : ℕ, ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ c α, (p : B) ^ e ∣ t (c * u) α - t c α

variable (Z : (G → Pole p (F.Idx N) → B) →ₗ[(NormalClosureIntegers K)[X]] Λ)

open Vec.CoefficientExtension₂ in
def HasBdry (θ : E.𝔸 Λ) : Prop := ∀ (ℓ : E.𝔸 Λ →ₗ[Λ] Λ) (ℓ₀ : E.𝔸 (Z2 p) →ₗ[Z2 p] Z2 p), IsCts ℓ → IsCts ℓ₀ →
  (∀ x, ℓ (E.spec (algebraMap (Z2 p) Λ) x) = algebraMap _ Λ (ℓ₀ x)) →
  ℓ θ = Z fun c α => padicIntegral p (fun U => integersToAlgebraHom K B (ℓ₀ ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * EF.Op.meas F P.s S (Z2 p) α U))) (P.hk ρ 1)

def Eig (H : GL (Fin N) K → B) (n : ℕ) (a : Λ) : Prop := ∀ t, IsTest F P ρ S t → n * Z (conv F (integersToAlgebraHom K B) S.π (P.J K) H t) = a * Z t

end ArtinAllFields.EF.An
