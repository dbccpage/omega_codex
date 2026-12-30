import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.ValueLaws
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc Polynomial
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} (B : Base p) {W : Basic} {L : LimitField p} {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

section One
variable {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

def Unram {M : Type} [One M] (η : Kˣ → M) : Prop := ∀ u : Kˣ, ‖(u : K)‖ = 1 → η u = 1

open Classical in
structure IsPar (π : Z.Form) (e : GQ) (η : Fin N → Kˣ →* ℂ_[p]ˣ) : Prop where
  smooth : SmoothChars η
  ram : ∀ i, ¬ Unram (η i) → Generic η ∧ ∀ j ≠ i, Unram (η j)
  euler : ∀ ϖ : Kˣ, ‖(ϖ : K)‖ < 1 → (∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(ϖ : K)‖) →
    π.H B.ι (e⁻¹ • B.v₀) = ∏ i with Unram (η i), (1 - C (η i ϖ : ℂ_[p]) * X)
  cen : ∃ ω, IsCC B π ω ∧ ∀ u, ω (decompositionEmbedding₃ B e (art K u)) = ∏ i, (η i u : ℂ_[p])

end One

variable {B} (X : Forms B W L Λ) (R A : Type) [CommRing R] [Algebra ℂ_[p] R] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Algebra R A]

structure Jet extends Limit p X.pts A where
  ι : Λ →+* A
  point : IsPoint ι
  has : ∀ a (s : X.pts → ℕ → ℂ_[p]), (∀ x : X.pts, Ultra.HasLim (s x) (x.1 a)) → Has s (ι a)
  η : ∀ v : B.PrimesAboveP L, Fin W.N → v.Kˣ →* Rˣ
  generic : ∀ v, Generic (η v)
  unram : ∀ v, ∃ i, ∀ j ≠ i, Unram (η v j)
  line : ∀ v : B.PrimesAboveP L, Line v.K W.N
  ω : ∀ v : B.PrimesAboveP L, GL (Fin W.N) v.K → R
  isSph : ∀ v, (line v).IsSph (η v) (ω v)
  isMax : ∀ v, (∀ i, Unram (η v i)) → (line v).IsMax
  e : B.PrimesAboveP L → ℕ → GQ
  emb : IsEmbSeq e
  η' : X.pts → ℕ → ∀ v : B.PrimesAboveP L, Fin W.N → v.Kˣ →* ℂ_[p]ˣ
  ω' : X.pts → ℕ → ∀ v : B.PrimesAboveP L, GL (Fin W.N) v.K → ℂ_[p]
  par : ∀ x : X.pts, ∀ᶠ m in NatHyperfilter, ∀ v, IsPar B (X.π x m) (e v m) (η' x m v) ∧ (line v).IsSph (η' x m v) (ω' x m v)
  trace : ∀ v u, Has (fun x m => ∑ i, η' x m v i u) (algebraMap R A (∑ i, η v i u))
  sph : ∀ v g, Has (ω' · · v g) (algebraMap R A (ω v g))
  ϰ : Ch L
  fix : IsFix ϰ
  ϰ_units : ∀ (v : B.PrimesAboveP L) (u : v.Kˣ), ‖(u : v.K)‖ = 1 → ∏ i, (η v i u : R) = algebraMap ℂ_[p] R (B.comp v.emb ϰ u)
  ϰ_p : ∏ v, ∏ i, (η v i (Values.pUnit _) : R) = algebraMap ℂ_[p] R (∏ v : B.PrimesAboveP L, B.comp v.emb ϰ (Values.pUnit _))

namespace Jet
variable {X R A} (J : Jet X R A) (V : Values B W)

abbrev _root_.ArtinSoluble.L.Multivectors.lvals (X : Forms B W L Λ) (t : Bool) (S' : ℕ → Set QPlace) (χ' : ℕ → GQ → ℂ_[p]) (x : X.pts) (m : ℕ) : ℂ_[p] :=
  NormalizedLValue B (V.per t) (Fam.twist B (X.π x m) (χ' m)) (S' m)

def Takes [B.Over L.toSubgroup] (ν : Ch L) : Prop :=
  ∀ S [Fact (IsLevel L.toSubgroup S)], X.S₀ ⊆ S → Z.UnrOut S ν → V.HasΘ X ν S ∧ ∀ t, (V.Θ X ν S t).IsOver ∧
    (edge B L S).Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ, χ = (edge B L S).θ ζ n * δ → ∀ χ' k S', IsLift B (tw ν χ) χ' k → Crit B W t k →
      Z.IsSetSeq S S' → ∃ (s : X.pts → ℕ → ℂ_[p]) (u : Aˣ), J.Has s u ∧
        J.Has (fun x m => s x m * lvals V X t S' χ' x m) (u * V.scal t J.ϰ n (tw ν χ) • (edge B L S).val J.ι (V.Θ X ν S t) χ)

variable (F : ∀ v : B.PrimesAboveP L, Model 𝔈 v.K) (𝒱 : Weight W.N)

structure IsScalars (G : ℕ → Subgroup GQ) (S : Set (Place p)) (S' T : ℕ → Set QPlace) (ρ : ℕ → ℝ) (E : Bool → Ch L → A)
    (μ : X.pts → ℕ → FinScalar F 𝒱) : Prop where
  bounded : ∃ C, ∀ x, ∀ᶠ m in NatHyperfilter, Bounded C (G m) (T m) (μ x m)
  nearly : ∀ x n, ∀ᶠ m in NatHyperfilter, Nearly J.line B (J.ω' x m) (G m) (T m) (J.e · m) n (ρ m) (μ x m)
  analytic : ∀ t (f : ℕ → GQ → ℂ_[p]), (∀ᶠ m in NatHyperfilter, Z.IsFn (G m) (S' m) (f m)) → (∀ m g, f m g = 0 ∨ f m g = 1) →
    ∃ a, J.Has (fun x m => μ x m t (f m)) a
  val : ∀ t (χ : Ch L) χ' k, Z.UnrOut S χ → IsLift B χ χ' k → Crit B W t k → ∃ e, J.Has e (E t χ) ∧ ∀ x, ∀ᶠ m in NatHyperfilter,
    μ x m (fun v => (J.line v).t (F v) 𝒱 t (B.comp v.emb χ)) (χ' m) = e x m * lvals V X t S' χ' x m

def HasScalars : Prop :=
  ∃ (c : Bool → Aˣ) (y : Bool → L.toSubgroup), ∀ G S S', Z.IsFieldSeq L.toSubgroup G → IsLevel L.toSubgroup S → X.S₀ ⊆ S → Z.IsSetSeq S S' →
    ∀ (φ : L.toSubgroup) U, Shrinks S φ U → ∃ (ρ : ℕ → ℝ) (b : ℕ → ℕ), (∀ m, 0 < ρ m) ∧
      ∀ d (q : ℕ → Fin d → QPlace), (∀ᶠ m in NatHyperfilter, AuxiliaryPlaces (U m) (b m) (q m)) → ∃ (P : A[X]) (r : ℕ) (μ : _), (∃ i, IsUnit (P.coeff i)) ∧
        J.IsScalars V F 𝒱 G S S' (fun m => plus (G m) (S' m) (q m)) ρ
          (fun t χ => (χ (y t / φ ^ r) : ℂ_[p]) • (c t * P.eval (algebraMap ℂ_[p] A (χ φ)))) μ

variable {F 𝒱} [B.Over L.toSubgroup]

def Interp (ν : Ch L) {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] (σ : Scalar F 𝒱 (Cl L.toSubgroup S) A) (t : Bool) (c : A)
    (y : L.toSubgroup) (P : Chars (Cl L.toSubgroup S) ℂ_[p] → Prop) : Prop :=
  (edge B L S).Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ, χ = (edge B L S).θ ζ n * δ → P χ →
    σ (fun v => (J.line v).t (F v) 𝒱 t (B.comp v.emb (tw ν χ))) (fn χ) =
      c * (χ (toCl _ S y) * V.scal t J.ϰ n (tw ν χ) : ℂ_[p]) • (edge B L S).val J.ι (V.Θ X ν S t) χ

end Jet
end ArtinSoluble.L.Multivectors
