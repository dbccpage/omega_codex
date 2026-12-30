import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.Defs
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RecursiveContinuation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Statement

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
variable {𝕜 : Type} [RCLike 𝕜] {n l : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def vectorDerivative (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (p : Fin n × Fin n × Bool) (v : X) : X :=
  deriv (fun t : ℝ => R (Matrix.isUnit_exp ((t : 𝕜) • single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1))).unit v) 0
def vectorWordDerivative (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (w : List (Fin n × Fin n × Bool)) (v : X) : X := w.foldr (vectorDerivative R) v
def Ctv (𝔑 : ℕ → X → ℝ → Prop) (𝒱 : Submodule ℂ X) (ℓ : X →ₗ[ℂ] ℂ) : Prop := ∃ (N : ℕ) (C : ℝ), ∀ v ∈ 𝒱, ∀ B, 𝔑 N v B → ‖ℓ v‖ ≤ C * B
structure SmoothVectorSpace (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) : Prop where
  tr : ∀ v ∈ 𝒱, ∀ g, R g v ∈ 𝒱
  fl : ∀ v ∈ 𝒱, ∀ p, vectorDerivative R p v ∈ 𝒱
  dl : ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, ∀ (a : ℂ) p, vectorDerivative R p (a • v + v') = a • vectorDerivative R p v + vectorDerivative R p v'
  nb : ∀ v ∈ 𝒱, ∀ N, ∃ B, 𝔑 N v B
  nm : ∀ N v B B', 𝔑 (N + 1) v B → B ≤ B' → 𝔑 N v B' ∧ 𝔑 (N + 1) v B'
  nl : ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, ∀ (a : ℂ) N B B', 𝔑 N v B → 𝔑 N v' B' → 𝔑 N (a • v + v') (‖a‖ * B + B')
  nd : ∀ v ∈ 𝒱, ∀ N B p, 𝔑 (N + 1) v B → 𝔑 N (vectorDerivative R p v) B
  ng : ∀ N, ∃ (K : ℝ) (M : ℕ), ∀ v ∈ 𝒱, ∀ (B : ℝ) (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → 𝔑 N v B → 𝔑 N (R g v) (K * C ^ M * B)
  smoothAtAndDerivativeEq : ∀ ℓ, Ctv 𝔑 𝒱 ℓ → ∀ v ∈ 𝒱, SmoothAt (MonoidHom.id _) (fun g => ℓ (R g v)) ∧ ∀ p g, fld p (fun g => ℓ (R g v)) g = ℓ (R g (vectorDerivative R p v))
def TwistedWhittakerCoefficient (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (v : X) (g : GL (Fin n) 𝕜) : ℂ := ℓ (R g v) * mp g.val.det z
def Emb (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (z : ℂ) (L : List CharacterEntry) (τ : X →ₗ[ℂ] ℂ) : Prop := L.length = n ∧ (∃ v ∈ 𝒱, τ v ≠ 0) ∧ Ctv 𝔑 𝒱 τ ∧
  ∀ v ∈ 𝒱, ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ), Uni y → TwistedWhittakerCoefficient R τ z v (y * dg t) = (∏ i : Fin n, ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val)) * τ v
def blockOneEmbedding : GL (Fin l) 𝕜 →* GL (Fin (1 + l)) 𝕜 where
  toFun h := bl 1 h
  map_one' := Units.ext (by simp [bl])
  map_mul' a b := Units.ext (by simp [bl, fromBlocks_multiply])
def a1 (t : 𝕜ˣ) : GL (Fin (1 + l)) 𝕜 := bl (dg fun _ : Fin 1 => t) 1
def i0 : Fin (1 + l) := Fin.castAdd l 0
def lw (a : Fin l) : Fin (1 + l) := Fin.natAdd 1 a
structure IsParabolicEquivariantFunctional (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (z : ℂ) (x : CharacterEntry) (ℓ : X →ₗ[ℂ] ℂ) : Prop where
  ne : ∃ v ∈ 𝒱, ℓ v ≠ 0
  ct : Ctv 𝔑 𝒱 ℓ
  hi : ∀ v ∈ 𝒱, ∀ u : Fin 1 → Fin l → 𝕜, ℓ (R (hi u) v) = ℓ v
  tor : ∀ v ∈ 𝒱, ∀ t : GL (Fin 1) 𝕜, TwistedWhittakerCoefficient R ℓ z v (bl t 1) = ch x (dt t) * mp t.val.det ((l : ℂ) / 2) * ℓ v
  ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin l) 𝕜, Uni y → ℓ (R (bl 1 y) v) = ek (sup 0 y) * ℓ v
def ReciprocalGammaProduct (𝕜 : Type) [RCLike 𝕜] (l : ℕ) (p p' : Multiset ℂ) (ξ : CharacterEntry) : ℂ := (p.map fun z => (Gamma (rA 𝕜 ξ + (l : ℂ) / 2 + z))⁻¹).prod *
  if dd 𝕜 = 1 then 1 else (p'.map fun z => (Gamma (rB 𝕜 ξ + (l : ℂ) / 2 + z))⁻¹).prod

variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
structure WhittakerFunctionalSetting (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (p p' : Multiset ℂ) (kL kR : 𝕜ˣ → ℂ) : Prop extends SmoothVectorSpace R 𝒱 𝔑 where
  ct : Ctv 𝔑 𝒱 ℓ
  ne : ∃ v ∈ 𝒱, ℓ v ≠ 0
  ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin n) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v
  ia : ∀ v ∈ 𝒱, InfAt (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ z v) p
  ib : ∀ v ∈ 𝒱, HasConjugateInfinitesimalCharacter (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ z v) p'
  kl : IsRapidDecayAtZeroAndInfinity kL
  kr : IsRapidDecayAtZeroAndInfinity kR
  fe : ∀ v ∈ 𝒱, FEk μ (MonoidHom.id _) kL kR (TwistedWhittakerCoefficient R ℓ z v)
  zl : ∃ s, UnitsMellinTransform μ kL (0, s) ≠ 0
  zr : ∃ s, UnitsMellinTransform μ kR (0, s) ≠ 0
def DiagonalMellinTransform (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (v : X) (ξ : CharacterEntry) : ℂ := UnitsIntegral μ fun t => TwistedWhittakerCoefficient R ℓ z v (a1 t) * ch ξ t
structure IsEntireMellinContinuation (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (p p' : Multiset ℂ) (σ₀ : ℝ) (H : ℤ → 𝒱 →ₗ[ℂ] (ℂ → ℂ)) : Prop where
  en : ∀ i v, Differentiable ℂ (H i v)
  eq : ∀ i (v : 𝒱) (s : ℂ), σ₀ < s.re → IUc μ (fun t => TwistedWhittakerCoefficient R ℓ z v.val (a1 t) * ch (i, s) t) ∧ H i v s = DiagonalMellinTransform μ R ℓ z v.val (i, s) * ReciprocalGammaProduct 𝕜 l p p' (i, s)
  ct : ∀ (i : ℤ) (ρ : ℝ), ∃ (N : ℕ) (C : ℝ), ∀ (v : 𝒱) (B : ℝ), 𝔑 N v.val B → ∀ s : ℂ, ‖s‖ ≤ ρ → ‖H i v s‖ ≤ C * B

end GeneralLinearForms.ArchimedeanModels
