import Gln.AbelianVarieties.EffectiveTheta.Variety.Statement
import Gln.AbelianVarieties.EffectiveTheta.Equations.Main

namespace ThetaBound

open AnalyticThetaSeries.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def periods (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  ((fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft _)).range

def SameTorus (Λ Λ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, T v ∈ Λ' ↔ v ∈ Λ

structure Embeds (f : (Fin g → ℂ) → ι → ℂ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : ∀ z, f z ≠ 0
  immersion : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  fibre : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, z - w ∈ Λ

def torelliLevel (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * equationBound g 2).factorial

def IsGoodPeriods (n : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop := open AbelianVarietyPoints NumberField in
  ∃ (K : Fld) (_ : NumberField K) (A : AbVar K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ AdditivePoints₂ A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ) (h : dim A = g), (Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) ∧
    (∀ (w : FinitePrime₃ K) (E : Emb w), n < E.p → GoodAt A w) ∧ IsExp (U := U) t u ∧ InSiegelHalfSpace₂ Ω ∧ N.det ≠ 0 ∧
    (∀ z, u (N *ᵥ z) = 0 → z ∈ periods Ω) ∧ (∀ z ∈ periods Ω, n.factorial • u (N *ᵥ z) = 0) ∧ Λ = h ▸ u.ker

def TorusCount : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
  S.card ≤ B n ∧ ∀ Λ, IsGoodPeriods n Λ → ∃ Λ' ∈ S, SameTorus Λ Λ'

end ThetaBound
