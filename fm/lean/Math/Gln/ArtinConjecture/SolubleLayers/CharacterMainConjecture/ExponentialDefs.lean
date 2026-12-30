import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
noncomputable section
open PadicHodge
open scoped TensorProduct
namespace ArtinSoluble.C
open P

variable {p : ℕ} [Fact p.Prime] (z : Roots p)

namespace ExponentialPeriods

def zeta : Fl p :=
  Classical.epsilon (fun e : ℕ → Fl p => ∀ n, e (n + 1) ^ p = e n ∧ ((e n).untilt : ℂ_[p]) = z.ζ n) 0

def mu : BdR p := algebraMap (BdRPlus p) _ (aD p (tm (zeta z) - 1))

def Lead (k : ℕ) (x : BdR p) (Ω : ℂ_[p]) : Prop := ∃ y : BdRPlus p, mu z ^ k * x = algebraMap _ _ y ∧ thD p y = Ω

def alg : Qp p →+* BdR p := (algebraMap (BdRPlus p) _).comp (PadicHodge.G.fD p)

end ExponentialPeriods
open ExponentialPeriods

def IsExpStar (χ : Γ p → (Qp p)ˣ) (s : Γ p) (j : ℕ) (h : Γ p → Qp p) (v : ℂ_[p]) : Prop :=
  ∃ (x u : BdR p) (Ω : ℂ_[p]) (a : Qp p), ExponentialPeriods.Lead z j x Ω ∧ Ω ≠ 0 ∧ v * Ω = a ∧ ∀ᶠ g in nhds (1 : Γ p),
    ExponentialPeriods.Lead z 0 (σD (s * g * s⁻¹) x - ExponentialPeriods.alg (χ g : Qp p) * x) 0 ∧
    ExponentialPeriods.Lead z 0 (x * ExponentialPeriods.alg (h g) - ExponentialPeriods.alg (logEps g • a) - (σD (s * g * s⁻¹) u - u)) 0

def expStar (χ : Γ p → (Qp p)ˣ) (s : Γ p) (h : Γ p → Qp p) : ℂ_[p] :=
  Classical.epsilon fun v => ∃ j : ℕ, P.wt χ s = -j ∧ IsExpStar z χ s j h v

def IsExpAt (H : Subgroup (Γ p)) (χ : Γ p → (Qp p)ˣ) (s : Γ p) (c : Γ p → Qp p) (Ω : ℂ_[p]) : Prop :=
  ∃ (k n : ℕ) (a : Fin n → Qp p) (b : Fin n → BdR p), 0 < k ∧ P.wt χ s = k ∧ (∀ i, b i ∈ P.BcrisFrobeniusInvariants p) ∧
    ExponentialPeriods.Lead z k (∑ i, ExponentialPeriods.alg (a i) * b i) Ω ∧ Ω ≠ 0 ∧
    (∀ g ∉ H, ∑ i, ExponentialPeriods.alg ((s * g * s⁻¹) (a i)) * b i ∈ P.Bplus p) ∧
    ∀ g ∈ H, ∑ i, ((χ g * a i) ⊗ₜ σD (s * g * s⁻¹) (b i) - a i ⊗ₜ b i) = (c g ⊗ₜ 1 : P.BdRScalarExtension p)

def Exceptional {ι : Type} (H : Subgroup (Γ p)) (χ : Γ p → (Qp p)ˣ) (s : ι → Γ p) : Prop :=
  HasBePeriod H (P.ofChar χ) ∧ ∀ t, (∀ i, (s i)⁻¹ * t ∉ H) → ∃ j : ℕ, P.wt χ t = -j

end ArtinSoluble.C
