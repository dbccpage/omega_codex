import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents
import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise Topology

noncomputable section
namespace GeneralLinearForms.TowerSystems
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness

section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

variable (k)
abbrev fd (w : Pl K) : ℕ := w.asIdeal.inertiaDeg (𝓞 k)
abbrev ed (w : Pl K) : ℕ := w.asIdeal.ramificationIdx (𝓞 k)
def ind (c : Sys K) : Sys k := fun v => ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, (c w).bind (Polynomial.nthRoots (fd k w))
def Unr (S' : Finset (Pl K)) : Prop := ∀ w ∉ S', ed k w = 1

variable {k} in
def LawAt (Θ : CuspFormTheory) (S : Finset (Pl k)) (S' : Finset (Pl K)) : Prop := Over S S' → Unr k S' →
  (∀ a, Θ.Cusp S a → ∃ m : Multiset (Sys K), (∀ b ∈ m, Θ.Cusp S' b) ∧ ∀ w ∉ S', res K a w = m.bind fun b => b w) ∧
  ∀ c, Θ.Cusp S' c → ∃ m : Multiset (Sys k), (∀ b ∈ m, Θ.Cusp S b) ∧ ∀ v ∉ S, ind k c v = m.bind fun b => b v
variable (K)
end

def Nice {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) : Prop := ∃ S₀ : Finset (Pl ℚ), Over S₀ S ∧ Unr ℚ S ∧
  ∀ P : Pl ℚ, ((6 : ℕ) : 𝓞 ℚ) ∈ P.asIdeal → P ∈ S₀
def Law (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (Θ : CuspFormTheory) : Prop :=
  ∀ (S : Finset (Pl k)) (S' : Finset (Pl K)), Nice S' → LawAt Θ S S'
def Up (𝒯 : ∀ (k : Type) [Field k] [NumberField k], Prop) : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable Gal(K/k) → 𝒯 k → 𝒯 K
def PP (Θ : CuspFormTheory) (k : Type) [Field k] [NumberField k] : Prop := ∃ 𝒯 : ∀ (k : Type) [Field k] [NumberField k], Prop, 𝒯 k ∧ Up 𝒯 ∧
  (∀ (k : Type) [Field k] [NumberField k], 𝒯 k → LiftingHypotheses₂ Θ k ∧ ∀ S : Finset (Pl k), Nice S → ProdOff Θ S) ∧
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], 𝒯 k → Group.IsSolvable Gal(K/k) → Law k K Θ
section
variable {Θ : CuspFormTheory} {k : Type} [Field k] [NumberField k] (h : PP Θ k)
include h
variable (K : Type) [Field K] [NumberField K] [Algebra k K] [IsGalois k K] (s : Group.IsSolvable Gal(K/k))
include s
end

end GeneralLinearForms.TowerSystems
