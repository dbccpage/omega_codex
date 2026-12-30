import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise Topology

noncomputable section
namespace GeneralLinearForms.Hk
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness

section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

def gal (σ : Gal(K/k)) (w : Pl K) : Pl K :=
  ⟨σ • w.asIdeal, Ideal.IsPrime.smul σ, fun h => w.ne_bot (by rw [← inv_smul_smul σ w.asIdeal, h, Ideal.smul_bot])⟩

variable (k)
abbrev fd (w : Pl K) : ℕ := w.asIdeal.inertiaDeg (𝓞 k)
abbrev ed (w : Pl K) : ℕ := w.asIdeal.ramificationIdx (𝓞 k)
variable (K)
def Conj (Θ : CuspFormTheory) (μ : Pl K → ℂ) : Prop := ∀ σ : Gal(K/k), Θ.Cusp ∅ (ch fun x => μ (gal σ x))
end

def Hecke (Θ : CuspFormTheory) : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] (w : Pl K), ∃ μ, Conj k K Θ μ ∧
  ∀ σ τ : Gal(K/k), gal σ w ≠ gal τ w → ¬ IsOfFinOrder (μ (gal σ w) / μ (gal τ w))
def ac {K : Type} [Field K] [NumberField K] (m : (K →+* ℂ) → ℤ) (t : (K →+* ℂ) → ℝ) (x : K) : ℂ :=
  ∏ ι : K →+* ℂ, (ι x / conj (ι x)) ^ m ι * Complex.exp ((t ι * Real.log ‖ι x‖ : ℝ) * I)

structure GaloisActionOnPlaces (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] : Prop where
  one : ∀ w : Pl K, gal (1 : Gal(K/k)) w = w
  mul : ∀ (σ τ : Gal(K/k)) (w : Pl K), gal (σ * τ) w = gal σ (gal τ w)
  under : ∀ (σ : Gal(K/k)) (w : Pl K), (gal σ w).under (𝓞 k) = w.under (𝓞 k) ∧ fd k (gal σ w) = fd k w ∧ ed k (gal σ w) = ed k w
  trans : ∀ w w' : Pl K, w.under (𝓞 k) = w'.under (𝓞 k) → ∃ σ : Gal(K/k), gal σ w = w'
  split : ∀ w : Pl K, ed k w = 1 → (fd k w = 1 ↔ Function.Injective fun σ : Gal(K/k) => gal σ w)
  frob : ∀ w : Pl K, w.asIdeal.inertia Gal(K/k) = ⊥ → ed k w = 1 ∧
    ∃ σ : Gal(K/k), IsArithFrobAt (𝓞 k) σ w.asIdeal ∧ orderOf σ = fd k w
def St_gal : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], GaloisActionOnPlaces k K

def St_avoid : Prop := ∀ (Γ ι : Type) [CommGroup Γ] (s : Finset ι) (φ : ι → Γ →* ℂ), (∀ i ∈ s, ∃ γ, ¬ IsOfFinOrder (φ i γ)) →
  ∃ γ, ∀ i ∈ s, ¬ IsOfFinOrder (φ i γ)
def CharacterTrivialOnUnitsInfiniteOrder : Prop := ∀ (K : Type) [Field K] [NumberField K] (β : K), β ≠ 0 → (∀ n : ℕ, 0 < n → ∀ u : (𝓞 K)ˣ, β ^ n ≠ ((u : 𝓞 K) : K)) →
  ∃ m t, (∀ u : (𝓞 K)ˣ, ac m t ((u : 𝓞 K) : K) = 1) ∧ ¬ IsOfFinOrder (ac m t β)
def St_cmp : Prop := ∀ (k : Type) [Field k] [NumberField k] (ι : k →+* ℂ), ∃ z : (Ad k)ˣ → ℂ, Continuous z ∧
  (∀ x y, z (x * y) = z x * z y) ∧ (∀ x, z x ≠ 0) ∧ (∀ (γ : k) (x : (Ad k)ˣ), (x : Ad k) = algebraMap k (Ad k) γ → z x = ι γ) ∧
  ∀ (v : Pl k) (h : GL (Fin 1) (v.adicCompletion k)), z (Matrix.GeneralLinearGroup.det (finitePlaceEmbedding v h : G k 1)) = 1
def ExistsFormOfUnramifiedCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] (μ : Pl k → ℂ) m t, (∀ v, ‖μ v‖ = 1) →
  (∀ γ : 𝓞 k, γ ≠ 0 → ∏ᶠ v : Pl k, μ v ^ multiplicity v.asIdeal (Ideal.span {γ}) = ac m t (γ : k)) →
  ∃ f : Form k, ∀ v, Sat v f.φ {μ v}
def St_hecke : Prop := Hecke satakeSystemTheory

end GeneralLinearForms.Hk
