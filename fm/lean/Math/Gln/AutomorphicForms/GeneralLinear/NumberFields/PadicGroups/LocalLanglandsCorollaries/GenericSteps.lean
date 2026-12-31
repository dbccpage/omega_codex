import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t} {n m m' : ℕ}
namespace Adm
def levi (τ : Adm v m) (τ' : Adm v m') (a : GLv v m) (b : GLv v m') : Module.End ℂ (τ.V ⊗[ℂ] τ'.V) :=
  ((√(‖a.val.det‖ ^ m' / ‖b.val.det‖ ^ m) : ℝ) : ℂ) • TensorProduct.map (τ.ρ a) (τ'.ρ b)
def Induced (π : Adm v n) (h : m + m' = n) (τ : Adm v m) (τ' : Adm v m') (ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V) : Prop := Set.BijOn (fun x g => ℓ (π.ρ g x)) Set.univ
  {f | (∀ y a b g, Blocks h y a b → f (y * g) = levi τ τ' a b (f g)) ∧ ∃ e : Level v, ∀ κ ∈ e.grp n, ∀ g, f (g * κ) = f g}
theorem induced_iff (π : Adm v n) (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m') (ℓ) : π.Induced h τ.toAdm τ'.toAdm ℓ ↔ π.IsInduced h τ τ' ℓ := Iff.rfl
inductive Product : ∀ {n : ℕ}, Adm v n → Multiset (Σ d, Irr v d) → Prop
  | leaf {n : ℕ} (ρ : Irr v n) : ρ.Supercuspidal → Product ρ.toAdm {⟨n, ρ⟩}
  | node {n m m' : ℕ} (h : m + m' = n) (J : Adm v n) (J₁ : Adm v m) (J₂ : Adm v m') ℓ S₁ S₂ : J.Induced h J₁ J₂ ℓ → Product J₁ S₁ → Product J₂ S₂ → Product J (S₁ + S₂)
def Into (σ π : Adm v n) : Prop := ∃ f : σ.ρ.IntertwiningMap π.ρ, Function.Injective f
def Keeps (e : Level v) (ν : GLv v n →₀ ℂ) : Prop := ∀ π : Adm v n, ∀ x ∈ π.fixed e, comb π.ρ ν x ∈ π.fixed e
def trace (π : Adm v n) {e : Level v} {ν : GLv v n →₀ ℂ} (h : Keeps e ν) : ℂ := LinearMap.trace ℂ (π.fixed e) ((comb π.ρ ν).restrict (h π))
def Generic (π : Adm v n) (L : Pairs.Place v) : Prop := ∃ Λ ≠ 0, π.Whittaker L Λ
end Adm

variable (v) in
structure St_induce : Prop where
  ex n m m' (h : m + m' = n) (τ : Adm v m) (τ' : Adm v m') : ∃ (J : Adm v n) (ℓ : _), J.Induced h τ τ' ℓ
  onto n m m' (h : m + m' = n) (τ : Adm v m) (τ' : Adm v m') (J : Adm v n) ℓ (e : Level v) : J.Induced h τ τ' ℓ → ∀ y ∈ τ.fixed e, ∀ y' ∈ τ'.fixed e, ∃ x ∈ J.fixed e, ℓ x = y ⊗ₜ y'
  exact n m m' (h : m + m' = n) (τ σ : Adm v m) (τ' σ' : Adm v m') (J J' : Adm v n) ℓ ℓ' : J.Induced h τ τ' ℓ → J'.Induced h σ σ' ℓ' →
    (σ.Into τ → σ'.Into τ' → J'.Into J) ∧ (τ.Subquotient σ → τ'.Subquotient σ' → J.Subquotient J')
  order n (π σ ρ : Adm v n) : (σ.Into π → π.Subquotient σ) ∧ (π.Subquotient σ → σ.Subquotient ρ → π.Subquotient ρ)
  quotient n (π σ : Adm v n) (f : σ.ρ.IntertwiningMap π.ρ) : ∃ (Q : Adm v n) (g : π.ρ.IntertwiningMap Q.ρ), Function.Surjective g ∧ (∀ x, g x = 0 ↔ ∃ y, f y = x) ∧
    ∀ ρ : Irr v n, π.Subquotient ρ.toAdm → σ.Subquotient ρ.toAdm ∨ Q.Subquotient ρ.toAdm
  simple n (π ρ : Irr v n) : π.Subquotient ρ.toAdm ↔ π.Iso ρ
  support n (π : Irr v n) S : π.Support S → ∃ J : Adm v n, J.Product S ∧ π.Into J
  product (S : Multiset (Σ d, Irr v d)) n : (∃ J : Adm v n, J.Product S) ↔ S ≠ 0 ∧ (∀ ρ ∈ S, ρ.2.Supercuspidal) ∧ (S.map (·.1)).sum = n
variable (v) in
def St_cuspidal : Prop := ∀ n (J : Adm v n) S (ρ : Irr v n), J.Product S → ρ.Supercuspidal → J.Subquotient ρ.toAdm → ∃ ρ' : Irr v n, S = {⟨n, ρ'⟩} ∧ ρ'.Iso ρ
variable (par) in
structure St_theta : Prop where
  unitary n (J : Adm v n) S : J.Product S → (∀ ρ ∈ S, ρ.2.Tempered) → ∃ π : Irr v n, π.toAdm = J ∧ π.Tempered ∧ par π = (S.map fun ρ => par ρ.2).sum
  entire n (e : Level v) (ν : GLv v n →₀ ℂ) (h : Adm.Keeps e ν) : ∃ Θ : (CompletionLanglandsSubgroup t → ℂ) → ℂ, (∀ (J : Adm v n) S, J.Product S → J.trace h = Θ (S.map fun ρ => par ρ.2).sum) ∧
    ∀ (ι : Type) [Fintype ι] (ρ : ι → Σ d, Irr v d), (∀ i, (ρ i).2.Supercuspidal) → ∑ i, (ρ i).1 = n → Differentiable ℂ fun s : ι → ℂ => Θ (∑ i, nu (s i) * par (ρ i).2)
variable (v) in
structure St_detect : Prop where
  separate n (σ : Irr v n) (e : Level v) (ι : Type) [Finite ι] (J : ι → Adm v n) : (∀ i, ¬ (J i).Subquotient σ.toAdm) →
    ∃ ν, Adm.Keeps e ν ∧ (∀ x ∈ σ.fixed e, comb σ.ρ ν x = x) ∧ ∀ i, ∀ x ∈ (J i).fixed e, comb (J i).ρ ν x = 0
  kill n (J σ : Adm v n) (e : Level v) ν : J.Subquotient σ → (∀ x ∈ J.fixed e, comb J.ρ ν x = 0) → ∀ x ∈ σ.fixed e, comb σ.ρ ν x = 0
  same n (J J' : Adm v n) (σ : Irr v n) : (∀ e ν (h : Adm.Keeps e ν), J.trace h = J'.trace h) → J.Subquotient σ.toAdm → J'.Subquotient σ.toAdm
variable (v) in
def St_mackey : Prop := ∀ n m m' (h : m + m' = n) (J : Adm v n) S (π : Irr v n) (σ : Irr v m) (σ' : Irr v m'), J.Product S → J.Subquotient π.toAdm → π.Embeds h σ σ' →
  ∃ (J₁ : Adm v m) (J₂ : Adm v m') (S₁ S₂ : _), S = S₁ + S₂ ∧ J₁.Product S₁ ∧ J₂.Product S₂ ∧ J₁.Subquotient σ.toAdm ∧ J₂.Subquotient σ'.toAdm
variable (L) in
structure WhittakerHeredity : Prop where
  ex n m m' (h : m + m' = n) (τ : Adm v m) (τ' : Adm v m') (J : Adm v n) ℓ : J.Induced h τ τ' ℓ → τ.Generic L → τ'.Generic L → J.Generic L
  one n (J : Adm v n) S : J.Product S → ∃ Λ, J.OneWhittaker L Λ
  extend n (π σ : Adm v n) (f : σ.ρ.IntertwiningMap π.ρ) Λ : Function.Injective f → σ.Whittaker L Λ → ∃ Λ', π.Whittaker L Λ' ∧ ∀ x, Λ' (f x) = Λ x
  whole n (π : Irr v n) l : π.LanglandsData True l → π.toAdm.Generic L
def Graded (φ : CompletionLanglandsSubgroup t → ℂ) (θ : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)) : Prop := (∀ x, Eff (θ x)) ∧ φ = θ.sum fun x f => nu x * f
def spread (θ : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)) : ℝ := θ.sum fun x f => x ^ 2 * (f 1).re
def weight (σ : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)) : ℝ := σ.sum fun k f => (k + 1) ^ 3 * (f 1).re
def HasMaximalWeightInSupport (σ : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)) : Prop := ∀ (φ' : CompletionLanglandsSubgroup t → ℂ) σ', Parts φ' σ' → flat σ' = flat σ → weight σ' ≤ weight σ
variable (par) in
def St_polygon : Prop := ∀ n m m' (h : m + m' = n) (τ : Irr v m) (τ' : Irr v m') (J : Adm v n) ℓ (x : ℝ), J.IsInduced h τ τ' ℓ → Slopes (par τ) {x} → Slopes (par τ') (Set.Ioi x) →
  J.ρ.IsIrreducible ∨ ∃ π : Irr v n, J.Subquotient π.toAdm ∧ ∀ θ θ', Graded (par π) θ → Graded (par τ + par τ') θ' → spread θ < spread θ'
variable (t) in
structure St_weight : Prop where
  balance (φ φ' : CompletionLanglandsSubgroup t → ℂ) σ σ' θ θ' : Parts φ σ → Parts φ' σ' → Graded φ θ → Graded φ' θ' → flat σ = flat σ' → 12 * spread θ + weight σ = 12 * spread θ' + weight σ'
  add (φ φ' : CompletionLanglandsSubgroup t → ℂ) σ σ' : Parts φ σ → Parts φ' σ' → Parts (φ + φ') (σ + σ') ∧ flat (σ + σ') = flat σ + flat σ' ∧ weight (σ + σ') = weight σ + weight σ'
  ex n (φ : CompletionLanglandsSubgroup t → ℂ) σ : IsParameter n φ → Parts φ σ → ∃ φ' σ', IsParameter n φ' ∧ Parts φ' σ' ∧ flat σ' = flat σ ∧ HasMaximalWeightInSupport σ'
variable (v t ε) in
def St_linked : Prop := ∀ (φ : CompletionLanglandsSubgroup t → ℂ) σ β P, Parts φ σ → Factors v ε (φ * dual φ) β P → ((q v : ℂ) ∉ β ↔ HasMaximalWeightInSupport σ)

end GeneralLinearForms.LocalBijection
