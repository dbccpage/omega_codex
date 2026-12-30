import Gln.AutomorphicForms.GeneralLinear.Background.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.NumberFieldPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def St_q1 : Prop := ∀ (k : Type) [Field k] [NumberField k], (∀ v : Pl k, 2 ≤ q v) ∧ Infinite (Pl k) ∧
  ∀ (S : Finset (Pl k)) (u : ℝ), (∀ v ∉ S, qs v (u * I) = 1) → u = 0
def St_q2 : Prop := ∀ (k : Type) [Field k] [NumberField k], ∀ s : ℝ, 1 < s → Summable fun v : Pl k => q v ^ (-s)
def St_q3 : Prop := ∀ (k : Type) [Field k] [NumberField k], ∀ α : 𝓞 k, α ≠ 0 → ∃ T : Finset (Pl k), (∀ v, v ∈ T ↔ α ∈ v.asIdeal) ∧
  ∏ v ∈ T, q v ≤ (Ideal.absNorm (Ideal.span {α}) : ℝ)
def St_up : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'],
  (∀ S : Finset (Pl k), ∃ S' : Finset (Pl k'), Over S S') ∧ (∀ v : Pl k, ∃ w : Pl k', w.under (𝓞 k) = v) ∧
  ∀ w : Pl k', 0 < w.asIdeal.inertiaDeg (𝓞 k) ∧ q w = q (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k)

def St_unr : Prop := ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L],
  ∃ T : Finset (Pl k), ∀ W : Pl L, W.under (𝓞 k) ∉ T → W.asIdeal.inertia Gal(L/k) = ⊥
def QuadraticSplittingByFrobenius : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [IsGalois k k'],
  Module.finrank k k' = 2 → ∀ (W : Pl k') (σ : Gal(k'/k)), W.asIdeal.inertia Gal(k'/k) = ⊥ → IsArithFrobAt (𝓞 k) σ W.asIdeal →
    (σ = 1 → Split k' (W.under (𝓞 k))) ∧ (σ ≠ 1 → Inert k' (W.under (𝓞 k)))
def St_chrT : Prop := ∀ (F : Type) [Field F] [NumberField F], satakeSystemTheory.Chr F
def ComplexConjugationRules : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], (IsCMField k → HasUniformConjugation k) ∧
  (HasUniformConjugation K → HasUniformConjugation k) ∧ (IsCMField k → HasUniformConjugation K → IsCMField K) ∧ ∀ s : Set K, Algebra.adjoin k s = ⊤ →
    (∀ x ∈ s, ∃ y : K, ∀ φ : K →+* ℂ, φ y = conj (φ x)) → HasUniformConjugation k → HasUniformConjugation K
def St_leg : Prop := ∀ (k : Type) [Field k] [NumberField k], ∀ v : Pl k, (∀ α β : 𝓞 k, leg (α * β) v = leg α v * leg β v) ∧
  (∀ α β : 𝓞 k, α - β ∈ v.asIdeal → leg α v = leg β v) ∧ ((2 : 𝓞 k) ∉ v.asIdeal →
    (∃ α, leg α v = -1) ∧ (∑ᶠ x : 𝓞 k ⧸ v.asIdeal, leg x.out v = 0) ∧
    ∀ α ∉ v.asIdeal, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ leg α v = e ∧ α ^ (Ideal.absNorm v.asIdeal / 2) - e ∈ v.asIdeal)
def St_frobSq : Prop := ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L]
  (d : 𝓞 k) (δ : L),
  δ ^ 2 = algebraMap k L d → ∀ W : Pl L, 2 * d ∉ (W.under (𝓞 k)).asIdeal → (∀ s ∈ W.asIdeal.inertia Gal(L/k), s δ = δ) ∧
    ∀ σ : Gal(L/k), IsArithFrobAt (𝓞 k) σ W.asIdeal → (σ δ = δ ∧ leg d (W.under (𝓞 k)) = 1) ∨ (σ δ = -δ ∧ leg d (W.under (𝓞 k)) = -1)
def St_sqrt : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (d : 𝓞 k) (δ : k'),
  Module.finrank k k' = 2 → δ ^ 2 = algebraMap k k' d → ¬ IsSquare (d : k) →
  ∀ T : Finset (Pl k), (∀ v, 2 * d ∈ v.asIdeal → v ∈ T) → QuadLaw k' (leg d) T

def St_real : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [IsTotallyReal k] [IsUnramifiedAtInfinitePlaces k k'], IsTotallyReal k'

def avg {α : Type} (J : Multiset α) (g : α → ℂ) : ℂ := (J.map g).sum / J.card

end GeneralLinearForms.NumberFieldPlaces
