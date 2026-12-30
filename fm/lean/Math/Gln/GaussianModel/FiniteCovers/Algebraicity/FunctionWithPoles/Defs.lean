import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.SizeClasses
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.ConjugateIntegers
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Extension

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Set

variable {I : Index} {X : Primes}

abbrev Pairs (I : Index) (X : Primes) := (int I).prod (Conj I X)

abbrev Pairs.z : (Pairs I X).Hom (int I) := .fst _ _
abbrev Pairs.y (σ : X.G) : (Pairs I X).Hom (int I) := (Conj.get σ).comp (.snd _ _)

abbrev Pairs.line (A₀ : I.Z) (A : X.G → I.Z) : (int I).Hom (Pairs I X) :=
  (A₀ • Hom.id _).prod (Conj.lift fun σ => A σ • .id _)

structure Graph (T : Theory I X) (L : MarkedPrimeParameters I X) (S : Set I.P) where
  θ : I.K
  slight : L.Slight θ
  le_θ : L.P⁻¹ ≤ θ ^ 10
  V (t ξ u : I.K) : T.gen.Noise (Pairs I X)
  internal (t u) {J} {ξ : I.Seq J → I.K} : Exact ξ → IsPlot fun j => V t (ξ j) u
  le_prod (t ξ u) : V t ξ u ≤ (T.gen.β t).prod ((T.gen.β (L.w + t)).conj X)
  ht (t) : ∃ H, ∀ ξ u, T.Ht ξ (V t ξ u) H
  smul_le {N : I.Z} {t t' u u'} (ξ) : t + N.size ≤ t' → u < u' → N • V t ξ u ≤ V t' ξ u'
  piece_le {u u'} (t ξ) : u < u' → .prod ⊥ ((T.piece L.B (L.w + t) ξ u).conj X) ≤ V t ξ u'
  vanishes {t u u' Z H} : t ∈ Icc 0 (L.P ^ 2) → Z ≤ T.gen.β t → Z ≤ T.piece L.B (L.w + t) 0 u → T.Ht 0 Z H →
    2⁻¹ ≤ u → u + θ ≤ u' → T.rk.gap (Z.prod ⊥) (V t 0 u') ≤ 3 * H
  unique {t u u'} (ξ σ) : t ∈ Ioc 0 (L.P / θ ^ 2) → u ∈ Icc 25⁻¹ 1 → u + θ ≤ u' →
    T.rk.gap (((V t ξ u).pull Pairs.z ⊥).map (Pairs.y σ)) (T.piece L.B (L.w + t) ξ u') ≤ θ ^ 2
  total {t} : t ∈ Ioc 0 (L.P / θ ^ 2) → ∃ Y : I.N → T.gen.Noise (Pairs I X), Internal Y ∧
    ∀ j, T.rk.gap (T.gen.β t) ((Y j).map Pairs.z) ≤ θ ∧ ∀ ξ : I.K, |ξ - j.val| ≤ -θ.log → Y j ≤ V t ξ 25⁻¹
  vector : ∀ᶠ p in (PrimeSet.window L.P).family.ae, p.Has X.Split → ∀ {t u s₀ s₁ Z}, s₀ ≤ t → s₁ ≤ t → 25⁻¹ ≤ u →
    Z ≤ (T.gen.β s₀).prod ((T.gen.β s₁).conj X) → 0 < T.rk.dim Z → (∀ ξ ∈ Icc 0 (L.P + 1), Z ≤ V t ξ u) →
    ∃ (A₀ : I.Z) (A : X.G → I.Z), (A₀ ≠ 0 ∨ A ≠ 0) ∧ (A₀ ≠ 0 → A₀.size ≤ s₀) ∧ (∀ σ, A σ ≠ 0 → (A σ).size ≤ s₁) ∧
      ∀ (γ ξ) {N : I.Z} {τ t' u' η δ : I.K}, 0 ≤ τ → t + N.size + τ ≤ t' → t' ≤ L.P ^ 2 → u + θ ≤ u' → η ∈ Ioc 0 (u' - u) →
        δ ≤ ξ + (η ^ 3 * L.P / (L.ℓ ^ 2 * L.w)).log →
        (T.marking₂ p (some γ) δ).gap ((N • T.loc.β τ).map (Pairs.line A₀ fun σ => A (σ * γ⁻¹))) (T.hat (V t' ξ u')) ≤ η * τ
  pole {t σ} : t ∈ Ioc 0 (L.P / θ ^ 2) → σ ≠ 1 → ∃ q ∈ S, ∃ N ρ D : I.Z, N.size = 2 * L.P ^ 3 ∧
    q.pow (L.P ^ 2) ∣ N ∧ D ≠ 0 ∧ D.size ≤ θ * L.P ^ 3 ∧ D ∈ Ideal.span {ρ, N} ∧
    let Γ := (V t 0 25⁻¹).map (Pairs.z.prod (N • (Pairs.y 1 - Pairs.y σ))) ⊔
      .prod ⊥ (T.piece L.B (L.w + 3 * L.P ^ 3) 0 25⁻¹)
    (T.marking₂ q (some 1) (L.P ^ 3 / (L.ℓ * L.w)).log).gap (T.loc.β t)
      (((T.hat Γ).pull (.snd _ _ - ρ • .fst _ _) (N • T.loc.β (2 * L.w))).map (.fst _ _)) ≤ θ

def GraphTheorem : Prop := ∀ {I : Index} {X : Primes} (T : Theory I X) (L : MarkedPrimeParameters I X) (S : Set I.P) (ε), T.HasSeesaw →
  L.Efficient T → ε < 1 → (PrimeSet.window L.P).family.Most ε (fun p => p ∈ S ∧ p.Has X.Split) → Nonempty (Graph T L S)

def ResidueTheorem : Prop := ∀ {I : Index} {X : Primes} {T : Theory I X} {ε S} (L : Leg T ε) (G : Graph T L.toMarkedPrimeParameters S),
  ε ∈ Icc L.ℓ⁻¹ 4⁻¹ → ∃ η D, L.Slight η ∧ L.Mild D ∧ ∀ᶠ p in (PrimeSet.window L.P).family.ae, p.Has X.Split →
    ∃ (A₀ : I.Z) (A : X.G → I.Z), A₀ ≠ 0 ∧ A₀.size ≤ η * L.P ∧ (∀ σ, (A σ).size ≤ L.ℓ ^ 2 * L.P) ∧ ∀ γ σ,
      (T.marking₂ p (some γ) (L.P / (D * L.w)).log).gap
        ((T.hat (G.V (2 * L.ℓ * L.P) 0 20⁻¹)).map (A₀ • Pairs.y σ - A (σ * γ⁻¹) • Pairs.z))
        (T.hat (T.piece L.B (L.w + L.P ^ 4) 0 L.u')) ≤ 10 * ε * L.μ

def RootsTheorem : Prop := ∀ (X : Primes) (A : Arithmetic X), (∀ I, (A.theory I).HasSeesaw) →
  HasRoots (Fintype.card X.G) X.Split

end FiniteCoverTheory.DivisibilityMarkings
