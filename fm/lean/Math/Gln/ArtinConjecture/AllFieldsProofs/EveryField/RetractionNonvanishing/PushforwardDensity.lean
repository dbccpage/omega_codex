import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.MeasureIdentityPrinciple
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
open ArtinSoluble ArtinSoluble.Iwasawa IsLocalRing

theorem isAdicComplete_quot {Λ : Type} [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] (P : Ideal Λ) :
    IsAdicComplete ((maximalIdeal Λ).map (Ideal.Quotient.mk P)) (Λ ⧸ P) :=
  (IsAdicComplete.map_algebraMap_iff (maximalIdeal Λ) (Λ ⧸ P)).2 (ArtinSoluble.CA.isAdicComplete_of_finite (maximalIdeal Λ))

section
variable {p : ℕ} [Fact p.Prime] {O G Q A : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [PComplete p O] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsFiniteZpModule p G] [IsMulTorsionFree G] [CommGroup Q] [TopologicalSpace Q] [IsFiniteZpModule p Q] [Field A]

omit [IsFiniteZpModule p Q] in
theorem dense_core (F : Iwasawa O G →+* A) (γ : G) (hγ : ∀ n : ℕ, 0 < n → F (of O γ) ^ n ≠ 1)
    {σ : Type} (s : Finset σ) (a : σ → A) (l : σ → Iwasawa O Q) (φ₀ φ₁ : Q →ₜ* G)
    (e₀ : Multiplicative ℤ_[p] →ₜ* G) (he₀ : e₀ (.ofAdd 1) = γ) (N : ℕ)
    (h : ∀ ψ : G →ₜ* Multiplicative ℤ_[p],
      ∑ g ∈ s, a g * F (push O (φ₁ * (e₀.comp (ψ.comp (φ₁ / φ₀))) ^ (p ^ N)) (l g)) = 0) :
    ∑ g ∈ s, a g * F (push O φ₀ (l g)) = 0 := by
  let P := RingHom.ker F
  have : P.IsPrime := RingHom.ker_isPrime F
  let Bq := Iwasawa O G ⧸ P
  let J : Ideal Bq := (maximalIdeal (Iwasawa O G)).map (Ideal.Quotient.mk P)
  have : IsAdicComplete J Bq := isAdicComplete_quot P
  let ε : Iwasawa O G →+* Bq := Ideal.Quotient.mk P
  have hp : (p : Bq) ∈ J := by
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk P) (PComplete.mem_maximalIdeal p (Iwasawa O G))
    simpa using this
  have hε : ∀ g, ε (of O g) - 1 ∈ J := fun g => by
    have : of O g - 1 ∈ maximalIdeal (Iwasawa O G) := by
      rw [maximalIdeal_eq]; exact of_sub_one_mem_adicIdeal _ g
    simpa [ε, J] using Ideal.mem_map_of_mem (Ideal.Quotient.mk P) this
  let ι' : Bq →+* A := RingHom.kerLift F
  have hι : Function.Injective ι' := RingHom.kerLift_injective F
  have hιε : ∀ z, ι' (ε z) = F z := fun z => rfl
  let e : Multiplicative ℤ_[p] →ₜ* G := e₀ ^ (p ^ N)
  have he1 : e (.ofAdd 1) = γ ^ (p ^ N) := by simp [e, he₀]
  have hpow : ∀ ψ : G →ₜ* Multiplicative ℤ_[p], (e₀.comp (ψ.comp (φ₁ / φ₀))) ^ (p ^ N) = (e.comp ψ).comp (φ₁ / φ₀) :=
    fun ψ => by ext q; simp [e]
  have he : ∀ n : ℕ, 0 < n → ε (of O (e (.ofAdd 1))) ^ n ≠ 1 := by
    intro n hn h1
    have h2 : F (of O (e (.ofAdd 1))) ^ n = 1 := by
      have := congrArg ι' h1
      rwa [map_pow, hιε, ι'.map_one] at this
    rw [he1, map_pow, map_pow, ← pow_mul] at h2
    exact hγ (p ^ N * n) (Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) N) hn) h2
  let Θ : Q →ₜ* G × G := φ₁.prod (φ₁ / φ₀)
  let n : (G →ₜ* G) → (G × G →ₜ* G) := fun θ => ContinuousMonoidHom.fst G G * θ.comp (ContinuousMonoidHom.snd G G)
  have hn : ∀ θ : G →ₜ* G, (n θ).comp Θ = φ₁ * θ.comp (φ₁ / φ₀) := fun θ => by ext q; rfl
  let ν : s → Iwasawa (Iwasawa O G) G := fun g => prodEquiv O G G (push O Θ (l g))
  have hval : ∀ (θ : G →ₜ* G) (g : σ), F (push O (φ₁ * θ.comp (φ₁ / φ₀)) (l g)) =
      ι' (eval ε J (chi ε θ) (adicCont_chi J hp ε hε θ) (prodEquiv O G G (push O Θ (l g)))) := by
    intro θ g
    rw [← eps_push J hp ε hε θ, hιε, push_push, ← hn]
  have key := measure_identity_principle J hp ε hε (Ideal.Quotient.mk_surjective) ι' hι e he (fun g : s => a g) ν
    (fun ψ => by
      have := h ψ
      rw [← Finset.sum_attach] at this
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hpow ψ, hval])
    (ContinuousMonoidHom.inv G)
  have hinv : φ₁ * (ContinuousMonoidHom.inv G).comp (φ₁ / φ₀) = φ₀ := by
    ext q
    have hq : (φ₁ / φ₀) q = φ₁ q / φ₀ q := rfl
    change φ₁ q * ((φ₁ / φ₀) q)⁻¹ = φ₀ q
    rw [hq, inv_div]; simp
  rw [← Finset.sum_attach]
  refine Eq.trans ?_ key
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hinv, hval]

end
end ArtinAllFieldsProofs.RetractionZeroLocus.DenseH
