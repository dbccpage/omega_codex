import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BorelEquivariantFunctional

open Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

namespace GeneralLinearForms.Proofs₂.RankInduction₃
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

def P (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR, IsSelfDualMeasure μ → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR →
  ∃ L τ, Emb R 𝒱 𝔑 z L τ ∧ (L : Multiset CharacterEntry).map (rA 𝕜) = p ∧ (L : Multiset CharacterEntry).map (rB 𝕜) = p' ∧ ∀ v ∈ 𝒱, (∀ g, ℓ (R g v) = 0) → τ v = 0

theorem base (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) : P 𝕜 μ 0 := by
  intro X _ _ R 𝒱 𝔑 ℓ z p p' kL kR _ hS
  obtain ⟨v₀, hv₀, _⟩ := hS.ne
  have hp : p = 0 := Multiset.card_eq_zero.1 (hS.ia v₀ hv₀).1
  have hp' : p' = 0 := by
    have := (hS.ib v₀ hv₀).1
    rw [Multiset.card_map] at this
    exact Multiset.card_eq_zero.1 this
  refine ⟨[], ℓ, ⟨rfl, hS.ne, hS.ct, fun v _ y t _ => ?_⟩, by simp [hp], by simp [hp'], fun v _ h => ?_⟩
  · have h1 : y * dg t = 1 := Subsingleton.elim _ _
    simp [TwistedWhittakerCoefficient, h1, mp, md]
  · simpa using h 1

theorem step (hpeel : St_peel) (hnext : St_next) (hasm : St_asm) (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ)
    (ih : P 𝕜 μ l) : P 𝕜 μ (1 + l) := by
  intro X _ _ R 𝒱 𝔑 ℓ z p p' kL kR hμ hS
  obtain ⟨x, ℓ', hPk, hFE, hK⟩ := hpeel 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR hμ hS
  obtain ⟨p₁, p₁', hp, hp', hS'⟩ := hnext 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' kL kR x ℓ' hμ hS hPk hFE hK
  obtain ⟨L, τ, hE, hA, hB, hk⟩ := ih X (R.comp blockOneEmbedding) 𝒱 𝔑 ℓ' (z + 1 / 2) p₁ p₁' _ _ hμ hS'
  refine ⟨x :: L, τ, hasm 𝕜 l X R 𝒱 𝔑 z x ℓ' L τ hS.toSmoothVectorSpace hPk hE (fun v hv h => hk v hv h), ?_, ?_, fun v hv h => ?_⟩
  · rw [← Multiset.cons_coe, Multiset.map_cons, hA, hp]
  · rw [← Multiset.cons_coe, Multiset.map_cons, hB, hp']
  · refine hk v hv fun g => hK _ (hS.tr v hv _) fun g' => ?_
    have := h (g' * blockOneEmbedding g)
    rwa [map_mul] at this

theorem main : St_peel → St_next → St_asm → St_loc := by
  intro h1 h2 h3 𝕜 _ _ _ μ n
  have : P 𝕜 μ n := by
    induction n with
    | zero => exact base 𝕜 μ
    | succ n ih => exact (Nat.add_comm 1 n) ▸ step h1 h2 h3 𝕜 μ n ih
  exact this

end GeneralLinearForms.Proofs₂.RankInduction₃
