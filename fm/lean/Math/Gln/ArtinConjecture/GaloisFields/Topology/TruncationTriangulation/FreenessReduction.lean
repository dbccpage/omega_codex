import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.TruncationTriangulation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TriangulationFreenessSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation

def Stab : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N), X.Std →
  ∀ (g : GL (Fin N) K) (z : X.Z), z.1 ∈ X.cone → X.vertexAction₂ g z = z → g = 1

def TriCore {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ)
    (T : Set (Fin (Fintype.card X.ι) → X.Z)) (R : Finset (Fin (Fintype.card X.ι) → X.Z)) : Prop :=
  (∀ g, ∀ σ ∈ T, tr X g σ ∈ T) ∧
  ((R : Set (Fin (Fintype.card X.ι) → X.Z)) ⊆ T) ∧
  (∀ σ ∈ T, ∃ g, ∃ ρ ∈ R, σ = tr X g ρ) ∧
  (∀ ρ ∈ R, ∀ ρ' ∈ R, ∀ g, tr X g ρ = ρ' → ρ = ρ') ∧
  (∀ σ ∈ T, (∀ i, (σ i).1 ∈ X.cone) ∧ ∀ i j, (σ i).2 = (σ j).2) ∧
  (∀ σ ∈ T, X.orient o σ ≠ 0) ∧
  (∀ σ ∈ T, Small X σ) ∧
  (∀ z : X.Z, z.1 ∈ X.cone → (covers X T z).Finite) ∧
  (∀ᵐ z ∂X.μ, z.1 ∈ X.cone → ¬ X.Short c z → (covers X T z).ncard = 1) ∧
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (τ : Fin (Fintype.card X.ι - 1) → X.Z),
    ¬ X.Bdc c (Finset.univ.image τ) →
    {σ | σ ∈ T ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ}.Finite ∧
    ∑ᶠ σ ∈ {σ | σ ∈ T ∧ ∃ k : Fin (Fintype.card X.ι - 1 + 1), (fun a => σ (e ▸ k.succAbove a)) = τ},
      X.orient o σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (if (fun a => σ (e ▸ k.succAbove a)) = τ then ((-1) ^ k.val : ℤ) else 0) = 0)

def GeoCore : Prop := TruncCpt → ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
      ∃ T R, TriCore X o c T R

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem phi_nonempty (X : Setup K N) : Nonempty X.Φ := by
  have hK : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  by_cases h : φ ∈ X.Φ
  · exact ⟨⟨φ, h⟩⟩
  · have := (X.typ ((starRingEnd ℂ).comp φ))
    have h2 : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp φ) = φ := by
      ext x; simp
    rw [h2] at this
    exact ⟨⟨_, this.mpr h⟩⟩

theorem card_pos (X : Setup K N) : 0 < Fintype.card X.ι := by
  haveI := phi_nonempty X
  haveI : Nonempty (Fin N) := ⟨⟨0, X.pos⟩⟩
  exact Fintype.card_pos

theorem boundarySimplex_empty (X : Setup K N) (c : ℝ) (τ : Fin 0 → X.Z) : X.Bdc c (Finset.univ.image τ) := by
  refine ⟨1, fun z hz => by simp at hz, Pi.single ⟨0, X.pos⟩ 1, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, X.pos⟩
    simp at this
  · intro w i
    simp only [map_one, inv_one, Units.val_one, one_mulVec]
    by_cases hi : i = ⟨0, X.pos⟩
    · subst hi; simp
    · simp [Pi.single_apply, hi]
  · intro y hy
    simp at hy

theorem join : Stab → GeoCore → Geo := by
  intro hS hC hT K _ _ N X o hstd
  obtain ⟨c₀, hc₀, h⟩ := hC hT K N X o hstd
  refine ⟨c₀, hc₀, fun c hc hcc => ?_⟩
  obtain ⟨T, R, h1, h2, h3, h4, h5, h6, h7, h10, h11, h12⟩ := h c hc hcc
  refine ⟨T, R, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, h10, h11, h12⟩
  · intro σ hσ g hg
    have hp := card_pos X
    exact hS K N X hstd g (σ ⟨0, hp⟩) ((h5 σ hσ).1 _) (congrFun hg ⟨0, hp⟩)
  · intro e σ hσ k g hb hg
    rcases Nat.eq_zero_or_pos (Fintype.card X.ι - 1) with h0 | h0
    · exfalso; apply hb
      have key : ∀ (n : ℕ) (hn : n = 0) (τ : Fin n → X.Z), X.Bdc c (Finset.univ.image τ) := by
        intro n hn τ; subst hn; exact boundarySimplex_empty X c τ
      exact key _ h0 _
    · exact hS K N X hstd g _ ((h5 σ hσ).1 _) (congrFun hg ⟨0, h0⟩)

end ArtinGaloisProofs.TriangulationFreenessSplit
