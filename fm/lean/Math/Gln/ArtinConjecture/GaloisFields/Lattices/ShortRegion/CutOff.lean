import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.BorelVanishingNearCusps
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CuspCutOff
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.CompactRepresentativeBorel ArtinGalois.BorelNearCutoff ArtinSoluble

def CutOff : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (c : ℝ) (m n : ℕ) (h : m + 1 = n)
  (β : X.ValuedDifferentialForm m), X.Std → 0 < c → SInvNear X c β → ∃ c' : ℝ, 0 < c' ∧ ∃ β₁ : X.ValuedDifferentialForm m, IsSmoothInvariantForm X false β₁ ∧
    ∀ a, ∀ x ∈ X.cone, X.Short c' (x, QuotientGroup.mk a) → dF X h β₁ x a = dF X h β x a

def ShortEmpty1 : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (X : Setup K 1),
  ∀ z : X.Z, z.1 ∈ X.cone → ¬ X.Short 1 z

lemma short_mono {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {c c' : ℝ} (hc : c ≤ c') {z : X.Z}
    (h : X.Short c z) : X.Short c' z := by
  obtain ⟨v, hv, hl, hn⟩ := h
  exact ⟨v, hv, hl, lt_of_lt_of_le hn hc⟩

theorem join : BoundaryExact2 → CutOff → ShortEmpty1 → BorelNear := by
  intro hB hC hE
  unfold BorelNear
  intro K _ _ N X E _ _ e Φ 𝒱 k eq hM hS f η hW hI w0 hw hX
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have h1 : N = 1 := by have := X.pos; omega
    subst h1
    refine ⟨1, one_pos, Or.inl ?_⟩
    intro a x hx hs
    exact absurd hs (hE K X (x, QuotientGroup.mk a) hx)
  · obtain ⟨c, hc, m, h, β, hβ, hw0⟩ := hB K N X E e Φ 𝒱 k eq hN hM hS f η hW hI w0 hw hX
    obtain ⟨c', hc', β₁, hβ₁, hd⟩ := hC K N X c m X.q h β hS hc hβ
    refine ⟨min c c', lt_min hc hc', Or.inr ⟨m, h, β₁, hβ₁, ?_⟩⟩
    intro a x hx hs
    rw [hw0 a x hx (short_mono X (min_le_left c c') hs), hd a x hx (short_mono X (min_le_right c c') hs)]

end ArtinGaloisProofs.CuspCutOff
