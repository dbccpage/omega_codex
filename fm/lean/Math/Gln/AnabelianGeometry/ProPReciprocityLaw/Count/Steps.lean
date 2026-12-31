import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count
open Filter Matrix Family

variable {g p l : ℕ} [Fact p.Prime] [Fact l.Prime]

section frames
variable (ι : ℂ ≃+* ℂ_[p]) (S : Set ℂ) (Ω : Mat g ℂ) (τ : ℂ ≃+* ℂ) (n : ℕ) (f : ℕ → Mat (g + g) ℂ)

def firstKind (f : Mat (g + g) ℂ) : Matrix (Fin g) (Fin (g + g)) ℂ := f.submatrix (Fin.castAdd g) id

def AreFrames : Prop :=
  ∀ i ≤ n, IsUnit (f i) ∧ ∀ (φ : Mat (g + g) ℤ) (L : Mat g ℂ),
    periods Ω * φ.map (Int.cast : ℤ → ℂ) = L * periods Ω →
    (∀ a b, (f i * φ.map (Int.cast : ℤ → ℂ) * (f i)⁻¹) a b ∈ algebraicOver S) ∧
    ∃ L' : Mat g ℂ, firstKind (f i) * φ.map (Int.cast : ℤ → ℂ) = L' * firstKind (f i) ∧
      L'.trace = (τ ^ i) L.trace

def Summand.Keeps {Ω : Mat g ℂ} {r : ℕ} (R : Summand Ω r) (f : Mat (g + g) ℂ) (X : Mat r ℂ) : Prop :=
  ∀ v, (firstKind f * R.incl) *ᵥ v = 0 → (firstKind f * R.incl * X) *ᵥ v = 0

def Compares : Prop :=
  ∀ (r : ℕ) (R R' : Summand Ω r) (i i' : ℕ), 2 ≤ r →
    IsFull (decomposition ι) (shift τ i' (R'.rep ι)) →
    IsLinked (decomposition ι) (shift τ i (R.rep ι)) (shift τ i' (R'.rep ι)) →
    ∃ u : Mat r ℂ ≃ₗ[ℂ] Mat r ℂ, ∀ k, i + k ≤ n → i' + k ≤ n →
      ∀ X, R.Keeps (f (i + k)) X → R'.Keeps (f (i' + k)) (u X)

end frames

structure Monodromy (l : ℕ) [Fact l.Prime] (Ω : Mat g ℂ) (n : ℕ) where
  filter : Ultrafilter ℕ
  scale : ℕ → ℕ
  tendsto_scale : Tendsto scale filter atTop
  group : ℕ → Subgroup (Fin (n + 1) → GL (Fin (g + g)) ℤ_[l])
  norm_sub_one : ∀ᶠ j in filter, ∀ γ ∈ group j, ∀ i a b, ‖((γ i).val - 1) a b‖ < 1
  commute : ∀ φ, IsHom Ω Ω φ → ∀ᶠ j in filter, ∀ γ ∈ group j, ∀ i,
    Commute (γ i).val (φ.map (Int.cast : ℤ → ℤ_[l]))

def tensorCoord {k I : Type} [CommRing k] {δ t : ℕ} (source target : Fin δ → I)
    (φ : Fin t → Fin δ → Mat (g + g) ℤ) (f : I → Mat (g + g) k)
    (s : Fin δ → Fin (g + g) × Fin (g + g)) : k :=
  ∑ b, ∏ a, (f (target a) * (φ b a).map (Int.cast : ℤ → k) * (f (source a))⁻¹) (s a).1 (s a).2

namespace Monodromy
variable {Ω : Mat g ℂ} {n : ℕ} (M : Monodromy l Ω n)

def powers (m j : ℕ) : Subgroup (Fin (n + 1) → GL (Fin (g + g)) ℤ_[l]) :=
  .closure ((· ^ m) '' M.group j)

def Bounds (f : ℕ → Mat (g + g) ℂ) (d : ℕ) : Prop :=
  ∀ Θ : ℕ, ∃ C : ℕ, ∀ (δ t : ℕ) (source target : Fin δ → Fin (n + 1))
    (φ : Fin t → Fin δ → Mat (g + g) ℤ), 0 < δ → (∀ b a, IsHom Ω Ω (φ b a)) →
    ∃ m, 0 < m ∧ ∀ (ρ : ℕ) (s : Fin ρ → Fin δ → Fin (g + g) × Fin (g + g)),
      (∀ᶠ j in M.filter, ∃ c : ℕ, l ^ c ≤ M.scale j ^ (Θ * (δ + 1)) ∧ ∀ v : Fin ρ → ℤ_[l],
        (l : ℤ_[l]) ^ c • v ∈ Submodule.span ℤ_[l]
          {w | ∃ γ ∈ M.powers m j, w = tensorCoord source target φ (fun i => (γ i).val) ∘ s}) →
      ρ ≤ C * (δ + 1) ^ d * Module.finrank ℚ
        (Submodule.span ℚ (Set.range (tensorCoord source target φ fun i => f i)))

def IsConstantOn (τ : ℂ ≃+* ℂ) {a : ℕ} (A : Mat a ℂ) (ψ : Matrix (Fin (g + g)) (Fin (a + a)) ℤ) :
    Prop :=
  ∀ᶠ σ in numberGalois, ∃ Θ : ℕ, ∀ᶠ j in M.filter, ∃ m, 0 < m ∧ m ≤ M.scale j ^ Θ ∧ ∃ γ ∈ M.group j,
    ∀ i, (γ i).val * ψ.map (Int.cast : ℤ → ℤ_[l]) =
      ψ.map (Int.cast : ℤ → ℤ_[l]) * shift τ i (tate l A) σ ^ m

def IsLargeOn {a b r : ℕ} {A : Mat a ℂ} {B : Mat b ℂ} (P : Product Ω A B) (R : Summand B r)
    (κ : ℂ ≃+* ℂ_[l]) (d e : ℕ) : Prop :=
  letI ρ (γ : GL (Fin (g + g)) ℤ_[l]) : Mat r ℂ_[l] :=
    R.block κ (P.snd.map (Int.cast : ℤ → ℤ_[l]) * γ.val * P.inr.map (Int.cast : ℤ → ℤ_[l]))
  ∃ I : Finset (Fin (n + 1)), (∀ k, k + d ≤ e → ∃ i ∈ I, k ≤ i.val ∧ i.val ≤ k + d) ∧
    ∀ i ∈ I, ∀ F : Module.End ℂ_[l] (Mat r ℂ_[l]), (∀ X, (F X).trace = 0) → ∃ Θ : ℕ, ∀ᶠ j in M.filter,
      ∃ (t : ℕ) (c : Fin t → ℂ_[l]) (γ : Fin t → Fin (n + 1) → GL (Fin (g + g)) ℤ_[l]),
        (∀ x, γ x ∈ M.group j ∧ ‖c x‖ ≤ M.scale j ^ Θ ∧ ∀ i',
          (γ x i').val * P.inl.map (Int.cast : ℤ → ℤ_[l]) = P.inl.map (Int.cast : ℤ → ℤ_[l])) ∧
        ∀ i' ∈ I, ∀ X : Mat r ℂ_[l], X.trace = 0 →
          ∑ x, c x • (ρ (γ x i') * X * (ρ (γ x i'))⁻¹) = if i' = i then F X else 0

end Monodromy

variable (ι : ℂ ≃+* ℂ_[p])

def AlgebraicPeriods : Prop :=
  ∀ (g : ℕ) (Ω : Mat g ℂ) (τ : ℂ ≃+* ℂ) (n : ℕ), 0 < g → IsVarietyOver ∅ Ω →
    HasGoodReduction (ι : ℂ →+* ℂ_[p]) Ω → IsInertial ι τ →
    ∃ (l : ℕ) (_ : Fact l.Prime) (f : ℕ → Mat (g + g) ℂ) (M : Monodromy l Ω n), l ≠ 2 ∧
      AreFrames ∅ Ω τ n f ∧ Compares ι Ω τ n f ∧ M.Bounds f 1 ∧ M.IsConstantOn τ Ω 1

def TranscendentalPeriods : Prop :=
  ∀ (a b r : ℕ) (A : Mat a ℂ) (B : Mat b ℂ) (R : Summand B r) (τ : ℂ ≃+* ℂ) (S : Finset ℂ) (e n : ℕ),
    0 < a → 2 ≤ r → S.card ≤ e → e ≤ n → IsVarietyOver ∅ A → IsVarietyOver S B → ¬IsVarietyOver ∅ B →
    HasGoodReduction (ι : ℂ →+* ℂ_[p]) A → HasGoodReduction (ι : ℂ →+* ℂ_[p]) B → IsInertial ι τ →
    (∀ s ∈ S, IsAlgebraic ℚ_[p] (ι s) ∧ τ s = s) → R.IsCyclotomic p → R.HasBothWeights →
    R.IsLocallyDense ι τ e →
    ∃ (g : ℕ) (Ω : Mat g ℂ) (P : Product Ω A B) (l : ℕ) (_ : Fact l.Prime) (κ : ℂ ≃+* ℂ_[l])
      (f : ℕ → Mat (g + g) ℂ) (M : Monodromy l Ω n), l ≠ 2 ∧ IsVarietyOver S Ω ∧
      AreFrames S Ω τ n f ∧ Compares ι Ω τ n f ∧ M.Bounds f S.card ∧ M.IsConstantOn τ A P.inl ∧
      M.IsLargeOn P R κ S.card e

def IndependentOfPrime : Prop :=
  ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (κ : ℂ ≃+* ℂ_[l]) (κ' : ℂ ≃+* ℂ_[l']) (g r : ℕ)
    (Ω : Mat g ℂ) (R : Summand Ω r), l ≠ 2 → l' ≠ 2 → 2 ≤ r → IsVarietyOver ∅ Ω →
    IsFull numberGalois (R.rep κ) → IsFull numberGalois (R.rep κ') ∧
      ∀ (R' : Summand Ω r) (τ : ℂ ≃+* ℂ), (∀ ζ : ℂ, ζ ^ 32 = 1 → τ ζ = ζ) →
        IsLinked numberGalois (R.rep κ) (shift τ 1 (R'.rep κ)) →
        IsLinked numberGalois (R.rep κ') (shift τ 1 (R'.rep κ'))

def LocalMapsAreGlobal : Prop :=
  ∀ r d : ℕ, 2 ≤ r → ∃ e : ℕ, ∀ (a b : ℕ) (A : Mat a ℂ) (B : Mat b ℂ) (W : Summand A r)
    (R : Summand B r) (τ : ℂ ≃+* ℂ) (S : Finset ℂ) (u : Mat r ℂ_[p]),
    S.card ≤ d → IsVarietyOver ∅ A → IsVarietyOver S B →
    HasGoodReduction (ι : ℂ →+* ℂ_[p]) A → HasGoodReduction (ι : ℂ →+* ℂ_[p]) B → IsInertial ι τ →
    (∀ s ∈ S, IsAlgebraic ℚ_[p] (ι s) ∧ τ s = s) → R.IsCyclotomic p → R.HasBothWeights →
    R.IsLocallyDense ι τ e → IsUnit u → (∀ᶠ σ in decomposition ι, u * R.rep ι σ = W.rep ι σ * u) →
    IsVarietyOver ∅ B ∧ ∀ᶠ σ in numberGalois, ∃ c : ℂ_[p], W.rep ι σ * u = c • (u * R.rep ι σ)

end MainClauses.AnabelianReciprocity.ProP.Count
