import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Lefschetz
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ProductsAndHeckeTranslates
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Symplectic.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Filter Matrix ProP.Family ProP.Family.Varieties ProP.Count
open ProP.Count.Periods (HasExponent tensor)

variable (ι : ℂ ≃+* ℂ_[2]) {g n l : ℕ} [Fact l.Prime] {Ω : Mat g ℂ}

variable (Ω) in
def CommutesWithEnd (a : Mat (g + g) ℂ) : Prop := ∀ φ, IsHom Ω Ω φ → Commute a (φ.map (Int.cast : ℤ → ℂ))

variable (Ω) in
def IsPartnerEntry (P : Mat (g + g) ℂ) : Prop := ∃ h a, HasMultiplier h 1 ∧ CommutesWithEnd Ω a ∧ P = h * a

variable (Ω) in
def IsEdgeEntry (b : Mat (g + g) ℂ) : Prop :=
  CommutesWithEnd Ω b ∧ ∀ (r : ℕ) (R : Summand Ω r), 2 ≤ r → IsFull (decomposition ι) (R.rep ι) →
    b * R.incl = R.incl

def BoundsColumns (M : Monodromy l Ω n) (f : ℕ → Mat (g + g) ℂ) (d : ℕ) {E : Type}
    (source target : E → Fin (n + 1)) (P Q : E → Mat (g + g) ℂ) : Prop :=
  ∀ Θ : ℕ, ∃ C : ℕ, ∀ (δ t : ℕ) (e : Fin δ → E) (φ : Fin t → Fin δ → Mat (g + g) ℤ),
    (∀ b a, IsHom Ω Ω (φ b a)) →
    ∃ m, 0 < m ∧ ∀ (ρ : ℕ) (s : Fin ρ → Fin δ → (Fin (g + g) ⊕ Fin (g + g)) × Fin (g + g)),
      (∀ᶠ j in M.filter, HasExponent (M.scale j ^ (Θ * (δ + 1)))
        {w | ∃ γ ∈ M.powers m j, ∃ u : E → Mat (g + g) ℤ, (∀ x, HasMultiplier (u x) 1) ∧
          w = tensor (fun b a => fromRows ((u (e a) * φ b a).map (Int.cast : ℤ → ℤ_[l]))
            ((γ (target (e a))).val * (φ b a).map (Int.cast : ℤ → ℤ_[l]) * (γ (source (e a))).val⁻¹)) ∘ s}) →
      ρ ≤ C * (δ + 1) ^ d * Module.finrank ℚ (Submodule.span ℚ (Set.range (tensor fun b a =>
        fromRows (P (e a)) (Q (e a)) * (φ b a).map (Int.cast : ℤ → ℂ) * (f (source (e a)))⁻¹)))

def IsSymplectic (M : Monodromy l Ω n) : Prop :=
  ∀ᶠ j in M.filter, ∀ γ ∈ M.group j, ∀ i, ∃ χ, HasMultiplier (γ i).val χ

def HasColumns (M : Monodromy l Ω n) (f : ℕ → Mat (g + g) ℂ) (d m : ℕ) : Prop :=
  IsSymplectic M ∧ ∀ (E : Type) [Finite E] (source target : E → Fin (n + 1)), Nat.card E ≤ m →
    ∃ P b : E → Mat (g + g) ℂ, (∀ e, IsPartnerEntry Ω (P e) ∧ IsEdgeEntry ι Ω (b e)) ∧
      BoundsColumns M f d source target P fun e => f (target e) * b e

structure IsInertialOver (S : Set ℂ) (τ : ℂ ≃+* ℂ) : Prop where
  isInertial : IsInertial ι τ
  fixes_root : ∀ ζ : ℂ, ζ ^ 32 = 1 → τ ζ = ζ
  fixes : ∀ s ∈ S, IsAlgebraic ℚ_[2] (ι s) ∧ τ s = s

variable (l) in
def ConjugatesHaveColumns : Prop :=
  ∀ (g n : ℕ) (Ω : Mat g ℂ) (S : Set ℂ) (τ : ℂ ≃+* ℂ), 0 < g → IsVarietyOver S Ω →
    GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → IsInertialOver ι S τ →
    ∃ (Ω' : ℕ → Mat g ℂ) (t : ℕ → Mat (g + g) ℤ_[l]) (F w : ℕ → Mat (g + g) ℂ),
      (∀ i, IsVarietyOver S (Ω' i) ∧ GoodReduction (ι : ℂ →+* ℂ_[2]) (Ω' i) ∧ IsConjugate (τ ^ i) Ω (Ω' i) ∧
        IsTateMatrix (τ ^ i) Ω (Ω' i) (t i) ∧ IsDeRhamFrame (Ω' i) (F i)) ∧
      AreFrames S Ω τ n (F * w) ∧ Compares ι Ω τ n (F * w) ∧ ∀ i k, ∀ ε > (0 : ℝ),
      letI X := product (Ω' i) (Ω' k)
      ∃ (Y : _) (y : Transport ι ε (prod (Ω' i) (Ω' k)) Y) (c s : ℤ) (P b : Mat (g + g) ℂ), c ≠ 0 ∧ s ≠ 0 ∧
        IsPartnerEntry Ω P ∧ IsEdgeEntry ι Ω b ∧ ∀ φ, IsHom Ω Ω φ → ∃ ψ, IsHom (Ω' i) Y ψ ∧
          ψ.map (Int.cast : ℤ → ℤ_[l]) * t i = y.tate l * (c • (X.inl.map (Int.cast : ℤ → ℤ_[l]) * t i) +
            s • (X.inr.map (Int.cast : ℤ → ℤ_[l]) * t k)) * φ.map (Int.cast : ℤ → ℤ_[l]) ∧
          ψ.map (Int.cast : ℤ → ℂ) * w i = y.deRham * s • (X.inl.map (Int.cast : ℤ → ℂ) * P +
            X.inr.map (Int.cast : ℤ → ℂ) * w k * b) * φ.map (Int.cast : ℤ → ℂ)

def PeriodSide : Prop :=
  ∀ (g n m : ℕ) (Ω : Mat g ℂ) (S : Finset ℂ) (τ : ℂ ≃+* ℂ), 0 < g → IsVarietyOver S Ω →
    GoodReduction (ι : ℂ →+* ℂ_[2]) Ω → IsInertialOver ι S τ →
    ∃ (l : ℕ) (_ : Fact l.Prime) (f : ℕ → Mat (g + g) ℂ) (M : Monodromy l Ω n), l ≠ 2 ∧
      AreFrames S Ω τ n f ∧ Compares ι Ω τ n f ∧ HasColumns ι M f (S.card + 1) m ∧
      (∀ (a : ℕ) (A : Mat a ℂ) ψ, IsVarietyOver ∅ A → IsHom A Ω ψ → M.IsConstantOn τ A ψ) ∧
      ∀ (a b r e : ℕ) (A : Mat a ℂ) (B : Mat b ℂ) (P : Product Ω A B) (R : Summand B r) (κ : ℂ ≃+* ℂ_[l]),
        ¬IsVarietyOver ∅ Ω → 2 ≤ r → e ≤ n → IsVarietyOver ∅ A → IsVarietyOver S B → R.IsCyclotomic 2 →
        R.IsLocallyDense ι τ e → M.IsLargeOn P R κ S.card e

def ColumnsAreIndependent : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (κ : ℂ ≃+* ℂ_[l]) (g r n d : ℕ) (Ω : Mat g ℂ) (M : Monodromy l Ω n) (S : Finset ℂ)
    (τ : ℂ ≃+* ℂ) (f : ℕ → Mat (g + g) ℂ) (V : Type) [Finite V] (R : V → Summand Ω r) (i : V → Fin (n + 1))
    (centre : V → V) (P Q : {v // centre v ≠ v} → Mat (g + g) ℂ), 3 ≤ r →
    (∀ v, centre (centre v) = centre v) → (∀ v, R (centre v) = R v) → AreFrames S Ω τ n f → IsSymplectic M →
    (∀ v, IsPartnerEntry Ω (P v)) → BoundsColumns M f d (fun v => i (centre v.1)) (fun v => i v.1) P Q →
    M.IsDenseOn κ R i → ∃ c : ℂ ≃+* ℂ, ∀ T ⊇ S,
      (∀ v, ∃ z : ℂ, z ≠ 0 ∧ ∀ x y,
        z * (Q v * (((R v).conj c).incl * ((R v).conj c).proj) * (f (i (centre v)))⁻¹) x y ∈ algebraicOver T) →
      Nat.card {v // centre v ≠ v} * (r ^ 2 - 1) ≤ T.card + d

def LocalMapsAreGlobalAtTwo : Prop :=
  ∀ r d : ℕ, 3 ≤ r → ∃ e : ℕ, ∀ (a b : ℕ) (A : Mat a ℂ) (B : Mat b ℂ) (W : Summand A r)
    (R : Summand B r) (τ : ℂ ≃+* ℂ) (S : Finset ℂ) (u : Mat r ℂ_[2]),
    S.card ≤ d → IsVarietyOver ∅ A → IsVarietyOver S B → GoodReduction (ι : ℂ →+* ℂ_[2]) A →
    GoodReduction (ι : ℂ →+* ℂ_[2]) B → IsInertialOver ι S τ → R.IsCyclotomic 2 → R.HasBothWeights →
    R.IsLocallyDense ι τ e → IsUnit u → (∀ᶠ σ in decomposition ι, u * R.rep ι σ = W.rep ι σ * u) →
    IsVarietyOver ∅ B ∧ ∀ᶠ σ in numberGalois, ∃ c : ℂ_[2], W.rep ι σ * u = c • (u * R.rep ι σ)

end MainClauses.AnabelianReciprocity.ProP.Two.Count
