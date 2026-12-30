import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AnticyclotomicTori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.LiftableForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.GaussianForms
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Function

variable {p : ℕ} [Fact p.Prime]

def Forms.coeffs {D : R.Setting p} {A : Type} (F : Forms D A) (L : D.Layer) (Q : Finset D.Probe) : Set A :=
  {a | ∃ M, (M = L ∨ M = ⊤) ∧ ∃ t J, F.lay M Q t J = a}

def Forms.Analytic {D : R.Setting p} {𝔸 : Type} [CommRing 𝔸] (F : Forms D 𝔸) (A : Set 𝔸) (L : D.Layer) (Q : Finset D.Probe) : Prop :=
  ∀ k : ℕ, ∀ a ∉ A, ∀ b ∈ Subring.closure (F.coeffs L Q), b ≠ 0 → b * a ∈ Subring.closure (F.coeffs L Q) →
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (j : 𝔸 →+* K) (ℋ : Subring K), Injective j ∧ IsIntegrallyClosed ℋ ∧ ∃ P ∈ ℋ, P ^ k * j a ∉ ℋ ∧
      (∃ w, HolUpTo ℋ P L.r ((F.map j).lay L Q) w) ∧ ∃ P w, HolUpTo ℋ P (⊤ : D.Layer).r ((F.map j).lay ⊤ Q) w

variable (D : Setting p) (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]

structure Tower where
  F : ∀ S : Lev D, Forms D.toR (S.edge.𝔸 Λ)
  norm_relation_layer : ∀ {S S'} (h : S ≤ S') {L : D.Layer} {Q}, L.Safe → L.Splits Q → ∃ e ∈ Lev.eulerFactorSubmonoid S S' Λ, e ≠ 0 ∧
    ∀ t J, Lev.res Λ h ((F S').lay L Q t J) = algebraMap _ _ e * (F S).lay L Q t J
  norm_blk : ∀ S {L : D.Layer} {Q}, L.Safe → L.Splits Q → L.Abelian → ∀ (K : Type) [Field K] (j : _ →+* K), Injective j →
    ∀ t (η : L.Gal →* K), ∃ c ≠ 0, ∀ J,
      ∑ g, j (Lev.res Λ bot_le ((F S).blk L Q t J g)) * η g = c * ∑ g, j ((F ⊥).blk L Q t J g) * η g

variable {D Λ}

def Tower.Liftable (T : Tower D Λ) : Prop := ∃ N, ∀ 𝓒, ∀ᶠ S : Lev D in atTop,
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] [Uncountable K] (j : _ →+* K), Injective j → ((T.F S).map j).Liftable N 𝓒

def Tower.Analytic (T : Tower D Λ) : Prop := ∀ L : D.Layer, L.Safe → ∃ N, ∀ Q, L.Splits Q → N ≤ Q.card →
  ∀ᶠ S : Lev D in atTop, (∀ M, M = L ∨ M = ⊤ → ∀ t, (T.F S).lay M Q t ≠ 0) →
    (T.F S).Analytic (Set.range (algebraMap (Iwasawa Λ (D.T S.S)) _)) L Q

structure Rational {D : R.Setting p} {K : Type} [CommRing K] (A 𝔸 : Set K) {L : D.Layer} {Q} (w : Pair (L.Places Q) K) : Prop where
  both : ∀ m, orbitSum₂ (cPl L Q) (under le_top) m (both w) ∈ 𝔸
  tensor : ∀ X, Fits L.r X → ∀ m, orbitSum₂ (cPl L Q) (under le_top) m (tensor w X) ∈ A

def Tower.Solved (T : Tower D Λ) (S : Lev D) {K : Type} [Field K] (j : S.edge.𝔸 Λ →+* K) (N : D.Layer → ℕ)
    (𝓒 : Set (D.Layer × Finset D.Probe)) : Prop :=
  ∃ (lam : ℤ_[p]ˣ) (w : Lifts D.toR K), ¬ (p : ℤ_[p]) ∣ lam + 1 ∧ ∀ L Q, (L, Q) ∈ 𝓒 → L.Safe → L.Splits Q →
    Solves L Q ((T.F S).map j) lam w ∧
      (N L ≤ Q.card → Rational (Set.range (j ∘ algebraMap (Iwasawa Λ (D.T S.S)) _)) (Set.range j) (w L Q))

end ArtinSoluble.L.LagrangianBundles
