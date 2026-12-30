import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.P
open Filter
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {K : Type} [Field K] [Algebra (Qb p) K]
variable (p) in
def IsArtinSchreierTail (E : Set K) (δ : RingAut K) (r w : K) (U : ValuationSubring K) : Prop := (∀ c : Qb p, (algebraMap _ K c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ K c) = 1)) ∧ w ∈ U ∧ U.valuation (w ^ p - w - r ^ 2) < 1 ∧ U.valuation (δ w - w - 1) < 1 ∧
  ∀ a ∈ E, a ∈ U → δ a ∈ U ∧ ∀ A, A = Subring.closure ({r, w} ∪ algebraMap (Qb p) K '' {c | ‖c‖ ≤ 1}) → ∃ b ∈ A, ∃ b' ∈ A, U.valuation b = 1 ∧ U.valuation (a * b - b') < 1
end
section
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.T.L
def CharacterLevelSubgroup₃ {Q : Type} [Group Q] {O : Subgroup Q} (l : O →* Multiplicative ℤ_[p]) (k : ℕ) : Subgroup Q := ((Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap l).map O.subtype
def TailAtZero : Prop := CurveTowers.T.L.AW fun p _ _ T v D ζ O => ∀ W s (l : O →* Multiplicative ℤ_[p]) z, Continuous l → Function.Surjective l → IsLocalSimpleZero T v D ζ W s l z → ∀ᶠ m in atTop, ∀ y y₁ y₂ (L : ℕ → IntermediateField (Qb p) T.KK), ∀ d ∈ CharacterLevelSubgroup₃ l (m + 1),
  (∀ k, L k = fx _ T.af (CharacterLevelSubgroup₃ l k)) → Km T ζ l (m + 2) y₁ → y ≠ 0 → y₂ ≠ 0 → y₂ ^ p ∈ L m → y / (y₁ * y₂) ∈ L (m + 1) → T.af d y = ζ 1 • y → ∃ r ∈ (Qb p)⟮s⟯, ∃ w ∈ (Qb p)⟮s, y⟯, ∃ U, IsArtinSchreierTail p (L (m + 1))⟮y⟯ (T.af d) r w U ∧
    ∀ (τ : RingAut T.KK) (a : ℕ), τ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W → MovesLocalPointTo T W τ z z → LocalAutomorphismCondition T v τ → (∀ x, v (τ x) = v x ∧ ∀ k, τ x ∈ L k ↔ x ∈ L k) → ¬ p ∣ a → τ y / y ^ a ∈ L (m + 1) → τ y₁ / y₁ ^ a ∈ L 0 → τ (algebraMap _ _ (ζ 1)) = algebraMap _ _ (ζ 1) →
      (∃ e ∈ CharacterLevelSubgroup₃ l m, ∀ x ∈ (L (m + 1))⟮y⟯, τ x ∈ U ↔ T.af e x ∈ U) ∧ (a = 1 → ∃ j : ℕ, ∀ x ∈ (L (m + 1))⟮y⟯, x ∈ U → U.valuation (τ (τ x) - (T.af d ^ j) x) < 1)
def ZerosPassToLayer : Prop := CurveTowers.T.L.AW fun p _ Y T v D ζ O => ∀ W s (l : O →* Multiplicative ℤ_[p]) z (N : OpenSubgroup Y.Q) (l' : N.toSubgroup →* Multiplicative ℤ_[p]) (k : ℕ), Continuous l → Continuous l' → N.toSubgroup ≤ O →
  (∀ d d', d.1 = d'.1 → l d = l' d' ^ p ^ k) → IsLocalSimpleZero T v D ζ W s l z → IsLocalSimpleZero T v D ζ W s l' z
end
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.P
