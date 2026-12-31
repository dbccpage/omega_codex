import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.UnadjustedReductionSteps

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def IsLayerwiseReduction {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}
    {S : Set (HPlace k L)} {z : HPlace k L} (B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)))
    (r : B →+* twT k L A l (insert z S)) (W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S)) (W' : towerPlace k L A l (insert z S)) :
    Prop :=
  ∀ (E : IntermediateField F AA), FiniteDimensional F E → IsGalois F E →
    (∃ a : ℕ, Module.finrank F E = l ^ a) → twUnramOff A F AA (ConstantAndGenericPlaces k L A F S) E →
    ∀ hle : E ≤ twT A F AA l (ConstantAndGenericPlaces k L A F S),
    ∃ (f : B) (hf : ((f : twT A F AA l (ConstantAndGenericPlaces k L A F S)) : AA) ∈ E),
      (∀ P : ValuationSubring E, P ≠ ⊤ → (∀ c : A, algebraMap F E (algebraMap A F c) ∈ P) →
        P ≠ W.1.comap (IntermediateField.inclusion hle).toRingHom → (⟨_, hf⟩ : E) ∈ P) ∧
      r f ∉ W'.1

def TowerPlaceReductionExists : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L],
      O.comap (algebraMap L A) = z.1 →
      (∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      ∀ G : GoodRed A O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      ∀ R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S), R.Gr = G →
      ∀ B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
        B.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A →
        (∀ B' : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
          B'.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A → B' = B) →
      ∀ r : B →+* twT k L A l (insert z S), Function.Surjective r →
        (∀ b : B, r b = 0 ↔ B.valuation (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) < 1) →
        (∀ a : L, ∃ h : algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a) ∈ B,
          r ⟨_, h⟩ = algebraMap L (twT k L A l (insert z S)) a) →
      ∀ red : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert z S),
        (∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (b : B), ∃ h : σ b ∈ B,
          r ⟨σ b, h⟩ = red σ (r b)) →
      ∀ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantAndGenericPlaces k L A F S) _ W.1 →
        ∃ W' : towerPlace k L A l (insert z S), IsLayerwiseReduction B r W W'

def TowerPlaceReductionUnique : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L],
      O.comap (algebraMap L A) = z.1 →
      (∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      ∀ G : GoodRed A O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      ∀ R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S), R.Gr = G →
      ∀ B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
        B.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A →
        (∀ B' : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
          B'.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A → B' = B) →
      ∀ r : B →+* twT k L A l (insert z S), Function.Surjective r →
        (∀ b : B, r b = 0 ↔ B.valuation (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) < 1) →
        (∀ a : L, ∃ h : algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a) ∈ B,
          r ⟨_, h⟩ = algebraMap L (twT k L A l (insert z S)) a) →
      ∀ red : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert z S),
        (∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (b : B), ∃ h : σ b ∈ B,
          r ⟨σ b, h⟩ = red σ (r b)) →
      ∀ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantAndGenericPlaces k L A F S) _ W.1 →
        ∀ W₁ W₂ : towerPlace k L A l (insert z S), IsLayerwiseReduction B r W W₁ → IsLayerwiseReduction B r W W₂ →
          W₁ = W₂

def TowerPlaceReductionLiesOver : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L],
      O.comap (algebraMap L A) = z.1 →
      (∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      ∀ G : GoodRed A O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      ∀ R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S), R.Gr = G →
      ∀ B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
        B.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A →
        (∀ B' : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
          B'.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A → B' = B) →
      ∀ r : B →+* twT k L A l (insert z S), Function.Surjective r →
        (∀ b : B, r b = 0 ↔ B.valuation (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) < 1) →
        (∀ a : L, ∃ h : algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a) ∈ B,
          r ⟨_, h⟩ = algebraMap L (twT k L A l (insert z S)) a) →
      ∀ red : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert z S),
        (∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (b : B), ∃ h : σ b ∈ B,
          r ⟨σ b, h⟩ = red σ (r b)) →
      ∀ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantAndGenericPlaces k L A F S) _ W.1 →
        ∀ W' : towerPlace k L A l (insert z S), IsLayerwiseReduction B r W W' →
          twOverSet k L (insert z S) _ W'.1

def InertiaReductionSurjective : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L],
      O.comap (algebraMap L A) = z.1 →
      (∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      ∀ G : GoodRed A O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      ∀ R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S), R.Gr = G →
      ∀ B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
        B.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A →
        (∀ B' : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
          B'.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A → B' = B) →
      ∀ r : B →+* twT k L A l (insert z S), Function.Surjective r →
        (∀ b : B, r b = 0 ↔ B.valuation (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) < 1) →
        (∀ a : L, ∃ h : algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a) ∈ B,
          r ⟨_, h⟩ = algebraMap L (twT k L A l (insert z S)) a) →
      ∀ red : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert z S),
        (∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (b : B), ∃ h : σ b ∈ B,
          r ⟨σ b, h⟩ = red σ (r b)) →
      ∀ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantAndGenericPlaces k L A F S) _ W.1 →
        ∀ W' : towerPlace k L A l (insert z S), IsLayerwiseReduction B r W W' →
          (twStab W).map red.toMulEquiv.toMonoidHom = twStab W'

def TowerPlaceReductionSurjective : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L],
      O.comap (algebraMap L A) = z.1 →
      (∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      ∀ G : GoodRed A O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      ∀ R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S), R.Gr = G →
      ∀ B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
        B.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A →
        (∀ B' : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
          B'.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A → B' = B) →
      ∀ r : B →+* twT k L A l (insert z S), Function.Surjective r →
        (∀ b : B, r b = 0 ↔ B.valuation (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) < 1) →
        (∀ a : L, ∃ h : algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a) ∈ B,
          r ⟨_, h⟩ = algebraMap L (twT k L A l (insert z S)) a) →
      ∀ red : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert z S),
        (∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (b : B), ∃ h : σ b ∈ B,
          r ⟨σ b, h⟩ = red σ (r b)) →
      ∀ W' : towerPlace k L A l (insert z S), twOverSet k L (insert z S) _ W'.1 →
        ∃ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantAndGenericPlaces k L A F S) _ W.1 ∧
          IsLayerwiseReduction B r W W'

def TowerPlaceReductionValues : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L],
      O.comap (algebraMap L A) = z.1 →
      (∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      ∀ G : GoodRed A O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      ∀ R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S), R.Gr = G →
      ∀ B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
        B.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A →
        (∀ B' : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
          B'.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A → B' = B) →
      ∀ r : B →+* twT k L A l (insert z S), Function.Surjective r →
        (∀ b : B, r b = 0 ↔ B.valuation (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) < 1) →
        (∀ a : L, ∃ h : algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a) ∈ B,
          r ⟨_, h⟩ = algebraMap L (twT k L A l (insert z S)) a) →
      ∀ red : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert z S),
        (∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (b : B), ∃ h : σ b ∈ B,
          r ⟨σ b, h⟩ = red σ (r b)) →
      ∀ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantAndGenericPlaces k L A F S) _ W.1 →
        ∀ W' : towerPlace k L A l (insert z S), IsLayerwiseReduction B r W W' →
        (∀ (b : B), (∃ p : Polynomial L, p ≠ 0 ∧
            p.eval₂ ((algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))).comp (algebraMap L F)) (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) = 0) →
          ∀ c : O, W.1.valuation ((b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) -
            algebraMap F _ (algebraMap A F (c : A))) < 1 → r b ∈ W'.1) ∧
        ∀ (b : B), (∃ p : Polynomial L, p ≠ 0 ∧
            p.eval₂ ((algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))).comp (algebraMap L F)) (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) = 0) →
          ∀ c : O, c ∈ IsLocalRing.maximalIdeal O →
            W.1.valuation ((b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) - algebraMap F _ (algebraMap A F (c : A))) < 1 →
              W'.1.valuation (r b) < 1

end G
end PadicSections
