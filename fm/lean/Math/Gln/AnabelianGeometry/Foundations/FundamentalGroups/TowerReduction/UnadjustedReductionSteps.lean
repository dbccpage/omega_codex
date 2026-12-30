import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.UnadjustedReductionStatement

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def GaussRingUniqueExtension : Prop :=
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
      ∃ B : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
        B.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A ∧
        ∀ B' : ValuationSubring (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
          B'.comap (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))) = G.A → B' = B

def TowerResidueMapExists : Prop :=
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
      ∃ r : B →+* twT k L A l (insert z S), Function.Surjective r ∧
        (∀ b : B, r b = 0 ↔ B.valuation (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) < 1) ∧
        ∀ a : L, ∃ h : algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) (algebraMap L F a) ∈ B,
          r ⟨_, h⟩ = algebraMap L (twT k L A l (insert z S)) a

def TowerGaloisResidueIso : Prop :=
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
      ∃ red : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃ₜ* towerGaloisGroup₂ k L A l (insert z S),
        ∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (b : B), ∃ h : σ b ∈ B, r ⟨σ b, h⟩ = red σ (r b)

def TowerPlaceReduction : Prop :=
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
      ∃ pl : ∀ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantAndGenericPlaces k L A F S) _ W.1 →
          towerPlace k L A l (insert z S),
        (∀ W hW, twOverSet k L (insert z S) _ (pl W hW).1) ∧
        (∀ W hW, (twStab W).map red.toMulEquiv.toMonoidHom = twStab (pl W hW)) ∧
        (∀ W' : towerPlace k L A l (insert z S), twOverSet k L (insert z S) _ W'.1 →
          ∃ W hW, pl W hW = W') ∧
        (∀ W hW (b : B), (∃ p : Polynomial L, p ≠ 0 ∧
            p.eval₂ ((algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))).comp (algebraMap L F)) (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) = 0) →
          ∀ c : O, W.1.valuation ((b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) -
            algebraMap F _ (algebraMap A F (c : A))) < 1 → r b ∈ (pl W hW).1) ∧
        ∀ W hW (b : B), (∃ p : Polynomial L, p ≠ 0 ∧
            p.eval₂ ((algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))).comp (algebraMap L F)) (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) = 0) →
          ∀ c : O, c ∈ IsLocalRing.maximalIdeal O →
            W.1.valuation ((b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) - algebraMap F _ (algebraMap A F (c : A))) < 1 →
              (pl W hW).1.valuation (r b) < 1

theorem towerPreReductionExists_of_steps (hE : GaussRingUniqueExtension) (hR : TowerResidueMapExists) (hG : TowerGaloisResidueIso)
    (hP : TowerPlaceReduction) : TowerPreReductionExists := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hb hAA halg hl hl0 S z hS hz O _ hO hc G hGL R hRG
  obtain ⟨B, hB, hBu⟩ := hE k L A F AA l hb hAA halg hl hl0 S z hS hz O hO hc G hGL R hRG
  obtain ⟨r, hrs, hrk, hrL⟩ := hR k L A F AA l hb hAA halg hl hl0 S z hS hz O hO hc G hGL R hRG
    B hB hBu
  obtain ⟨red, hred⟩ := hG k L A F AA l hb hAA halg hl hl0 S z hS hz O hO hc G hGL R hRG
    B hB hBu r hrs hrk hrL
  obtain ⟨pl, h1, h2, h3, h4, h5⟩ := hP k L A F AA l hb hAA halg hl hl0 S z hS hz O hO hc G hGL
    R hRG B hB hBu r hrs hrk hrL red hred
  exact ⟨⟨B, hB, hBu, r, hrs, hrk, hrL, red, hred, pl, h1, h2, h3, h4, h5⟩⟩

end G
end PadicSections
