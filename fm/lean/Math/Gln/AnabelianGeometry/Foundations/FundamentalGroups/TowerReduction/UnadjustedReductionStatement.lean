import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.BaseAndTower

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

structure TowerPreReduction (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (l : ℕ) (S : Set (HPlace k L)) (z : HPlace k L) (S' : Set (HPlace A F)) where
  B : ValuationSubring (twT A F AA l S')
  comap_eq : B.comap (algebraMap F (twT A F AA l S')) = G.A
  uniq : ∀ B' : ValuationSubring (twT A F AA l S'),
    B'.comap (algebraMap F (twT A F AA l S')) = G.A → B' = B
  r : B →+* twT k L A l (insert z S)
  r_surj : Function.Surjective r
  r_ker : ∀ b : B, r b = 0 ↔ B.valuation (b : twT A F AA l S') < 1
  r_L : ∀ a : L, ∃ h : algebraMap F (twT A F AA l S') (algebraMap L F a) ∈ B,
    r ⟨_, h⟩ = algebraMap L (twT k L A l (insert z S)) a
  red : towerGaloisGroup₂ A F AA l S' ≃ₜ* towerGaloisGroup₂ k L A l (insert z S)
  red_r : ∀ (σ : towerGaloisGroup₂ A F AA l S') (b : B), ∃ h : σ b ∈ B, r ⟨σ b, h⟩ = red σ (r b)
  pl : ∀ W : towerPlace A F AA l S', twOverSet A F S' _ W.1 → towerPlace k L A l (insert z S)
  place_lies_over : ∀ W hW, twOverSet k L (insert z S) _ (pl W hW).1
  place_stabilizer : ∀ W hW, (twStab W).map red.toMulEquiv.toMonoidHom = twStab (pl W hW)
  place_surjective₅ : ∀ W' : towerPlace k L A l (insert z S), twOverSet k L (insert z S) _ W'.1 →
    ∃ W hW, pl W hW = W'
  place_valuation : ∀ W hW (b : B), (∃ p : Polynomial L, p ≠ 0 ∧
      p.eval₂ ((algebraMap F (twT A F AA l S')).comp (algebraMap L F)) (b : twT A F AA l S') = 0) →
    ∀ c : O, W.1.valuation ((b : twT A F AA l S') -
      algebraMap F _ (algebraMap A F (c : A))) < 1 → r b ∈ (pl W hW).1
  place_valuation_max : ∀ W hW (b : B), (∃ p : Polynomial L, p ≠ 0 ∧
      p.eval₂ ((algebraMap F (twT A F AA l S')).comp (algebraMap L F)) (b : twT A F AA l S') = 0) →
    ∀ c : O, c ∈ IsLocalRing.maximalIdeal O →
    W.1.valuation ((b : twT A F AA l S') - algebraMap F _ (algebraMap A F (c : A))) < 1 →
      (pl W hW).1.valuation (r b) < 1

def TowerPreReductionExists : Prop :=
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
        Nonempty (TowerPreReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S))

end G
end PadicSections
