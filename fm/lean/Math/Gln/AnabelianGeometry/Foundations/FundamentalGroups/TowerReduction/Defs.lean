import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TowerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F]

def IsBaseChangeFunctionField : Prop :=
  IsAlgClosed k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧
  (∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c)) ∧
  (∀ (ι : Type) (b : ι → L), LinearIndependent k b →
    LinearIndependent A (fun i => algebraMap L F (b i))) ∧
  IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤

def ConstantAndGenericPlaces (S : Set (HPlace k L)) : Set (HPlace A F) :=
  {P | (∃ V ∈ S, P.1.comap (algebraMap L F) = V.1) ∨
    ∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1}
end

structure TowerReduction (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (l : ℕ) (S : Set (HPlace k L)) (z : HPlace k L) (S' : Set (HPlace A F))
    (io : twT k L A l S →+* twT A F AA l S') where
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
  cusps : ∀ W : towerPlace A F AA l S', twOverSet A F S' _ W.1 →
    ∃ W' : towerPlace k L A l (insert z S), twOverSet k L (insert z S) _ W'.1 ∧
      (twStab W).map red.toMulEquiv.toMonoidHom = twStab W'
  cusps' : ∀ W' : towerPlace k L A l (insert z S), twOverSet k L (insert z S) _ W'.1 →
    ∃ W : towerPlace A F AA l S', twOverSet A F S' _ W.1 ∧
      (twStab W).map red.toMulEquiv.toMonoidHom = twStab W'
  reduction_towerEmbedding : ∀ y : twT k L A l S, ∃ h : io y ∈ B,
    ((r ⟨io y, h⟩ : twT k L A l (insert z S)) : A) = (y : A)
  eta_over : ∀ W : towerPlace A F AA l S',
    (∀ y : twT k L A l S, W.1.valuation (io y - algebraMap F _ (algebraMap A F (y : A))) < 1) →
    ∃ W' : towerPlace k L A l (insert z S), W'.1.comap (algebraMap L _) = z.1 ∧
      (twStab W).map red.toMulEquiv.toMonoidHom = twStab W' ∧
      ∀ y : twT k L A l (insert z S), (∃ y₀ : twT k L A l S, (y₀ : A) = (y : A)) →
        (y ∈ W'.1 ↔ (y : A) ∈ O)

def ConstantPlacesOver (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field F] [Algebra A F] [Algebra L F] (S : Set (HPlace k L)) : Set (HPlace A F) :=
  {P | ∃ V ∈ S, P.1.comap (algebraMap L F) = V.1}

def TowerEmbeddingExists : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∃ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) ∧
      (∀ (ι : Type) (b : ι → twT k L A l S), LinearIndependent L b →
        LinearIndependent F (fun i => io (b i))) ∧
      ∀ x : AA, x ∈ (twT A F AA l (ConstantPlacesOver k L A F S) : Set AA) ↔
        ∃ y ∈ IntermediateField.adjoin F (Set.range io), (y : AA) = x

def RankOneOverPlace : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A], IsAlgClosed k → IsFunField k L → IsAlgClosed A →
    Algebra.IsAlgebraic L A → ∀ (O : ValuationSubring A) (z : HPlace k L),
    O.comap (algebraMap L A) = z.1 →
      IsClosedEquicharRankOneValuedField A O ∧ (∀ c : k, algebraMap k A c ∈ O) ∧
      ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k A c ∈ O,
        IsLocalRing.residue O ⟨_, h⟩ = b

def TowerReductionExists : Prop :=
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
        ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
          (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
          Nonempty (TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io)


def PrimePowerLiftingUnique : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (n : ℕ), IsClosedEquicharRankOneValuedField E O → 0 < n → ((n : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ R : GoodReductionWithPlaces E O F Fb S,
      (∀ (gb : Fb) (Db : HDiv (IsLocalRing.ResidueField O) Fb), gb ≠ 0 →
        IsDivOf _ Fb gb Db → (∀ W, (¬ ∃ P ∈ S, R.Gr.RedAt P W) → (n : ℤ) ∣ Db W) →
        ∃ (f : F) (hf : f ∈ R.Gr.A) (cb : Fb), IsDivisorDivisibleOff S n f ∧ cb ≠ 0 ∧
          R.Gr.res ⟨f, hf⟩ = gb * cb ^ n) ∧
      ∀ (f₁ f₂ : F) (h₁ : f₁ ∈ R.Gr.A) (h₂ : f₂ ∈ R.Gr.A), IsDivisorDivisibleOff S n f₁ → IsDivisorDivisibleOff S n f₂ →
        R.Gr.red f₁ ≠ 0 → R.Gr.red f₂ ≠ 0 →
        (∃ cb : Fb, cb ≠ 0 ∧ R.Gr.res ⟨f₁, h₁⟩ = R.Gr.res ⟨f₂, h₂⟩ * cb ^ n) →
        ∃ (c : E) (u : F), c ≠ 0 ∧ u ≠ 0 ∧ f₁ = algebraMap E F c * f₂ * u ^ n


def ConstantReductionRankOne : Prop :=
  ∀ (k Om : Type) [Field k] [IsAlgClosed k] [Field Om] [Algebra k Om] (O : ValuationSubring Om),
    IsClosedEquicharRankOneValuedField Om O → (∀ c : k, algebraMap k Om c ∈ O) →
    (∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b) →
    ∀ (L : Type) [Field L] [Algebra k L] [Algebra (IsLocalRing.ResidueField O) L],
      (∀ (c : k) (h : algebraMap k Om c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      IsFunField k L →
    ∀ (F : Type) [Field F] [Algebra Om F] [Algebra L F],
      (∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c)) →
      (∀ (ι : Type) (b : ι → L), LinearIndependent k b →
        LinearIndependent Om (fun i => algebraMap L F (b i))) →
      IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤ →
      ∃ G : GoodRed Om O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) ∧
        G.NoDefect ∧
        (∀ (ι : Type) (b : ι → L), LinearIndependent k b → ∀ (s : Finset ι) (c : ι → Om),
          (∑ i ∈ s, algebraMap Om F (c i) * algebraMap L F (b i)) ∈ G.A ↔ ∀ i ∈ s, c i ∈ O) ∧
        (∀ (xi : L →ₐ[k] Om) (P : HPlace Om F),
          (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap Om F (xi a)) < 1) →
          ∀ W : HPlace (IsLocalRing.ResidueField O) L, W.1 = O.comap xi.toRingHom → G.RedAt P W) ∧
        (∀ (P : HPlace Om F) (Q : HPlace (IsLocalRing.ResidueField O) L),
          P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q)

theorem constantReductionRankOne_of_gaussReduction (h : ConstantCurveGaussReduction) : ConstantReductionRankOne := by
  intro k Om _ _ _ _ O hO hk hb L _ _ _ hc hL F _ _ _ hF hli hgen
  exact h k Om O hO.1 hO.2.1 hk hb L hc hL F hF hli hgen

end G
end PadicSections
