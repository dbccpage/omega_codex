import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.FactorisationStatement

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR

def IsTowerEmbeddingInClosure (l : ℕ) {F : Type} [Field F] [Fintype F] {k' : Type} [Field k']
    (e : AlgebraicClosure F ≃+* k') (Ph : AlgebraicClosure (RatFunc k') ≃+* HE.Cl (RatFunc F))
    (iM : MarkedLineTower l (a0 k') →+* HE.Cl (RatFunc F)) (ι : AlgebraicClosure F →+* HE.Cl (RatFunc F))
    (rs : HE.GK (RatFunc F) →* (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k'))) : Prop :=
  (∀ x : MarkedLineTower l (a0 k'), iM x = Ph (x : AlgebraicClosure (RatFunc k'))) ∧
  (∀ a : F, ι (algebraMap F (AlgebraicClosure F) a) =
    algebraMap (RatFunc F) (HE.Cl (RatFunc F)) (algebraMap F (RatFunc F) a)) ∧
  iM (tM l (a0 k')) = HE.ratFuncVariableInClosure (F := F) ∧
  (∀ c : AlgebraicClosure F, iM (cM l (a0 k') (e c)) = ι c) ∧
  (∀ g y, iM (rs g y) = g (iM y)) ∧
  (∀ g, FsPi l (Nat.card F) (rs g)) ∧
  (∀ ps, FsPi l (Nat.card F) ps → ∃ g, rs g = ps) ∧
  ∀ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')),
    ∃ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ ∧ W.1 = w.comap iM ∧
      ∀ ps, FsPi l (Nat.card F) ps → (∀ x, ps x ∈ W.1 ↔ x ∈ W.1) →
        ∃ g, rs g = ps ∧ ∀ a, g a ∈ w ↔ a ∈ w

def ExistsTowerEmbeddingInClosure : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p] (k' : Type) [Field k'] [IsAlgClosed k']
    (e : AlgebraicClosure F ≃+* k'),
  ∃ (Ph : AlgebraicClosure (RatFunc k') ≃+* HE.Cl (RatFunc F)) (iM : MarkedLineTower l (a0 k') →+* HE.Cl (RatFunc F))
    (ι : AlgebraicClosure F →+* HE.Cl (RatFunc F))
    (rs : HE.GK (RatFunc F) →* (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k'))), IsTowerEmbeddingInClosure l e Ph iM ι rs

def HasProEllBound (l : ℕ) [Fact l.Prime] {F E : Type} [Field F] [Field E] [Algebra ℚ_[l] E]
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  ∀ g (m : ℕ), ∃ r : ℕ, ∀ i k,
    IsPadicIntIntegral l (((V (g ^ (l ^ r)) : Matrix (Fin 2) (Fin 2) E) i k -
      (1 : Matrix (Fin 2) (Fin 2) E) i k) / (l : E) ^ m)

def GoodCharactersProEllBound : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p] (v : Valuation (EllAdicAlgClosure l) NNReal), v (p : EllAdicAlgClosure l) < 1 →
  ∀ ch₀ ch₁ chₜ : MulChar F (EllAdicAlgClosure l), IsGoodCharacterFamily l v ch₀ ch₁ chₜ →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
    IsIntegralRepUnramifiedOffCusps l V → CTrace l ch₀ ch₁ chₜ j V → HasProEllBound l V

def RepTrivialOnRestrictionKernel : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p] (k' : Type) [Field k'] [IsAlgClosed k']
    (e : AlgebraicClosure F ≃+* k') (Ph : AlgebraicClosure (RatFunc k') ≃+* HE.Cl (RatFunc F))
    (iM : MarkedLineTower l (a0 k') →+* HE.Cl (RatFunc F)) (ι : AlgebraicClosure F →+* HE.Cl (RatFunc F))
    (rs : HE.GK (RatFunc F) →* (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k'))), IsTowerEmbeddingInClosure l e Ph iM ι rs →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
    IsIntegralRepUnramifiedOffCusps l V → HasProEllBound l V → ∀ g, rs g = 1 → V g = 1

def RepCongruentOneOnFixer : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p] (k' : Type) [Field k'] [IsAlgClosed k']
    (e : AlgebraicClosure F ≃+* k') (Ph : AlgebraicClosure (RatFunc k') ≃+* HE.Cl (RatFunc F))
    (iM : MarkedLineTower l (a0 k') →+* HE.Cl (RatFunc F)) (ι : AlgebraicClosure F →+* HE.Cl (RatFunc F))
    (rs : HE.GK (RatFunc F) →* (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k'))), IsTowerEmbeddingInClosure l e Ph iM ι rs →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
    IsIntegralRepUnramifiedOffCusps l V → (∀ g, rs g = 1 → V g = 1) →
  ∀ m : ℕ, ∃ X : Set (MarkedLineTower l (a0 k')), X.Finite ∧ ∀ g, (∀ x ∈ X, rs g x = x) → ∀ i k,
    IsPadicIntIntegral l (((V g : Matrix (Fin 2) (Fin 2) E) i k - (1 : Matrix (Fin 2) (Fin 2) E) i k) /
      (l : E) ^ m)

def RepTraceEqCharacterSum : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p] (k' : Type) [Field k'] [IsAlgClosed k']
    (e : AlgebraicClosure F ≃+* k') (Ph : AlgebraicClosure (RatFunc k') ≃+* HE.Cl (RatFunc F))
    (iM : MarkedLineTower l (a0 k') →+* HE.Cl (RatFunc F)) (ι : AlgebraicClosure F →+* HE.Cl (RatFunc F))
    (rs : HE.GK (RatFunc F) →* (MarkedLineTower l (a0 k') ≃+* MarkedLineTower l (a0 k'))), IsTowerEmbeddingInClosure l e Ph iM ι rs →
  ∀ ch₀ ch₁ chₜ : MulChar F (EllAdicAlgClosure l),
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
    IsIntegralRepUnramifiedOffCusps l V → CTrace l ch₀ ch₁ chₜ j V →
  ∀ (g : HE.GK (RatFunc F)) (d : ℕ), 1 ≤ d → ActsAsPowOnConstants l (a0 k') (Nat.card F ^ d) (rs g) →
  ∀ y : k', y ≠ 0 → y ≠ 1 →
  ∀ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS (a0 k')),
    twOverSet k' (RatFunc k') {V | OverPt (some y) V} _ W.1 →
  ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → W.1 = w.comap iM →
    (∀ a, g a ∈ w ↔ a ∈ w) → ∀ m : ℕ, 1 ≤ m →
      j (Matrix.trace ((V g ^ m : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E)) =
        -KummerFamilyCharacterSum ch₀ ch₁ chₜ ((Nat.card F ^ d) ^ m) (e.symm y)

end FiniteSupportSections
end G
end PadicSections
