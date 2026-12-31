import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.Statement

noncomputable section

namespace PadicSections
namespace G

open Matrix

def IsPadicIntIntegral (l : ℕ) [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] (x : E) : Prop :=
  ∃ f : Polynomial ℤ_[l], f.Monic ∧
    (f.map ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom)).eval x = 0

def IsTraceAddChar {F : Type} [Field F] (p : ℕ) (ψ : F → AlgebraicClosure ℚ) : Prop :=
  ψ 0 = 1 ∧ (∀ a b, ψ (a + b) = ψ a * ψ b) ∧ (∃ a, ψ a ≠ 1) ∧ ∀ a, ψ (a ^ p) = ψ a

def IsFaithfulMulChar {F : Type} [Field F] (χ : F → AlgebraicClosure ℚ) : Prop :=
  χ 0 = 0 ∧ χ 1 = 1 ∧ (∀ a b, χ (a * b) = χ a * χ b) ∧ ∀ a, a ≠ 0 → χ a = 1 → a = 1

def TwistedQuadraticSum {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (t : F) :
    AlgebraicClosure ℚ :=
  ∑ x : F, ψ (x ^ 2 + t * x) * χ x

def QuadraticGaussSumProduct {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (t : F) :
    AlgebraicClosure ℚ :=
  (∑ s : F, ψ (s ^ 2 + t * s)) * ∑ n : F, ψ (-2 * n) * χ n

def IsIntegralUnramifiedOffInfty (l : ℕ) [Fact l.Prime] {F E : Type} [Field F] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (V : HE.GK (RatFunc F) →* GeneralLinearGroup (Fin 2) E) : Prop :=
  (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) ∧
  (∀ g i j, IsPadicIntIntegral l ((V g : Matrix (Fin 2) (Fin 2) E) i j)) ∧
  ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → ¬ 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
    ∀ g, HE.InertAt g w → V g = 1

def HasFiniteInertiaAtInfty {F E : Type} [Field F] [Field E]
    (V : HE.GK (RatFunc F) →* GeneralLinearGroup (Fin 2) E) : Prop :=
  ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → 1 < w.valuation (HE.ratFuncVariableInClosure (F := F)) →
    (V '' {g | HE.InertAt g w}).Finite

def TraceSqDivDetIntegralAtZeroNotOne {F E : Type} [Field F] [Field E] (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (PP : ValuationSubring (AlgebraicClosure ℚ))
    (V : HE.GK (RatFunc F) →* GeneralLinearGroup (Fin 2) E) : Prop :=
  (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → w.valuation (HE.ratFuncVariableInClosure (F := F)) < 1 →
    ∀ g, HE.FrobAt g w → HE.IsAlgebraicIntegralAt ι PP (HE.tau V g)) ∧
  (∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → w.valuation (HE.ratFuncVariableInClosure (F := F) - 1) < 1 →
    ∀ g, HE.FrobAt g w → ¬ HE.IsAlgebraicIntegralAt ι PP (HE.tau V g))

def ExistsAffineLineRankTwoRep (l p : ℕ) [Fact l.Prime] (PP : ValuationSubring (AlgebraicClosure ℚ)) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p)
    (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E)
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (V : HE.GK (RatFunc F) →* GeneralLinearGroup (Fin 2) E),
    IsIntegralUnramifiedOffInfty l V ∧ HasFiniteInertiaAtInfty V ∧ TraceSqDivDetIntegralAtZeroNotOne ι PP V

def QuadraticFamilyIsotypicRep : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → p ≠ 2 → l ≠ p →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar p ψ → IsFaithfulMulChar χ →
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E)
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure E)
    (V : HE.GK (RatFunc F) →* GeneralLinearGroup (Fin 2) E), IsIntegralUnramifiedOffInfty l V ∧
    ∀ t₀ : F, ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) t₀) < 1 →
      ∀ g, HE.FrobAt g w →
        algebraMap E (AlgebraicClosure E) (HE.tau V g) = ι (TwistedQuadraticSum ψ χ t₀ ^ 2 / QuadraticGaussSumProduct ψ χ t₀)

def TwistedQuadraticSumValuation : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 →
  ∀ (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
  ∃ ψ χ : F → AlgebraicClosure ℚ, IsTraceAddChar p ψ ∧ IsFaithfulMulChar χ ∧ TwistedQuadraticSum ψ χ 0 = 0 ∧ QuadraticGaussSumProduct ψ χ 0 ≠ 0 ∧
    TwistedQuadraticSum ψ χ 1 ^ 2 / QuadraticGaussSumProduct ψ χ 1 ∉ PP

def FiniteInertiaAtInftyCriterion : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → p ≠ 2 → l ≠ p →
  ∀ (F : Type) [Field F] [Finite F] [CharP F p]
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    (V : HE.GK (RatFunc F) →* GeneralLinearGroup (Fin 2) E), IsIntegralUnramifiedOffInfty l V →
    (∀ (w₀ w₁ : ValuationSubring (HE.Cl (RatFunc F))) (g₀ g₁ : HE.GK (RatFunc F)),
      w₀ ≠ ⊤ → w₁ ≠ ⊤ → w₀.valuation (HE.ratFuncVariableInClosure (F := F)) < 1 →
      w₁.valuation (HE.ratFuncVariableInClosure (F := F) - 1) < 1 → HE.FrobAt g₀ w₀ → HE.FrobAt g₁ w₁ →
      HE.tau V g₀ ≠ HE.tau V g₁) →
    HasFiniteInertiaAtInfty V

def RankTwoRepLevelCoverDescent : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (PP : ValuationSubring (AlgebraicClosure ℚ)), PP.valuation (p : AlgebraicClosure ℚ) < 1 →
    ExistsAffineLineRankTwoRep l p PP → HhpBody l p PP

theorem artinSchreierFamilyOddPrime_of_isotypicRep_of_descent (hF : QuadraticFamilyIsotypicRep) (hS : TwistedQuadraticSumValuation) (hI : FiniteInertiaAtInftyCriterion)
    (hD : RankTwoRepLevelCoverDescent) : ArtinSchreierFamilyOddPrime := by
  intro l p _ hp hp2 hlp PP hPP
  haveI : Fact p.Prime := ⟨hp⟩
  apply hD l p hp hlp PP hPP
  letI : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p 2 (by norm_num)
  obtain ⟨ψ, χ, hψ, hχ, hS0, hD0, hS1⟩ := hS p hp hp2 (GaloisField p 2) hcard PP hPP
  obtain ⟨E, _, _, _, _, _, ι, V, hV, htau⟩ := hF l p hp hp2 hlp (GaloisField p 2) hcard ψ χ hψ hχ
  have h0 : ∀ w : ValuationSubring (HE.Cl (RatFunc (GaloisField p 2))), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := GaloisField p 2)) < 1 → ∀ g, HE.FrobAt g w →
      algebraMap E (AlgebraicClosure E) (HE.tau V g) = 0 := by
    intro w hw hv g hg
    rw [htau 0 w hw (by simpa using hv) g hg, hS0]; simp
  have h1 : ∀ w : ValuationSubring (HE.Cl (RatFunc (GaloisField p 2))), w ≠ ⊤ →
      w.valuation (HE.ratFuncVariableInClosure (F := GaloisField p 2) - 1) < 1 → ∀ g, HE.FrobAt g w →
      algebraMap E (AlgebraicClosure E) (HE.tau V g) =
        ι (TwistedQuadraticSum ψ χ 1 ^ 2 / QuadraticGaussSumProduct ψ χ 1) := by
    intro w hw hv g hg
    exact htau 1 w hw (by simpa using hv) g hg
  have hne : TwistedQuadraticSum ψ χ 1 ^ 2 / QuadraticGaussSumProduct ψ χ 1 ≠ 0 := by
    intro h; exact hS1 (h ▸ PP.zero_mem)
  refine ⟨GaloisField p 2, inferInstance, inferInstance, inferInstance, E, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ι, V, hV, ?_, ?_, ?_⟩
  · apply hI l p hp hp2 hlp (GaloisField p 2) E V hV
    intro w₀ w₁ g₀ g₁ hw₀ hw₁ hv₀ hv₁ hg₀ hg₁ heq
    have a := h0 w₀ hw₀ hv₀ g₀ hg₀
    have b := h1 w₁ hw₁ hv₁ g₁ hg₁
    rw [heq] at a
    rw [a] at b
    exact hne (ι.injective (by rw [← b, map_zero]))
  · intro w hw hv g hg
    exact ⟨0, PP.zero_mem, by rw [h0 w hw hv g hg, map_zero]⟩
  · rintro w hw hv g hg ⟨y, hy, hey⟩
    rw [h1 w hw hv g hg] at hey
    exact hS1 (ι.injective hey ▸ hy)

end G
end PadicSections
