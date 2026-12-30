import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Statement
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.TwoBlocksStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def NetDenominatorProduct {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁] (D : E2Data k K₁) :
    MvPolynomial (Fin 3 ⊕ Fin 3) K₁ :=
  MvPolynomial.rename Sum.inl (MvPolynomial.map (algebraMap k K₁) D.De) *
    MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap k K₁) D.De) *
    MvPolynomial.rename Sum.inl D.ev

def DenominatorSaturationIdeal {k K₁ : Type} [Field k] [Field K₁] [Algebra k K₁] (D : E2Data k K₁) :
    Ideal (MvPolynomial (Fin 3 ⊕ Fin 3) K₁) :=
  ⨆ N : ℕ, (Ideal.span (D.HH : Set (MvPolynomial (Fin 3 ⊕ Fin 3) K₁))).colon
    (Ideal.span {NetDenominatorProduct D ^ N})


def FunFieldTrdegOne : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K], IsFunField k K → Algebra.trdeg k K = 1

def SaturationNotInPrincipalPrime : Prop :=
  ∀ (k K₁ : Type) [Field k] [IsAlgClosed k] [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ D : E2Data k K₁, BihomogeneousRelationHypotheses D →
      ∀ P : Ideal (MvPolynomial (Fin 3 ⊕ Fin 3) K₁), P.IsPrime → Submodule.IsPrincipal P →
        ¬ DenominatorSaturationIdeal D ≤ P

def RelationOfMemSaturation : Prop :=
  ∀ (k K₁ : Type) [Field k] [IsAlgClosed k] [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ D : E2Data k K₁, BihomogeneousRelationHypotheses D → ∀ q : MvPolynomial (Fin 3 ⊕ Fin 3) k, q ≠ 0 →
      MvPolynomial.map (algebraMap k K₁) q ∈ DenominatorSaturationIdeal D → ExistsCommonVanishingPoly D

theorem e2Claim_of (h1 : EliminationTwoVariableBlocks) (hT : FunFieldTrdegOne) (hN : SaturationNotInPrincipalPrime) (hO : RelationOfMemSaturation) : E2Claim := by
  intro k K₁ _ _ _ _ hF D hD
  obtain ⟨q, hq, hm⟩ := h1 k K₁ (hT k K₁ hF) (DenominatorSaturationIdeal D) (hN k K₁ hF D hD)
  exact hO k K₁ hF D hD q hq hm


end G
end PadicSections

end

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def E2Zero : Prop :=
  ∀ (k K₁ : Type) [Field k] [IsAlgClosed k] [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ D : E2Data k K₁, BihomogeneousRelationHypotheses D → DenominatorSaturationIdeal D ≠ ⊥

def E2Krull : Prop :=
  ∀ (K₁ : Type) [Field K₁] (I : Ideal (MvPolynomial (Fin 3 ⊕ Fin 3) K₁))
    (de H : MvPolynomial (Fin 3 ⊕ Fin 3) K₁), de ≠ 0 → Prime H → H ∣ de →
    (⨆ N : ℕ, I.colon (Ideal.span {de ^ N})) ≤ Ideal.span {H} →
    (⨆ N : ℕ, I.colon (Ideal.span {de ^ N})) = ⊥

def DenominatorProductNeZero : Prop :=
  ∀ (k K₁ : Type) [Field k] [IsAlgClosed k] [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ D : E2Data k K₁, BihomogeneousRelationHypotheses D → NetDenominatorProduct D ≠ 0

def E2Deep : Prop :=
  ∀ (k K₁ : Type) [Field k] [IsAlgClosed k] [Field K₁] [Algebra k K₁], IsFunField k K₁ →
    ∀ D : E2Data k K₁, BihomogeneousRelationHypotheses D → ∀ H : MvPolynomial (Fin 3 ⊕ Fin 3) K₁, Prime H →
      ¬ H ∣ NetDenominatorProduct D → ¬ ∀ h ∈ D.HH, H ∣ h

theorem saturationNotInPrincipalPrime_of (hZ : E2Zero) (hK : E2Krull) (hD : DenominatorProductNeZero) (hP : E2Deep) : SaturationNotInPrincipalPrime := by
  intro k K₁ _ _ _ _ hF D hy P hPr hPp hle
  obtain ⟨H, rfl⟩ := hPp
  have hle' : DenominatorSaturationIdeal D ≤ Ideal.span {H} := by simpa [Ideal.submodule_span_eq] using hle
  by_cases h0 : H = 0
  · subst h0
    apply hZ k K₁ hF D hy
    simpa using hle'
  have hpr : Prime H := by
    rw [← Ideal.span_singleton_prime h0]
    simpa [Ideal.submodule_span_eq] using hPr
  by_cases hd : H ∣ NetDenominatorProduct D
  · exact hZ k K₁ hF D hy (hK K₁ _ _ H (hD k K₁ hF D hy) hpr hd hle')
  · apply hP k K₁ hF D hy H hpr hd
    intro h hh
    have h1 : h ∈ DenominatorSaturationIdeal D := by
      apply Ideal.mem_iSup_of_mem 0
      rw [Submodule.mem_colon]
      intro x hx
      rw [pow_zero, Ideal.span_singleton_one] at hx
      rw [smul_eq_mul, mul_comm]
      exact Ideal.mul_mem_left _ x (Ideal.subset_span hh)
    exact Ideal.mem_span_singleton.mp (hle' h1)

end G
end PadicSections

end
