import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Constants

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionDegreeOnePlace

open Polynomial FiniteConstantFieldExtension

theorem main (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (hK : B.IsFunField ka K) (hFr : FunctionFieldLFunctionRoots.FrobEx) (w0 : ValuationSubring (HE.Cl K))
    (hw0 : w0 ≠ ⊤) :
    ∃ M : IntermediateField K (HE.Cl K), FiniteDimensional K M ∧
      (∀ g : HE.GK K, (∀ c ∈ HE.kSet (K := K) p, g c = c) → ∀ x ∈ M, g x = x) ∧
      ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : CharP F p) (_ : Algebra F M),
        B.IsFunField F M ∧ ∀ x : B.HPlace F M, x.1 = w0.comap M.val.toRingHom → x.deg = 1 := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨σ, hσ⟩ := hFr ka K hK w0 hw0
  obtain ⟨n, hn, hq⟩ := card_residueField_below_eq_prime_pow p σ w0 hσ
  set Q := Nat.card (IsLocalRing.ResidueField (HE.below w0)) with hQdef
  have hQ2 : 2 ≤ Q := by
    rw [hq]
    exact le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hkS : ∀ c : HE.Cl K, c ^ Q = c → c ∈ HE.kSet (K := K) p := fun c hc =>
    ⟨n, hn, by rw [← hq]; exact hc⟩
  have hfix : ∀ g : HE.GK K, (∀ c ∈ HE.kSet (K := K) p, g c = c) → ∀ x ∈ cM K Q, g x = x :=
    fun g hg => cM_fix hQ2 g fun c hc => hg c (hkS c hc)
  have hσM : ∀ x ∈ cM K Q, σ x = x := by
    refine cM_fix hQ2 σ fun c hc => ?_
    rw [FrobeniusConstantEigenvalue.frob_const w0 σ hσ c (hkS c hc)]
    exact hc
  have hFD := cM_fd (K := K) hQ2
  obtain ⟨F, _, _, _, _, hF⟩ := finiteExtensionIsFunctionField_holds p ka K hK (cM K Q) hFD
  refine ⟨cM K Q, hFD, hfix, F, inferInstance, inferInstance, inferInstance, inferInstance, hF, ?_⟩
  intro x hx
  unfold B.HPlace.deg
  have h1 : (1 : cM K Q) ∈ x.ring := x.1.one_mem
  have hv : (Submodule.Quotient.mk (⟨1, h1⟩ : x.ring) :
      x.ring ⧸ (x.max).comap x.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ x.1.valuation 1 < 1
    rw [map_one]
    exact lt_irrefl 1
  refine (finrank_eq_one_iff_of_nonzero' _ hv).2 fun y => ?_
  induction y using Submodule.Quotient.induction_on with
  | H a =>
    have ha1 : (a : cM K Q) ∈ x.1 := a.2
    rw [hx] at ha1
    have ha0 : ((a : cM K Q) : HE.Cl K) ∈ w0 := ha1
    have hσa : σ ((a : cM K Q) : HE.Cl K) = (a : cM K Q) := hσM _ (a : cM K Q).2
    have h2 := hσ.2 _ ha0
    rw [hσa, ← hQdef] at h2
    have h3 : w0.valuation (((a : cM K Q) : HE.Cl K) ^ Q - (a : cM K Q)) < 1 := by
      rw [← Valuation.map_neg, neg_sub]; exact h2
    obtain ⟨c, hc, hac⟩ := CongruentFrobeniusFixedRoot.near w0 Q hQ2 _ ha0 h3
    have hcM : c ∈ cM K Q := IntermediateField.subset_adjoin K _ ((mem_cS hQ2 c).2 hc)
    have halg : IsAlgebraic F (⟨c, hcM⟩ : cM K Q) := by
      refine ⟨X ^ Q - X, FiniteField.X_pow_card_sub_X_ne_zero F (by omega), ?_⟩
      simp only [map_sub, map_pow, aeval_X, sub_eq_zero]
      exact Subtype.ext (by simpa using hc)
    obtain ⟨c', hc'⟩ := hF.2.2 _ halg
    refine ⟨c', ?_⟩
    rw [← Submodule.Quotient.mk_smul, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    change x.1.valuation ((a : cM K Q) - c' • (1 : cM K Q)) < 1
    rw [Algebra.smul_def, mul_one, hc', hx, comap_valuation_lt_one_iff₁₂]
    exact hac

end ConstantExtensionDegreeOnePlace
end G
end PadicSections
