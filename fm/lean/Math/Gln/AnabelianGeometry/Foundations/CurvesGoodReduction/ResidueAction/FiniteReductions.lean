import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.FiniteResidueField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

noncomputable section

namespace PadicSections
namespace V

open B

theorem TowResFinA_lt_iff {F : Type} [Field F] (A : ValuationSubring F) (a : F) :
    A.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ A := by
  by_cases ha : a = 0
  · simp [ha]
  rw [← A.valuation_le_one_iff, map_inv₀]
  have h0 : A.valuation a ≠ 0 := by simpa using ha
  simp only [ha, false_or]
  constructor
  · intro h h'
    have h2 : A.valuation a * (A.valuation a)⁻¹ ≤ A.valuation a * 1 := by gcongr
    rw [mul_inv_cancel₀ h0, mul_one] at h2
    exact absurd (lt_of_le_of_lt h2 h) (lt_irrefl _)
  · intro h
    by_contra hc
    push Not at hc
    apply h
    exact inv_le_one_of_one_le₀ hc

theorem TowResFinA_val1 {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F)
    (hV : V.deg = 1) (f : F) (hf : f ∈ V.1) :
    ∃ c : K, V.1.valuation (f - algebraMap K F c) < 1 := by
  have h1 : (Submodule.Quotient.mk (⟨1, V.1.one_mem⟩ : V.ring) :
      V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    show ¬ V.1.valuation 1 < 1
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).mp hV
    (Submodule.Quotient.mk (⟨f, hf⟩ : V.ring))
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  have hc' : V.1.valuation (c • (1 : F) - f) < 1 := hc
  rw [Algebra.smul_def, mul_one, ← Valuation.map_neg, neg_sub] at hc'
  exact hc'


def GaussRingValuesReduce : Prop :=
  ∀ (L FL F : Type) [Field L] [NumberField L] [Field FL] [Field F] [Algebra FL F]
    [Algebra (AlgebraicClosure L) F] (q : ℕ) (_ : Fact q.Prime)
    (j : AlgebraicClosure L →+* PadicAlgCl q) (O : ValuationSubring (AlgebraicClosure L))
    (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField O) Fb)
    (G : GoodRed (AlgebraicClosure L) O F Fb), TowRes_GoodAt2 (FL := FL) j G →
    ∀ (Vb : HPlace (AlgebraicClosure L) F) (Wb : HPlace (IsLocalRing.ResidueField O) Fb),
      Vb.deg = 1 → Wb.deg = 1 → G.RedAt Vb Wb →
    ∀ (f : F) (c : O), f ∈ G.A →
      Vb.1.valuation (f - algebraMap (AlgebraicClosure L) F (c : AlgebraicClosure L)) < 1 →
      Wb.1.valuation (G.red f -
        algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O c)) < 1

theorem TowResFinA_fin (hB : CurveBasicProperties.{0}) {k Fb : Type} [Field k] [IsAlgClosed k] [Field Fb]
    [Algebra k Fb] (hF : IsFunField k Fb) {h : Fb} (hh : h ≠ 0) :
    {W : HPlace k Fb | W.1.valuation h ≠ 1}.Finite := by
  obtain ⟨-, hunif, hdiv, -⟩ := hB k Fb hF
  obtain ⟨D, hD⟩ := hdiv h hh
  refine D.support.finite_toSet.subset fun W hW => ?_
  by_contra hn
  have hn' : D W = 0 := by simpa using hn
  obtain ⟨t, ht⟩ := hunif W
  have := hD W t ht
  rw [hn', zpow_zero] at this
  exact hW this

end V
end PadicSections
