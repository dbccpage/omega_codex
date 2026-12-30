import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.WholeDiscStatements
import Gln.AnabelianGeometry.Foundations.Curves.ApproximationNorm.Approximation
import Gln.AnabelianGeometry.Foundations.Curves.ApproximationNorm.NormNearConstant
import Gln.AnabelianGeometry.Foundations.Curves.ApproximationNorm.NormMultiplicities
import Gln.AnabelianGeometry.Foundations.Curves.ApproximationNorm.RootsInDisc
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.FundamentalInequality
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem existsApproximateInverseConstants_holds (h0 : M0) : ExistsApproximateInverseConstants := by
  intro l _ Ω κ F _ _ _ _ b M cc hc
  obtain ⟨β, hβ⟩ := ApproximationNormBounds.exists_valuation_mul_sub_one_lt_one h0 M cc hc
  obtain ⟨M', hM't, hM'n⟩ := ((h0 l Ω F).2 κ b).2.2 M.t M.ff.1 M.ff.2.1
  have hg : LiesOverGaussPoint₂ b M'.t (M'.V ⟨0, hM'n⟩) := (M'.ff.2.2.2 _).2 ⟨_, rfl⟩
  rw [hM't] at hg
  obtain ⟨i0, -⟩ := (M.ff.2.2.2 _).1 hg
  have hβ0 : β ≠ 0 := by
    intro h
    have h1 := hβ i0
    rw [h, mul_zero, zero_sub, Valuation.map_neg, map_one] at h1
    exact lt_irrefl _ h1
  refine ⟨β, hβ0, hβ, fun Eb c hD => ?_⟩
  have : FiniteDimensional Ω⟮M.t⟯ F := by
    obtain ⟨hfg, ⟨x0, hx0, halg⟩, -⟩ := M.ff.1
    exact finiteDimensional_adjoin_of_transcendental₂ hfg x0 hx0 halg M.t M.ff.2.1
  obtain ⟨C, hC⟩ := ApproximationNormBounds.exists_valuation_mul_norm_sub_one_lt_one M cc β hβ i0
  have hr : algebraMap Ω⟮M.t⟯ F (Algebra.norm Ω⟮M.t⟯ β) ∈ Ω⟮M.t⟯ := (Algebra.norm Ω⟮M.t⟯ β).2
  have hr0 : algebraMap Ω⟮M.t⟯ F (Algebra.norm Ω⟮M.t⟯ β) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap Ω⟮M.t⟯ F).injective).2 (Algebra.norm_ne_zero_iff.2 hβ0)
  obtain ⟨c0, hc0, P, Q, hP, hQ, hrep⟩ := exists_primitive_fraction_form M i0 hr hr0
  have hvP : (M.V i0).valuation (aeval M.t (P.map b.O.subtype)) = 1 := by
    rw [← polynomialEvalValuationRing_coe M i0]; exact polynomialEvalValuationRing_unit M i0 hP
  have hvQ : (M.V i0).valuation (aeval M.t (Q.map b.O.subtype)) = 1 := by
    rw [← polynomialEvalValuationRing_coe M i0]; exact polynomialEvalValuationRing_unit M i0 hQ
  have hm : (M.V i0).valuation (algebraMap Ω F (C * c0) * aeval M.t (P.map b.O.subtype) -
      aeval M.t (Q.map b.O.subtype)) < 1 := by
    have e : algebraMap Ω F (C * c0) * aeval M.t (P.map b.O.subtype) - aeval M.t (Q.map b.O.subtype) =
        (algebraMap Ω F C * algebraMap Ω⟮M.t⟯ F (Algebra.norm Ω⟮M.t⟯ β) - 1) * aeval M.t (Q.map b.O.subtype) := by
      rw [map_mul, mul_assoc, ← hrep]; ring
    rw [e, map_mul, hvQ, mul_one]; exact hC
  have hdO : C * c0 ∈ b.O := by
    rw [← algebraMap_mem_valuationRing_iff M i0, ← (M.V i0).valuation_le_one_iff]
    have e : algebraMap Ω F (C * c0) * aeval M.t (P.map b.O.subtype) =
        (algebraMap Ω F (C * c0) * aeval M.t (P.map b.O.subtype) - aeval M.t (Q.map b.O.subtype)) +
          aeval M.t (Q.map b.O.subtype) := by ring
    have h1 : (M.V i0).valuation (algebraMap Ω F (C * c0) * aeval M.t (P.map b.O.subtype)) ≤ 1 := by
      rw [e]; exact Valuation.map_add_le _ hm.le hvQ.le
    rwa [map_mul, hvP, mul_one] at h1
  set d : b.O := ⟨C * c0, hdO⟩ with hd
  have hR : (Polynomial.C d * P - Q).map b.r = 0 := by
    by_contra hne
    have h1 := polynomialEvalValuationRing_unit M i0 hne
    rw [polynomialEvalValuationRing_coe] at h1
    have e : aeval M.t ((Polynomial.C d * P - Q).map b.O.subtype) =
        algebraMap Ω F (C * c0) * aeval M.t (P.map b.O.subtype) - aeval M.t (Q.map b.O.subtype) := by
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_sub, map_mul, aeval_C]
      rfl
    rw [e] at h1
    rw [h1] at hm
    exact lt_irrefl _ hm
  have hQb : Q.map b.r = Polynomial.C (b.r d) * P.map b.r := by
    rw [Polynomial.map_sub, sub_eq_zero] at hR
    rw [← hR, Polynomial.map_mul, Polynomial.map_C]
  have hrd : b.r d ≠ 0 := by
    intro h; rw [h, Polynomial.C_0, zero_mul] at hQb; exact hQ hQb
  have hPΩ : P.map b.O.subtype ≠ 0 := by
    intro h; apply hP
    rw [Polynomial.map_injective _ Subtype.val_injective (h.trans (Polynomial.map_zero _).symm), Polynomial.map_zero]
  have hQΩ : Q.map b.O.subtype ≠ 0 := by
    intro h; apply hQ
    rw [Polynomial.map_injective _ Subtype.val_injective (h.trans (Polynomial.map_zero _).symm), Polynomial.map_zero]
  rw [ApproximationNormBounds.sum_eq_card_roots_filter_sub b M.t Eb c _ _ fun z =>
    ApproximationNormBounds.rootMultiplicity_sub_eq_sum b M.t β Eb M.ff.1 M.ff.2.1 hD c0 hc0 _ _ hPΩ hQΩ hrep z]
  rw [← residueDiscRootCount_holds l Ω κ b P c hP, ← residueDiscRootCount_holds l Ω κ b Q c hQ, hQb,
    Polynomial.rootMultiplicity_mul (hQb ▸ hQ), Polynomial.rootMultiplicity_C, zero_add, sub_self]

end PadicSections.G.LocalCurveModels
