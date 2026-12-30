import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.CharpolyIntegral
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.CharpolyPolynomial
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.IntegralityStatements
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.FormsStatements
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.TraceStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem GrdNineCCutTTr_main (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁)
    (z : L) (hS : GrdSet (k₁ := k₁) p z) [Module.Finite (IntermediateField.adjoin k₁ {z}) L]
    (hInt : IntegralOverPolynomialRing) (hPoly : PolynomialMemGaussRingIff) (b : L) (hb : b ∈ gaussIntegralClosure O z) :
    ∃ P : Polynomial k₁, (∀ n, P.coeff n ∈ O) ∧
      ((Algebra.trace (IntermediateField.adjoin k₁ {z}) L b : IntermediateField.adjoin k₁ {z}) : L) =
        Polynomial.aeval z P := by
  classical
  set K := IntermediateField.adjoin k₁ {z}
  set d := Module.finrank K L
  have htr : Algebra.trace K L b = -(LinearMap.charpoly (Algebra.lmul K L b)).coeff (d - 1) := by
    set bK := Module.finBasis K L
    have hd : 0 < d := Module.finrank_pos
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace K bK, Matrix.trace_eq_neg_charpoly_coeff,
      LinearMap.charpoly_toMatrix, Fintype.card_fin]
  obtain ⟨P, hP⟩ := GrdNineAPol_main k₁ L p z hS b hb.1 (d - 1)
  set R := valuationRingAdjoinSubring O z
  have hRK : R ≤ K.toSubalgebra.toSubring := by
    apply Subring.closure_le.2
    rintro x (⟨c, rfl⟩ | hx)
    · exact K.algebraMap_mem _
    · rw [Set.mem_singleton_iff] at hx; rw [hx]
      exact IntermediateField.mem_adjoin_simple_self k₁ z
  let _ : Algebra R K := (Subring.inclusion hRK).toAlgebra
  let _ : Algebra R L := R.subtype.toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hbR : IsIntegral R b := by
    obtain ⟨m, s, hs, hrel⟩ := hInt k₁ L p O z hS b hb
    refine ⟨X ^ m + ∑ j : Fin m, C (⟨s j, hs j⟩ : R) * X ^ (j : ℕ), ?_, ?_⟩
    · apply monic_X_pow_add
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro j _
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast j.2)
    · rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
      simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
      exact hrel
  have hcI := grdNineACharA_coefInt (R := R) (K := K) (L := L) b hbR (d - 1)
  have hcL : IsIntegral R (((LinearMap.charpoly (Algebra.lmul K L b)).coeff (d - 1) : K) : L) :=
    hcI.algebraMap
  have hLa : Polynomial.aeval z P ∈ gaussIntegralFunctions O z := by
    intro W hW
    rw [← hP]
    have hRW : ∀ x : R, (x : L) ∈ W := by
      intro x
      have hle : R ≤ W.toSubring := by
        apply Subring.closure_le.2
        rintro y (⟨c, rfl⟩ | hy)
        · have : (c : k₁) ∈ W.comap (algebraMap k₁ L) := hW.1 ▸ c.2
          exact this
        · rw [Set.mem_singleton_iff] at hy; rw [hy]
          have h1 := hW.2 Polynomial.X (fun i => by
            rw [coeff_X]; split_ifs <;> simp) ⟨1, by simp⟩
          rw [aeval_X] at h1
          exact (W.valuation_le_one_iff z).1 h1.le
      exact hle x.2
    let φ : R →+* W := (R.subtype).codRestrict W.toSubring hRW
    have hW : IsIntegral W (((LinearMap.charpoly (Algebra.lmul K L b)).coeff (d - 1) : K) : L) := by
      obtain ⟨q, hqm, hq⟩ := hcL
      refine ⟨q.map φ, hqm.map φ, ?_⟩
      rw [eval₂_map]
      exact hq
    obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := L)).1 hW
    rw [← hw]
    exact w.2
  have hPO := (hPoly k₁ L p O z hS P).1 hLa
  refine ⟨-P, fun n => by rw [coeff_neg]; exact O.neg_mem _ (hPO n), ?_⟩
  rw [htr, map_neg, IntermediateField.coe_neg, hP]


theorem GrdNineCCutTTr_of (hInt : IntegralOverPolynomialRing) (hPoly : PolynomialMemGaussRingIff) :
    TraceIntegralPolynomial := by
  intro k₁ L _ _ _ p O z hS _ b hb
  exact GrdNineCCutTTr_main k₁ L p O z hS hInt hPoly b hb

end G
end PadicSections
