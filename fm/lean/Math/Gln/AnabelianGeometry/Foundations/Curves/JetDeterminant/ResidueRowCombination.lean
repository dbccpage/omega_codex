import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

namespace PadicSections
namespace G

open PadicSections.B

theorem residueMatrixKernelVector_holds : ResidueMatrixKernelVector := by
  intro k K₁ _ _ _ _ hF P ι _ _ M hM hdet
  classical
  have hd : P.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF P
  have hmem : ∀ i j, M i j ∈ P.1 := fun i j => (P.1.valuation_le_one_iff _).1 (hM i j)
  choose c hc using fun i j => degreeOnePlace_res P hd (M i j) (hmem i j)
  let I := IsLocalRing.maximalIdeal P.1
  let φ : k →+* P.1 := (algebraMap k K₁).codRestrict P.1 P.2.1
  let A : Matrix ι ι P.1 := fun i j => ⟨M i j, hmem i j⟩
  let C : Matrix ι ι k := Matrix.of c
  have hAC : ∀ i j, A i j - φ (C i j) ∈ I := by
    intro i j
    rw [ValuationSubring.valuation_lt_one_iff]
    exact hc i j
  have hq : Ideal.Quotient.mk I A.det = Ideal.Quotient.mk I (φ C.det) := by
    have e1 := RingHom.map_det (Ideal.Quotient.mk I) A
    have e2 := RingHom.map_det ((Ideal.Quotient.mk I).comp φ) C
    rw [show Ideal.Quotient.mk I (φ C.det) = ((Ideal.Quotient.mk I).comp φ) C.det from rfl, e1, e2]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply]
    exact Ideal.Quotient.eq.2 (hAC i j)
  have hAdelicDetProperties : A.det ∈ I := by
    rw [ValuationSubring.valuation_lt_one_iff]
    have h := RingHom.map_det P.1.subtype A
    have hA : P.1.subtype.mapMatrix A = M := by ext i j; rfl
    rw [hA] at h
    change P.1.valuation (P.1.subtype A.det) < 1
    rw [h]
    exact hdet
  have hφ : φ C.det ∈ I := by
    have h := (Ideal.Quotient.eq_zero_iff_mem).2 hAdelicDetProperties
    rw [hq] at h
    exact (Ideal.Quotient.eq_zero_iff_mem).1 h
  have hCdet : C.det = 0 := by
    by_contra hne
    have h1 := degreeOnePlace_const P.1 P.2.1 hne
    rw [ValuationSubring.valuation_lt_one_iff] at hφ
    change P.1.valuation (algebraMap k K₁ C.det) < 1 at hφ
    rw [h1] at hφ
    exact lt_irrefl _ hφ
  obtain ⟨b, hb0, hb⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hCdet
  refine ⟨b, hb0, fun j => ?_⟩
  have hbj : ∑ i, b i * c i j = 0 := by
    have h := congrFun hb j
    simpa [Matrix.vecMul, dotProduct, C] using h
  have h0 : ∑ i, algebraMap k K₁ (b i) * algebraMap k K₁ (c i j) = 0 := by
    rw [← map_zero (algebraMap k K₁), ← hbj, map_sum]
    simp only [map_mul]
  have key : ∑ i, algebraMap k K₁ (b i) * M i j =
      ∑ i, b i • (M i j - algebraMap k K₁ (c i j)) := by
    simp only [Algebra.smul_def, mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
  rw [key]
  have hs : ∑ i, b i • (M i j - algebraMap k K₁ (c i j)) ∈ P.max :=
    (P.max).sum_mem fun i _ => (P.max).smul_mem (b i) (hc i j)
  exact hs

end G
end PadicSections
